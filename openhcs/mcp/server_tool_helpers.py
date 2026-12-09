from __future__ import annotations

import asyncio
import faulthandler
import os
import sys
from collections.abc import Awaitable
from contextlib import contextmanager
from dataclasses import fields as dataclass_fields, is_dataclass
from typing import Annotated, Any

from arraypipe.agent.capability_declarations import (
    AgentCapabilityDeclaration,
    agent_capability_declarations,
)
from arraypipe.agent.capability_transport import require_agent_type_contract
from arraypipe.agent.dto.common import SCHEMA_VERSION
from arraypipe.agent.dto.mcp import McpToolErrorResult
from arraypipe.util.stated_types import is_auto_register_family
from pydantic import Field as PydanticField
from pydantic.json_schema import GenerateJsonSchema
from python_introspect import JsonValue, to_jsonable
from zmqruntime.startup import EndpointStartupStatus

from formbridge.contracts import (
    AGENT_PARAMETER_DESCRIPTION_METADATA_KEY,
    AGENT_PARAMETER_PRODUCER_OUTPUT_CONTRACT_METADATA_KEY,
    AgentError,
)
from openhcs.mcp.bootstrap import MCP_VERBOSE_ENVIRONMENT_VARIABLE


class RegisteredFamilyJsonSchema(GenerateJsonSchema):
    """Tool schemas spell a family-valued default by its registry key."""

    def encode_default(self, dft: object) -> object:
        if is_auto_register_family(dft):
            return to_jsonable(dft)
        return super().encode_default(dft)


def _request_parameter_annotation(
    request_type: type,
    parameter_name: str,
    annotation,
):
    """Project declaration-owned request field help into FastMCP JSON Schema."""

    if not is_dataclass(request_type):
        return annotation
    request_field = next(
        (
            item
            for item in dataclass_fields(request_type)
            if item.name == parameter_name
        ),
        None,
    )
    if request_field is None:
        return annotation
    description = request_field.metadata.get(AGENT_PARAMETER_DESCRIPTION_METADATA_KEY)
    if not isinstance(description, str) or not description:
        return annotation
    producer_output_contract = request_field.metadata.get(
        AGENT_PARAMETER_PRODUCER_OUTPUT_CONTRACT_METADATA_KEY
    )
    if producer_output_contract is not None:
        producer_names = tuple(_item for declaration in agent_capability_declarations() if declaration.output_contract is producer_output_contract for _item in declaration.for_declaration_request_parameter_annotation())
        if len(producer_names) != 1:
            raise TypeError(
                f"{request_type.__name__}.{parameter_name} requires exactly one "
                "capability producer for its declared output contract; found "
                f"{producer_names!r}."
            )
        description = (
            f"{description} Required producer capability: {producer_names[0]}."
        )
    return Annotated[annotation, PydanticField(description=description)]


def _mcp_tool_annotations(capability: type[AgentCapabilityDeclaration]):
    """Project standard MCP hints from the authoritative capability metadata."""
    from mcp.types import ToolAnnotations

    open_world = bool(
        capability.side_effects
        or capability.requires_network
        or capability.data_exposure
        or capability.security_requirements
    )
    return ToolAnnotations(
        title=capability.title,
        readOnlyHint=capability.read_only,
        destructiveHint=not capability.read_only,
        idempotentHint=capability.read_only,
        openWorldHint=open_world,
    )


def _mcp_tool_meta(capability: type[AgentCapabilityDeclaration]) -> dict[str, str]:
    """Advertise the nominal result owner alongside the JSON object schema."""
    output_contract = require_agent_type_contract(capability.output_contract)
    return {"openhcs/outputContract": output_contract.__name__}


async def _await_with_declared_progress(
    capability: type[AgentCapabilityDeclaration],
    mcp_context,
    operation: Awaitable[object],
) -> object:
    """Relay original endpoint statuses while awaiting one declared operation."""

    heartbeat_seconds = capability.progress_heartbeat_seconds
    if heartbeat_seconds is None:
        return await operation
    await _report_progress_if_available(
        mcp_context,
        0.0,
        message=f"{capability.title}: started",
    )
    loop = asyncio.get_running_loop()
    started = loop.time()
    statuses: asyncio.Queue[EndpointStartupStatus] = asyncio.Queue()
    active = True

    def publish(status: EndpointStartupStatus) -> None:
        # A cancelled to_thread await cannot stop its worker. Late callbacks
        # must not report into a terminal MCP request or a closed event loop.
        if active:
            loop.call_soon_threadsafe(statuses.put_nowait, status)

    message = capability.title

    async def report_status(status: EndpointStartupStatus) -> None:
        nonlocal message
        message = f"{capability.title}: {status.phase.value}: {status.message}"
        await _report_progress_if_available(
            mcp_context, loop.time() - started, message=message
        )

    with EndpointStartupStatus.callback_scope(publish):
        task = asyncio.ensure_future(operation)
        next_status = asyncio.create_task(statuses.get())
        try:
            while True:
                completed, _ = await asyncio.wait(
                    {task, next_status},
                    timeout=heartbeat_seconds,
                    return_when=asyncio.FIRST_COMPLETED,
                )
                if next_status in completed:
                    await report_status(next_status.result())
                    next_status = asyncio.create_task(statuses.get())
                if task in completed:
                    # Flush already emitted terminal statuses before returning
                    # the original result/error. No endpoint observation here.
                    while not statuses.empty():
                        await report_status(statuses.get_nowait())
                    return task.result()
                if not completed:
                    await _report_progress_if_available(
                        mcp_context,
                        loop.time() - started,
                        message=f"{message}: still running",
                    )
        finally:
            active = False
            next_status.cancel()
            task.cancel()
            await asyncio.gather(next_status, task, return_exceptions=True)


async def _report_progress_if_available(
    mcp_context,
    progress: float,
    *,
    message: str,
) -> None:
    """Report standard MCP progress when execution has a request context."""

    try:
        mcp_context.request_context
    except ValueError:
        # FastMCP's direct ``call_tool`` test/application seam has no request
        # context. The same tool still needs to execute correctly there.
        return
    await mcp_context.report_progress(progress, message=message)


@contextmanager
def _verbose_blocking_operation_diagnostics(capability: type[AgentCapabilityDeclaration]):
    """Dump a blocked invocation without affecting normal MCP output."""

    heartbeat_seconds = capability.progress_heartbeat_seconds
    if heartbeat_seconds is None or os.getenv(MCP_VERBOSE_ENVIRONMENT_VARIABLE) is None:
        yield
        return
    dump_after_seconds = max(30.0, heartbeat_seconds * 3.0)
    faulthandler.dump_traceback_later(
        dump_after_seconds,
        repeat=False,
        file=sys.stderr,
    )
    try:
        yield
    finally:
        faulthandler.cancel_dump_traceback_later()


def _mcp_tool_result_contract(capability: type[AgentCapabilityDeclaration]):
    """Return the JSON-object wire contract for one nominal capability result."""
    require_agent_type_contract(capability.output_contract)
    return dict[str, Any]


def _mcp_tool_error_result(tool_name: str, error: AgentError) -> JsonValue:
    return to_jsonable(
        McpToolErrorResult(
            schema_version=SCHEMA_VERSION,
            ok=False,
            tool=tool_name,
            errors=(error,),
        )
    )
