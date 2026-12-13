from __future__ import annotations

import argparse
from typing import ClassVar

from arraypipe.agent.capability_declarations import agent_capabilities
from arraypipe.agent.dto.execution import ExecutionConnectionSpec
from arraypipe.agent.dto.pipeline import (
    PipelineSourceRenderRequest,
    PipelineValidationRequest,
)
from arraypipe.mcp.dev_client_call_models import McpDevToolCall
from arraypipe.mcp.dev_client_models import McpDevToolBatchResponse
from arraypipe.mcp.dev_client_render_options import CodeDocumentRenderOptions
from arraypipe.mcp.dev_client_renderers.pipeline import (
    ExecuteSourceRenderer,
    PipelineDraftStepRenderer,
)
from arraypipe.mcp.dev_client_sessions import McpDevStdioSession
from arraypipe.mcp.dev_client_socket_sessions import call_mcp_tool
from python_introspect import JsonValue, to_jsonable

from openhcs.mcp.dev_client_cli_options import McpToolArguments
from openhcs.mcp.dev_client_cli_parsers import (
    add_pipeline_source_options,
    parse_json_object,
    parse_required_axis_labels,
    pipeline_source_from_args,
)
from openhcs.mcp.dev_client_commanding import (
    SessionOnlyCommandSpec,
    SingleToolCommandSpec,
    StdinSourceCommandSpec,
)
from openhcs.mcp.dev_client_session import SessionJourney


class DraftPipelineStepCommandSpec(SessionOnlyCommandSpec):
    command = "draft-pipeline-step"
    help = (
        "Create, add one FunctionStep, validate, and render a draft in one MCP session."
    )

    def configure_parser(self, parser: argparse.ArgumentParser) -> None:
        parser.add_argument("function_id")
        parser.add_argument("--name")
        parser.add_argument("--kwargs")
        parser.add_argument("--step-config-overrides")
        parser.add_argument("--step-id")
        parser.add_argument("--description")
        parser.add_argument("--disabled", action="store_true")
        parser.add_argument("--debug-pause", action="store_true")
        parser.add_argument("--index", type=int)
        cleanliness = parser.add_mutually_exclusive_group()
        cleanliness.add_argument(
            "--clean",
            dest="clean",
            action="store_true",
            default=True,
            help="Render sparse clean source.",
        )
        cleanliness.add_argument(
            "--full",
            dest="clean",
            action="store_false",
            help="Render full resolved source.",
        )
        CodeDocumentRenderOptions.configure_cli_parser(parser)

    async def _execute_session(
        self,
        session: McpDevStdioSession,
        args: argparse.Namespace,
        *,
        timeout_seconds: float,
        prepared_calls: tuple[McpDevToolCall, ...] | None = None,
    ) -> McpDevToolBatchResponse:
        del prepared_calls
        create_result = await call_mcp_tool(
            session,
            McpDevToolCall(agent_capabilities.create_pipeline.name, {}),
            timeout_seconds,
        )
        results = [create_result]
        create_payload = create_result.first_decoded_payload()
        pipeline_id = None if create_payload is None else create_payload.pipeline_id
        if pipeline_id is not None:
            add_arguments: dict[str, JsonValue] = {
                "pipeline_id": pipeline_id,
                "function_id": args.function_id,
                "name": args.name,
                "kwargs": None if args.kwargs is None else parse_json_object(args.kwargs),
                "step_config_overrides": (
                    None
                    if args.step_config_overrides is None
                    else parse_json_object(args.step_config_overrides)
                ),
                "step_id": args.step_id,
                "description": args.description,
                "enabled": not args.disabled,
                "debug_pause": args.debug_pause,
                "index": args.index,
            }
            results.append(
                await call_mcp_tool(
                    session,
                    McpDevToolCall(
                        agent_capabilities.add_function_step.name,
                        add_arguments,
                    ),
                    timeout_seconds,
                )
            )
            results.append(
                await call_mcp_tool(
                    session,
                    McpDevToolCall(
                        agent_capabilities.validate_pipeline.name,
                        to_jsonable(PipelineValidationRequest(pipeline_id=pipeline_id)),
                    ),
                    timeout_seconds,
                )
            )
            if not args.no_source:
                results.append(
                    await call_mcp_tool(
                        session,
                        McpDevToolCall(
                            agent_capabilities.render_pipeline_source.name,
                            to_jsonable(
                                PipelineSourceRenderRequest(
                                    pipeline_id=pipeline_id,
                                    clean=args.clean,
                                )
                            ),
                        ),
                        timeout_seconds,
                    )
                )
        return McpDevToolBatchResponse.from_results(session.server_spec, tuple(results))

    def render_compact(self, response, args: argparse.Namespace) -> str:

        return PipelineDraftStepRenderer.render(
            response,
            max_source_chars=args.max_source_chars,
        )


class ArtifactPlanCommandSpec(StdinSourceCommandSpec, SingleToolCommandSpec):
    capability = agent_capabilities.inspect_pipeline_source_artifact_plan
    default_timeout_seconds: ClassVar[float] = 60.0

    def configure_parser(self, parser: argparse.ArgumentParser) -> None:
        parser.add_argument("plate_path")
        add_pipeline_source_options(parser)
        parser.add_argument(
            "--axis-filter",
            action="append",
            default=[],
            help=(
                "Partition-axis value to inspect; repeat or pass comma/slash-separated "
                "values."
            ),
        )
        parser.add_argument("--global-config-id")

    def tool_arguments(
        self,
        args: argparse.Namespace,
    ) -> dict[str, JsonValue]:
        axis_filter = parse_required_axis_labels(args.axis_filter)
        return McpToolArguments.from_payload(
            {
                "plate_path": args.plate_path,
                "pipeline_source": pipeline_source_from_args(args),
                "axis_filter": axis_filter or None,
                "global_config_id": args.global_config_id,
            }
        )


class ExecuteSourceCommandSpec(StdinSourceCommandSpec, SessionOnlyCommandSpec):
    command = "execute-source"
    help = (
        "Add a dataset to the headless session, set its pipeline source, then "
        "initialize, compile and run it."
    )
    default_timeout_seconds: ClassVar[float] = 120.0

    def configure_parser(self, parser: argparse.ArgumentParser) -> None:
        parser.add_argument("plate_path")
        add_pipeline_source_options(parser)
        parser.add_argument("--host", default=ExecutionConnectionSpec().host)
        parser.add_argument("--port", type=int)
        parser.add_argument("--transport-mode")
        persistence = parser.add_mutually_exclusive_group()
        persistence.add_argument(
            "--persistent",
            dest="persistent",
            action="store_true",
            default=ExecutionConnectionSpec().persistent,
        )
        persistence.add_argument(
            "--non-persistent",
            dest="persistent",
            action="store_false",
        )
        wait_group = parser.add_mutually_exclusive_group()
        wait_group.add_argument(
            "--wait",
            dest="wait",
            action="store_true",
            default=True,
            help="Follow the run to its terminal status before returning.",
        )
        wait_group.add_argument(
            "--no-wait",
            dest="wait",
            action="store_false",
            help="Return once the run is accepted; follow it with session-events.",
        )
        parser.add_argument(
            "--stage-timeout-ms",
            type=int,
            default=600_000,
            help="Bound for each of initialize, compile and run.",
        )

    async def _execute_session(
        self,
        session: McpDevStdioSession,
        args: argparse.Namespace,
        *,
        timeout_seconds: float,
        prepared_calls: tuple[McpDevToolCall, ...] | None = None,
    ) -> McpDevToolBatchResponse:
        del prepared_calls
        journey = SessionJourney(session, timeout_seconds, [])
        await journey.run_source(
            root=args.plate_path,
            pipeline_source=pipeline_source_from_args(args),
            connection=ExecutionConnectionSpec.from_fields(
                host=args.host,
                port=args.port,
                transport_mode=args.transport_mode,
                persistent=args.persistent,
            ),
            wait_for_run=args.wait,
            stage_timeout_seconds=args.stage_timeout_ms / 1000,
        )
        return McpDevToolBatchResponse.from_results(
            session.server_spec, tuple(journey.results)
        )

    def render_compact(self, response, args: argparse.Namespace) -> str:

        del args
        return ExecuteSourceRenderer.render(response)
