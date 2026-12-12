"""Typed pipeline authoring, planning and execution presentation owners."""

from __future__ import annotations

from arraypipe.agent.capability_declarations import agent_capabilities
from arraypipe.agent.dto.common import RenderedSource


from arraypipe.agent.dto.pipeline import (
    FunctionStepSpec,
    PipelineRef,
    PipelineSpec,
    PipelineValidationResult,
)
from arraypipe.agent.services.pipeline_authoring_validation import MissingFunctionKwargsError
from formbridge.contracts import AgentError
from arraypipe.agent.dto.session import (
    DatasetListState,
    SessionEventBatch,
    SessionOperationResult,
)
from openhcs.mcp.dev_client_models import McpDevToolBatchResponse
from openhcs.mcp.dev_client_render_options import (
    CodeDocumentRenderOptions,
    McpDevOutputRenderOptions,
)
from openhcs.mcp.dev_client_rendering import (
    McpDevOutputRenderer,
    diagnostic_lines,
)


def _sequence_text(values) -> str:
    return ",".join(str(value) for value in values)


class PipelineReferenceRenderer(McpDevOutputRenderer):
    output_contract = PipelineRef

    @classmethod
    def render_payload(
        cls, payload: PipelineRef, options: McpDevOutputRenderOptions
    ) -> str:
        return f"Pipeline: id={payload.pipeline_id} uri={payload.uri}"


class PipelineSpecRenderer(McpDevOutputRenderer):
    output_contract = PipelineSpec

    @classmethod
    def render_payload(
        cls, payload: PipelineSpec, options: McpDevOutputRenderOptions
    ) -> str:
        return "\n".join(
            (
                f"Pipeline: id={payload.pipeline_id} steps={len(payload.steps)}",
                *cls.step_lines(payload.steps),
            )
        )

    @staticmethod
    def step_lines(steps: tuple[FunctionStepSpec, ...]) -> list[str]:
        return [
            f"- {step.step_id}: name={McpDevOutputRenderer.quoted(step.name)} "
            f"enabled={step.enabled} functions={','.join(function.function_id for function in step.functions) or '<none>'}"
            for step in steps
        ]


class PipelineValidationRenderer(McpDevOutputRenderer):
    output_contract = PipelineValidationResult

    @classmethod
    def render_payload(
        cls, payload: PipelineValidationResult, options: McpDevOutputRenderOptions
    ) -> str:
        lines = [
            f"Pipeline validation: id={payload.pipeline_ref.pipeline_id} valid={payload.valid}"
        ]
        return "\n".join(lines)


class PipelineSourceRenderer(McpDevOutputRenderer):
    output_contract = RenderedSource
    render_options_type = CodeDocumentRenderOptions

    @classmethod
    def render_payload(
        cls, payload: RenderedSource, options: CodeDocumentRenderOptions
    ) -> str:
        lines = [
            f"Source: title={McpDevOutputRenderer.quoted(payload.title)} bytes={len(payload.source)}"
        ]
        if options.include_source:
            lines.append(options.source_text(payload.source))
        return "\n".join(lines)


class PipelineDraftStepRenderer:
    """Composite presentation of the same decoded production authoring results."""

    @classmethod
    def render(cls, response, *, max_source_chars: int = 2_000) -> str:
        decoded = McpDevToolBatchResponse.for_rendering(response)
        created: PipelineRef | None = decoded.payload_for(
            agent_capabilities.create_pipeline
        )
        added: PipelineSpec | None = decoded.payload_for(
            agent_capabilities.add_function_step
        )
        validated: PipelineValidationResult | None = decoded.payload_for(
            agent_capabilities.validate_pipeline
        )
        source: RenderedSource | None = decoded.payload_for(
            agent_capabilities.render_pipeline_source
        )
        steps = () if added is None else added.steps
        lines = [
            f"Pipeline draft: id={McpDevOutputRenderer.text(None if created is None else created.pipeline_id)} "
            f"valid={'<not-run>' if validated is None else validated.valid} steps={len(steps)}"
        ]
        if created is not None:
            lines.append(f"Ref: uri={created.uri}")
        if validated is not None and validated.errors:
            lines.append("Validate errors:")
        lines.extend(
            diagnostic_lines(decoded.diagnostic_errors())
        )
        if validated is not None:
            if validated.warnings:
                lines.append("Validate warnings:")
                lines.extend(diagnostic_lines(validated.warnings))
            cls._append_repair_hints(lines, validated.errors, steps)
        if steps:
            lines.append("Steps:")
            lines.extend(PipelineSpecRenderer.step_lines(steps))
        if source is not None:
            lines.append(
                PipelineSourceRenderer.render_payload(
                    source, CodeDocumentRenderOptions(max_source_chars=max_source_chars)
                )
            )
        return "\n".join(lines)

    @classmethod
    def _append_repair_hints(
        cls,
        lines: list[str],
        errors: tuple[AgentError, ...],
        steps: tuple[FunctionStepSpec, ...],
    ) -> None:
        missing_kwargs = cls._missing_function_kwargs(errors)
        functions = tuple(function for step in steps for function in step.functions)
        if not missing_kwargs or not functions:
            return
        function_id = functions[0].function_id
        kwargs_shape = ", ".join(f'"{name}": <value>' for name in missing_kwargs)
        lines.append(f"Next: function {function_id}")
        lines.append(
            f"Retry shape: draft-pipeline-step {function_id} --kwargs '{{{kwargs_shape}}}'"
        )

    @classmethod
    def _missing_function_kwargs(
        cls, errors: tuple[AgentError, ...]
    ) -> tuple[str, ...]:
        for error in errors:
            if error.code == MissingFunctionKwargsError.agent_error_code:
                for text in (error.hint, error.message):
                    if text is not None:
                        names = cls._parse_missing_kwargs(text)
                        if names:
                            return names
        return ()

    @staticmethod
    def _parse_missing_kwargs(text: str) -> tuple[str, ...]:
        marker = "required agent kwargs:"
        if marker in text:
            tail = text.split(marker, 1)[1]
        elif ": " in text:
            tail = text.rsplit(": ", 1)[1]
        else:
            return ()
        tail = tail.strip().rstrip(".")
        return tuple(
            name.strip().strip("`'") for name in tail.split(",") if name.strip()
        )


class SessionOperationResultRenderer(McpDevOutputRenderer):
    output_contract = SessionOperationResult

    @classmethod
    def render_payload(
        cls, payload: SessionOperationResult, options: McpDevOutputRenderOptions
    ) -> str:
        lines = [
            f"{payload.operation_id}: {payload.status} "
            f"targets={_sequence_text(payload.target_scope_ids) or '-'} "
            f"event_sequence={payload.event_sequence}"
        ]
        lines.extend(diagnostic_lines(payload.errors))
        return "\n".join(lines)


class SessionEventBatchRenderer(McpDevOutputRenderer):
    output_contract = SessionEventBatch

    @classmethod
    def render_payload(
        cls, payload: SessionEventBatch, options: McpDevOutputRenderOptions
    ) -> str:
        lines = [f"Session events (last_sequence={payload.last_sequence}):"]
        lines.extend(
            f"  #{event.sequence} {event.kind} {event.scope_id or '-'}: {event.message}"
            for event in payload.events
        )
        return "\n".join(lines)


class DatasetListRenderer(McpDevOutputRenderer):
    output_contract = DatasetListState

    @classmethod
    def render_payload(
        cls, payload: DatasetListState, options: McpDevOutputRenderOptions
    ) -> str:
        lines = [
            f"Datasets ({len(payload.rows)}): execution={payload.execution_state} "
            f"available={_sequence_text(payload.available_operation_ids) or '-'}"
        ]
        lines.extend(
            f"  {row.name}: {row.status_prefix or row.orchestrator_state or '-'} "
            f"initialized={row.initialized} compiled={row.compiled} "
            f"terminal={McpDevOutputRenderer.text(row.terminal_status)} "
            f"scope={row.scope_id}"
            + (
                f"\n    error: {row.finished_execution_error}"
                if row.finished_execution_error
                else ""
            )
            for row in payload.rows
        )
        return "\n".join(lines)


class ExecuteSourceRenderer:
    @classmethod
    def render(cls, response) -> str:
        decoded = McpDevToolBatchResponse.for_rendering(response)
        options = McpDevOutputRenderOptions()
        lines = ["Headless source execution:"]
        lines.extend(
            McpDevOutputRenderer.render_payload_value(payload, options)
            for result in decoded.results
            if (payload := result.first_decoded_payload()) is not None
        )
        lines.extend(diagnostic_lines(decoded.diagnostic_errors()))
        return "\n".join(lines)
