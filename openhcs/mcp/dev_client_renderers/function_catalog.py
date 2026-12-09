from __future__ import annotations

from arraypipe.agent.dto.custom_function_registration_dto import CustomFunctionRegistrationResult
from arraypipe.agent.dto.function_parameter_dto import (
    FunctionArtifactSpec,
    FunctionParameterSpec,
)
from arraypipe.agent.dto.functions import (
    FunctionCatalogEntry,
    FunctionCatalogPage,
    FunctionDetail,
)

from openhcs.agent.dto.authoring import AuthoringContext
from openhcs.mcp.dev_client_render_options import (
    AuthoringContextRenderOptions,
    CodeDocumentRenderOptions,
    McpDevOutputRenderOptions,
)
from openhcs.mcp.dev_client_rendering import McpDevOutputRenderer


class FunctionEntryPresentation(McpDevOutputRenderer):
    """Catalog-entry lines shared by function search and registration."""

    @classmethod
    def entry_lines(cls, entry: FunctionCatalogEntry) -> list[str]:
        lines = [
            f"- {entry.function_id}: {entry.signature} "
            f"tags={cls.sequence_text(entry.backend_tags)}"
        ]
        if entry.summary:
            lines.append(f"  {entry.summary}")
        return lines


class FunctionSearchRenderer(FunctionEntryPresentation):
    """Compact renderer for processing-function search results."""

    output_contract = FunctionCatalogPage
    unavailable_summary = "Function search: unavailable"

    @classmethod
    def render_payload(
        cls, payload: FunctionCatalogPage, options: McpDevOutputRenderOptions
    ) -> str:
        lines = [
            "Function search: "
            f"query={cls.quoted(payload.query)} library={cls.text(payload.library)} "
            f"shown={len(payload.items)} total={payload.total}"
        ]
        if payload.items:
            lines.append("Functions:")
            for item in payload.items:
                lines.extend(cls.entry_lines(item))
        if payload.failed_custom_sources:
            lines.append("Custom functions that failed to load:")
            lines.extend(
                f"- {source.name}: file={source.file_path} "
                f"line={cls.text(source.line_number)} error={cls.quoted(source.error)}"
                for source in payload.failed_custom_sources
            )
        return "\n".join(lines)


class CustomFunctionRegistrationRenderer(FunctionEntryPresentation):
    """Compact renderer for custom-function registration results."""

    output_contract = CustomFunctionRegistrationResult
    unavailable_summary = "Custom function registration: <unavailable>"

    @classmethod
    def render_payload(
        cls,
        payload: CustomFunctionRegistrationResult,
        options: McpDevOutputRenderOptions,
    ) -> str:
        if payload.errors:
            return "\n".join(
                (
                    "Custom function registration: incomplete observation",
                    f"Reported registered_count: {payload.registered_count} "
                    "(zero/absent does not prove no mutation)",
                    "Read-only observation handle: "
                    + cls.json_text(payload.observation_handle),
                )
            )
        lines = [
            "Custom function registration: "
            f"registered={payload.registered_count} "
            f"persisted={payload.persisted} storage={cls.text(payload.storage_dir)}"
        ]
        if payload.source_file_paths:
            lines.append(f"Files: {','.join(payload.source_file_paths)}")
        if payload.functions:
            lines.append("Functions:")
            for function in payload.functions:
                lines.extend(cls.entry_lines(function))
            if payload.persisted is False:
                lines.append(
                    "Lifetime: process-local only; follow-up dev_client commands "
                    "start a fresh MCP process. Omit --no-persist or reuse the "
                    "same MCP session before using these function ids."
                )
            lines.append("Next:")
            for function in payload.functions:
                lines.append(f"- function {function.function_id}")
                lines.append(
                    f"- draft-pipeline-step {function.function_id} --name <step_name>"
                )
        return "\n".join(lines)


class FunctionDetailRenderer(McpDevOutputRenderer):
    """Compact renderer for one processing-function detail payload."""

    output_contract = FunctionDetail
    unavailable_summary = "Function: unavailable"

    @classmethod
    def render_payload(
        cls, payload: FunctionDetail, options: McpDevOutputRenderOptions
    ) -> str:
        entry = payload.entry
        sections: dict[tuple[int, str], list[str]] = {}
        for parameter in payload.parameters:
            source = parameter.supplied_by
            sections.setdefault(
                (source.detail_section_order, source.detail_section_title),
                [],
            ).append(source.render_detail_line(cls, parameter))
        artifact_outputs = (
            payload.contract_artifact_outputs()
        )
        lines = [
            f"Function: id={entry.function_id} name={entry.name} library={entry.library}",
            f"Signature: {entry.signature}",
        ]
        if entry.summary:
            lines.append(f"Summary: {entry.summary}")
        for (_, title), rendered_lines in sorted(sections.items()):
            lines.append(title)
            lines.extend(rendered_lines)
        if artifact_outputs:
            lines.append("Artifact outputs:")
            lines.extend(cls._artifact_line(artifact) for artifact in artifact_outputs)
        if payload.doc:
            lines.append(
                f"Doc: chars={payload.doc_chars} truncated={payload.doc_truncated}"
            )
            lines.append(payload.doc)
            if payload.doc_truncated:
                lines.append(
                    f"Doc truncated; rerun: function {entry.function_id} "
                    f"--max-doc-chars {payload.doc_chars}"
                )
        return "\n".join(lines)

    @classmethod
    def _parameter_line(cls, parameter: FunctionParameterSpec) -> str:
        return (
            f"- {parameter.name}: required={parameter.required} "
            f"type={cls.text(parameter.annotation)} "
            f"default={cls.text(parameter.default_repr)}"
        )

    @classmethod
    def _runtime_parameter_line(cls, parameter: FunctionParameterSpec) -> str:
        return (
            f"- {parameter.name}: supplied_by={cls.text(parameter.supplied_by)} "
            f"type={cls.text(parameter.annotation)} "
            f"note={cls.quoted(parameter.description)}"
        )

    @staticmethod
    def _artifact_line(artifact: FunctionArtifactSpec) -> str:
        return f"- {artifact.name}: kind={artifact.kind} required={artifact.required}"


class AuthoringContextRenderer(McpDevOutputRenderer):
    """Compact renderer for authoring guidance."""

    output_contract = AuthoringContext
    render_options_type = AuthoringContextRenderOptions
    unavailable_summary = "Authoring context: unavailable"

    @classmethod
    def render_payload(
        cls, payload: AuthoringContext, options: AuthoringContextRenderOptions
    ) -> str:
        return "\n".join(
            (
                f"Authoring context: kind={payload.kind}",
                "Content:",
                CodeDocumentRenderOptions(max_source_chars=options.max_chars).source_text(
                    payload.content
                ),
            )
        )
