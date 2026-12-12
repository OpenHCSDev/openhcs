from __future__ import annotations

from inspect import getdoc

from arraypipe.agent.dto.execution_artifact_plan_dto import (
    ArtifactInputPlanSummary,
    ArtifactMaterializationPlanSummary,
    ArtifactPlanInspection,
    CompiledStepPlanSummary,
    SourceWorkspaceSummary,
)
from openhcs.mcp.dev_client_render_options import McpDevOutputRenderOptions
from openhcs.mcp.dev_client_renderers.pipeline import _sequence_text
from openhcs.mcp.dev_client_rendering import McpDevOutputRenderer


def _mapping_text(values) -> str:
    return ", ".join(
        f"{key}={McpDevOutputRenderer.text(value)}" for key, value in values.items()
    )


class PipelineArtifactPlanRenderer(McpDevOutputRenderer):
    output_contract = ArtifactPlanInspection

    @classmethod
    def render_payload(
        cls, payload: ArtifactPlanInspection, options: McpDevOutputRenderOptions
    ) -> str:
        lines = [
            f"Artifact plan: plate={payload.plate_path} axes={payload.axis_count} steps={payload.step_count} progress_events={payload.progress_event_count}"
        ]
        if payload.axes:
            lines.append(f"Axes: {_sequence_text(payload.axes)}")
        if payload.axis_filter:
            lines.append(f"Axis filter: {_sequence_text(payload.axis_filter)}")
        lines.extend(cls._source_workspace_lines(payload.source_workspace))
        if payload.worker_assignments:
            lines.append(
                "Workers: "
                + ", ".join(
                    f"{worker}=[{_sequence_text(axes)}]"
                    for worker, axes in payload.worker_assignments.items()
                )
            )
        if payload.steps:
            lines.append("Steps:")
            lines.extend(cls._step_lines(payload.steps))
        return "\n".join(lines)

    @staticmethod
    def _source_workspace_lines(source_workspace: SourceWorkspaceSummary) -> list[str]:
        lines = [
            f"Source workspace (source-bound files): files={source_workspace.file_count} truncated={source_workspace.truncated_file_count}"
        ]
        if source_workspace.axis_file_counts:
            lines.append(
                f"  axis files: {_mapping_text(source_workspace.axis_file_counts)}"
            )
        if source_workspace.file_count == 0:
            lines.append(f"  note: {getdoc(SourceWorkspaceSummary)}")
        for record in source_workspace.files[:5]:
            line = f"  - {record.virtual_path}"
            if record.source_path and record.source_path != record.virtual_path:
                line += f" -> {record.source_path}"
            if record.source_metadata:
                line += f" components={_mapping_text(record.source_metadata)}"
            lines.append(line)
        if len(source_workspace.files) > 5:
            lines.append("  - ...")
        return lines

    @classmethod
    def _step_lines(cls, steps: tuple[CompiledStepPlanSummary, ...]) -> list[str]:
        lines: list[str] = []
        for step in steps:
            lines.append(
                f"- {step.step_index}: {step.step_name} axis={step.axis_id} groups={_sequence_text(step.execution_groups)}"
            )
            lines.extend(
                cls.optional_lines(
                    step.main_flow_axis_persistence_enabled,
                    lambda enabled: (
                        "  main-flow axis persistence: "
                        + ("enabled" if enabled else "runtime-only"),
                    ),
                )
            )
            lines.extend(
                cls.optional_lines(
                    step.main_flow_materialization,
                    lambda checkpoint: (
                        f"  main-flow checkpoint: backend={checkpoint.backend} output_dir={checkpoint.output_dir} sub_dir={checkpoint.sub_dir}",
                    ),
                )
            )
            for viewer in step.viewer_streaming:
                line = f"  viewer stream: viewer={viewer.viewer_type.value} config={viewer.config_key} backend={viewer.backend}"
                if viewer.effective_config:
                    line += f" effective={_mapping_text(viewer.effective_config)}"
                lines.append(line)
            for artifact in step.artifact_inputs:
                lines.append(cls._artifact_input_line(artifact))
            for artifact in step.artifact_outputs:
                lines.append(
                    f"  artifact {artifact.name}: kind={artifact.kind} path={artifact.path} groups={_sequence_text(artifact.group_keys)}"
                )
                lines.extend(
                    cls.optional_lines(
                        artifact.materialization, cls._materialization_lines
                    )
                )
            if step.truncated_artifact_input_count > 0:
                lines.append(
                    f"  artifact input ... truncated={step.truncated_artifact_input_count}"
                )
            if step.truncated_artifact_output_count > 0:
                lines.append(
                    f"  artifact ... truncated={step.truncated_artifact_output_count}"
                )
        return lines

    @classmethod
    def _artifact_input_line(cls, artifact: ArtifactInputPlanSummary) -> str:
        source_parts: list[str] = []
        source_parts.extend(
            cls.optional_lines(
                artifact.source_step_id, lambda value: (f"source_step={value}",)
            )
        )
        source_parts.extend(
            cls.optional_lines(
                artifact.source_step_scope_id, lambda value: (f"source_scope={value}",)
            )
        )
        suffix = f" {' '.join(source_parts)}" if source_parts else ""
        return f"  artifact input {artifact.name}: kind={artifact.kind} path={artifact.path} groups={_sequence_text(artifact.group_keys)}{suffix}"

    @classmethod
    def _materialization_lines(
        cls,
        materialization: ArtifactMaterializationPlanSummary,
    ) -> list[str]:
        mode = (
            "disabled"
            if materialization.disabled
            else "runtime-resolved"
            if materialization.runtime_resolved
            else "explicit"
        )
        parts = [mode, f"persistent={materialization.persistent_enabled}"]
        parts.extend(
            cls.optional_lines(
                materialization.persistent_backend, lambda value: (f"backend={value}",)
            )
        )
        parts.extend(
            cls.optional_lines(
                materialization.analysis_output_dir,
                lambda value: (f"analysis_dir={value}",),
            )
        )
        if materialization.filename_uses_source_identity:
            parts.append("source-identity-filenames")
        if materialization.runtime_metadata_can_refine_paths:
            parts.append("runtime-metadata-filenames")
        lines = [f"    materialization: {' '.join(parts)}"]
        for path in materialization.paths[:3]:
            lines.append(
                f"      candidates group={McpDevOutputRenderer.text(path.group_key)}: {', '.join(path.candidate_paths)}"
            )
        if len(materialization.paths) > 3:
            lines.append(
                f"      candidates ... truncated={len(materialization.paths) - 3}"
            )
        lines.extend(
            cls.optional_lines(
                materialization.note, lambda value: (f"      note: {value}",)
            )
        )
        return lines
