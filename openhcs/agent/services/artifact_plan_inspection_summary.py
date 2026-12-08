from __future__ import annotations

from dataclasses import dataclass

from python_introspect import JsonObject, to_jsonable

from formbridge.contracts import AgentWarning
from openhcs.agent.dto.common import SCHEMA_VERSION
from openhcs.agent.dto.execution_artifact_plan_dto import (
    ArtifactInputPlanSummary,
    ArtifactMaterializationPathSummary,
    ArtifactMaterializationPlanSummary,
    ArtifactPlanInspection,
    ArtifactPlanSummary,
    CompiledStepPlanSummary,
    MainFlowMaterializationPlanSummary,
    SourceWorkspaceFileRecord,
    SourceWorkspaceSummary,
    ViewerStreamingPlanSummary,
)
from openhcs.core.execution.compiled_execution import CompiledExecutionBundle
from openhcs.core.execution.compiled_step_plan import CompiledStepPlan
from openhcs.core.source.source_workspace_projection import VirtualWorkspaceSourceProjection
from openhcs.core.source.workspace_path_lookup import VirtualWorkspacePathLookup
from openhcs.core.steps.function_artifact_materialization import planned_materialization_preview

MAX_INSPECTION_AXES = 8


MAX_INSPECTION_STEPS = 24


MAX_INSPECTION_ARTIFACT_INPUTS_PER_STEP = 16


MAX_INSPECTION_ARTIFACT_OUTPUTS_PER_STEP = 16


MAX_INSPECTION_SOURCE_WORKSPACE_FILES = 64


@dataclass(frozen=True, slots=True)
class CompileInspectionResult:
    """Compiler-owned bundle joined to its inspection-only source projection."""

    execution_bundle: CompiledExecutionBundle
    source_workspace_projection: VirtualWorkspaceSourceProjection


def artifact_plan_inspection_from_compilation(
    *,
    plate_path: str,
    axis_filter: tuple[str, ...],
    compilation: CompileInspectionResult,
    progress_event_count: int,
    warnings: tuple[AgentWarning, ...] = (),
) -> ArtifactPlanInspection:
    execution_bundle = compilation.execution_bundle
    compiled_contexts = dict(execution_bundle.runtime_contexts)
    axes = tuple(sorted(str(axis_id) for axis_id in compiled_contexts))
    source_workspace_axes = axes or axis_filter
    step_summaries = tuple(
        _bounded_step_summaries(compiled_contexts, axes[:MAX_INSPECTION_AXES])
    )
    return ArtifactPlanInspection(
        schema_version=SCHEMA_VERSION,
        plate_path=plate_path,
        axis_filter=axis_filter,
        axis_count=len(axes),
        axes=axes[:MAX_INSPECTION_AXES],
        truncated_axis_count=max(0, len(axes) - MAX_INSPECTION_AXES),
        step_count=sum(
            len(context.step_plans) for context in compiled_contexts.values()
        ),
        steps=step_summaries,
        truncated_step_count=max(
            0,
            sum(len(context.step_plans) for context in compiled_contexts.values())
            - len(step_summaries),
        ),
        worker_assignments={
            str(worker): [str(axis_id) for axis_id in axis_ids]
            for worker, axis_ids in execution_bundle.worker_assignments.items()
        },
        source_workspace=_source_workspace_summary(
            compilation.source_workspace_projection,
            axes=source_workspace_axes,
        ),
        progress_event_count=progress_event_count,
        warnings=warnings,
    )


def _bounded_step_summaries(compiled_contexts, axes: tuple[str, ...]):
    emitted = 0
    for axis_id in axes:
        context = compiled_contexts[axis_id]
        for step_plan in context.step_plans.values():
            if emitted >= MAX_INSPECTION_STEPS:
                return
            emitted += 1
            artifact_inputs = tuple(
                _artifact_input_summary(plan)
                for _input_key, plan in tuple(step_plan.artifact_inputs.items())[
                    :MAX_INSPECTION_ARTIFACT_INPUTS_PER_STEP
                ]
            )
            artifact_outputs = tuple(
                _artifact_summary(context, step_plan, plan.name, plan)
                for plan in tuple(step_plan.artifact_outputs.values())[
                    :MAX_INSPECTION_ARTIFACT_OUTPUTS_PER_STEP
                ]
            )
            yield CompiledStepPlanSummary(
                step_index=int(step_plan.step_index),
                step_name=str(step_plan.step_name),
                axis_id=str(step_plan.axis_id),
                output_dir=step_plan.output_dir_text,
                main_flow_axis_persistence_enabled=(
                    step_plan.main_flow_axis_persistence_enabled
                ),
                execution_groups=step_plan.execution_group_scope.keys,
                main_flow_materialization=(
                    _main_flow_materialization_summary(step_plan)
                ),
                viewer_streaming=_viewer_streaming_summaries(step_plan),
                artifact_inputs=artifact_inputs,
                artifact_outputs=artifact_outputs,
                truncated_artifact_input_count=max(
                    0,
                    len(step_plan.artifact_inputs)
                    - MAX_INSPECTION_ARTIFACT_INPUTS_PER_STEP,
                ),
                truncated_artifact_output_count=max(
                    0,
                    len(step_plan.artifact_outputs)
                    - MAX_INSPECTION_ARTIFACT_OUTPUTS_PER_STEP,
                ),
            )


def _main_flow_materialization_summary(
    step_plan: CompiledStepPlan,
) -> MainFlowMaterializationPlanSummary | None:
    plan = step_plan.materialized_output
    if plan is None:
        return None
    return MainFlowMaterializationPlanSummary(
        output_dir=str(plan.output_dir),
        backend=str(plan.backend),
        plate_root=str(plan.dataset_root),
        sub_dir=str(plan.sub_dir),
        analysis_results_dir=(
            plan.for_plan_main_flow_materialization_summary()
        ),
    )


def _viewer_streaming_summaries(
    step_plan: CompiledStepPlan,
) -> tuple[ViewerStreamingPlanSummary, ...]:
    summaries = []
    for config_key, config in step_plan.streaming_configs.items():
        effective_config = to_jsonable(config)
        if not isinstance(effective_config, dict):
            raise TypeError(
                "Compiled streaming config projection must be a JSON object; "
                f"got {type(effective_config).__name__}."
            )
        summaries.append(
            ViewerStreamingPlanSummary(
                config_key=str(config_key),
                viewer_type=config.viewer_family.viewer_type(),
                backend=str(config.viewer_family.backend.value),
                effective_config=effective_config,
            )
        )
    return tuple(summaries)


def _artifact_input_summary(plan) -> ArtifactInputPlanSummary:
    return ArtifactInputPlanSummary(
        name=str(plan.name),
        kind=str(plan.artifact_type.value),
        path=str(plan.path),
        group_keys=plan.group_scope.keys,
        paths_by_group=_artifact_paths_by_group(plan),
        source_step_id=plan.source_step_id,
        source_step_scope_id=plan.source_step_scope_id,
    )


def _artifact_summary(
    context,
    step_plan: CompiledStepPlan,
    output_key: str,
    plan,
) -> ArtifactPlanSummary:
    return ArtifactPlanSummary(
        name=str(plan.name),
        kind=str(plan.artifact_type.value),
        path=str(plan.path),
        group_keys=plan.group_scope.keys,
        paths_by_group=_artifact_paths_by_group(plan),
        materialization=_artifact_materialization_summary(
            context,
            step_plan,
            output_key,
            plan,
        ),
    )


def _artifact_paths_by_group(plan) -> tuple[JsonObject, ...]:
    return plan.path_entries_by_group()


def _artifact_materialization_summary(
    context,
    step_plan: CompiledStepPlan,
    output_key: str,
    output_plan,
) -> ArtifactMaterializationPlanSummary | None:
    persistent_plan = step_plan.runtime_artifact_materialization
    if not output_plan.has_materialization():
        return None

    step_plan.require_function_execution_ready()

    preview = planned_materialization_preview(
        context=context,
        plan=step_plan,
        output_key=output_key,
        output_plan=output_plan,
    )
    paths = ()
    filename_uses_source_identity = (
        output_plan.materialization_uses_source_identity_filename()
    )
    runtime_metadata_can_refine_paths = False
    if preview is not None:
        paths = tuple(
            ArtifactMaterializationPathSummary(
                group_key=path.group_key,
                shared_output_stem=path.shared_output_stem,
                candidate_paths=path.candidate_paths,
            )
            for path in preview.paths
        )
        filename_uses_source_identity = preview.filename_uses_source_identity
        runtime_metadata_can_refine_paths = preview.runtime_metadata_can_refine_paths

    note = None
    if runtime_metadata_can_refine_paths:
        note = "Runtime payload metadata can split or refine candidate filenames."

    return ArtifactMaterializationPlanSummary(
        persistent_enabled=persistent_plan.persistent_enabled,
        persistent_backend=persistent_plan.persistent_backend,
        analysis_output_dir=str(step_plan.artifact_analysis_output_dir),
        paths=paths,
        runtime_resolved=False,
        filename_uses_source_identity=filename_uses_source_identity,
        runtime_metadata_can_refine_paths=runtime_metadata_can_refine_paths,
        note=note,
    )


def _source_workspace_summary(
    projection: VirtualWorkspaceSourceProjection,
    *,
    axes: tuple[str, ...],
) -> SourceWorkspaceSummary:
    full_virtual_paths = projection.all_pipeline_start_files()
    records = tuple(
        _source_workspace_record(projection, full_virtual_path)
        for full_virtual_path in full_virtual_paths[
            :MAX_INSPECTION_SOURCE_WORKSPACE_FILES
        ]
    )
    return SourceWorkspaceSummary(
        file_count=len(full_virtual_paths),
        files=records,
        truncated_file_count=max(0, len(full_virtual_paths) - len(records)),
        axis_file_counts={
            axis: len(projection.pipeline_start_files(axis_id=axis))
            for axis in axes[:MAX_INSPECTION_AXES]
        },
    )


def _source_workspace_record(
    projection: VirtualWorkspaceSourceProjection,
    full_virtual_path: str,
) -> SourceWorkspaceFileRecord:
    virtual_path = _relative_virtual_path(projection, full_virtual_path)
    lookup = VirtualWorkspacePathLookup.from_paths(virtual_path, full_virtual_path)
    metadata = projection.source_metadata_for(lookup)
    source_metadata = {} if metadata is None else to_jsonable(metadata)
    if not isinstance(source_metadata, dict):
        source_metadata = {}
    return SourceWorkspaceFileRecord(
        virtual_path=virtual_path,
        full_virtual_path=full_virtual_path,
        source_path=projection.source_path_for(lookup),
        source_metadata=source_metadata,
    )


def _relative_virtual_path(
    projection: VirtualWorkspaceSourceProjection,
    full_virtual_path: str,
) -> str:
    return projection.for_projection_relative_virtual_path(full_virtual_path)
