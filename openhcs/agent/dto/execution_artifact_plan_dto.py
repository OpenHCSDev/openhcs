from __future__ import annotations

from dataclasses import dataclass, field

from python_introspect import JsonObject

from formbridge.contracts import AgentError, AgentResultEnvelope
from openhcs.core.artifacts.plans import SourceStepReferenceMixin
from openhcs.core.callable.function_patterns import StepIndexStepNameMixin
from openhcs.core.config.streaming_config_declarations import ViewerType


@dataclass(frozen=True, slots=True)
class PipelineSourceArtifactPlanInspectionRequest:
    """Compile pycodified pipeline source and inspect bounded artifact planning."""

    plate_path: str
    pipeline_source: str
    axis_filter: tuple[str, ...] = ()
    global_config_id: str | None = None

    @classmethod
    def from_fields(
        cls,
        *,
        plate_path: str,
        pipeline_source: str,
        axis_filter: list[str] | None = None,
        global_config_id: str | None = None,
    ) -> PipelineSourceArtifactPlanInspectionRequest:
        return cls(
            plate_path=plate_path,
            pipeline_source=pipeline_source,
            axis_filter=tuple(axis_filter or ()),
            global_config_id=global_config_id,
        )


@dataclass(frozen=True, slots=True)
class ArtifactMaterializationPathSummary:
    group_key: str | None
    shared_output_stem: str
    candidate_paths: tuple[str, ...] = ()


@dataclass(frozen=True, slots=True)
class ArtifactMaterializationPlanSummary:
    persistent_enabled: bool
    persistent_backend: str | None = None
    analysis_output_dir: str | None = None
    paths: tuple[ArtifactMaterializationPathSummary, ...] = ()
    runtime_resolved: bool = False
    disabled: bool = False
    filename_uses_source_identity: bool = False
    runtime_metadata_can_refine_paths: bool = False
    note: str | None = None


@dataclass(frozen=True, slots=True)
class ArtifactStoragePlanSummary:
    name: str
    kind: str
    path: str
    group_keys: tuple[str | None, ...] = ()
    paths_by_group: tuple[JsonObject, ...] = ()


@dataclass(frozen=True, slots=True)
class ArtifactInputPlanSummary(SourceStepReferenceMixin, ArtifactStoragePlanSummary):
    """Summary of one consumed artifact plan."""


@dataclass(frozen=True, slots=True)
class ArtifactPlanSummary(ArtifactStoragePlanSummary):
    materialization: ArtifactMaterializationPlanSummary | None = None


@dataclass(frozen=True, slots=True)
class MainFlowMaterializationPlanSummary:
    """Compiled persistent checkpoint for a step's ordinary main-flow result."""

    output_dir: str
    backend: str
    plate_root: str
    sub_dir: str
    analysis_results_dir: str | None = None


@dataclass(frozen=True, slots=True)
class ViewerStreamingPlanSummary:
    """One enabled, compile-resolved viewer config attached to a step plan."""

    config_key: str
    viewer_type: ViewerType
    backend: str
    effective_config: JsonObject = field(default_factory=dict)


@dataclass(frozen=True, slots=True, kw_only=True)
class CompiledStepPlanSummary(StepIndexStepNameMixin):
    output_dir: str | None
    main_flow_axis_persistence_enabled: bool | None = None
    execution_groups: tuple[str | None, ...] = ()
    main_flow_materialization: MainFlowMaterializationPlanSummary | None = None
    viewer_streaming: tuple[ViewerStreamingPlanSummary, ...] = ()
    artifact_inputs: tuple[ArtifactInputPlanSummary, ...] = ()
    artifact_outputs: tuple[ArtifactPlanSummary, ...] = ()
    truncated_artifact_input_count: int = 0
    truncated_artifact_output_count: int = 0


@dataclass(frozen=True, slots=True)
class SourceWorkspaceFileRecord:
    """One source image exposed through the OpenHCS virtual workspace."""

    virtual_path: str
    full_virtual_path: str
    source_path: str | None = None
    source_metadata: JsonObject = field(default_factory=dict)


@dataclass(frozen=True, slots=True)
class SourceWorkspaceSummary:
    """Counts source-bound virtual files, not the total plate image inventory.

    Zero files means no source-bound virtual mappings were compiled. Native
    microscope input may still be available through the plate handler. Plate
    inspection and selected-plate image inventory report those physical inputs.
    """

    file_count: int = 0
    files: tuple[SourceWorkspaceFileRecord, ...] = ()
    truncated_file_count: int = 0
    axis_file_counts: JsonObject = field(default_factory=dict)


@dataclass(frozen=True, slots=True, kw_only=True)
class ArtifactPlanInspection(AgentResultEnvelope):
    schema_version: str
    plate_path: str
    axis_filter: tuple[str, ...] = ()
    axis_count: int = 0
    axes: tuple[str, ...] = ()
    truncated_axis_count: int = 0
    step_count: int = 0
    steps: tuple[CompiledStepPlanSummary, ...] = ()
    truncated_step_count: int = 0
    worker_assignments: JsonObject = field(default_factory=dict)
    source_workspace: SourceWorkspaceSummary = field(
        default_factory=SourceWorkspaceSummary
    )
    progress_event_count: int = 0
    errors: tuple[AgentError, ...] = ()
