"""Typed step-dependency records for compiled pipeline execution."""

from __future__ import annotations

from abc import ABC
from dataclasses import dataclass
from pathlib import Path
from typing import ClassVar

from openhcs.constants.constants import Backend
from openhcs.core.callable.function_patterns import (
    InvocationArtifactInputEdgePlan,
    MainFlowInputProjection,
    RuntimeInvocationDomain,
)
from openhcs.core.payload.runtime_plane_projection import (
    RuntimePlaneAxisValueProjection,
    RuntimeSlicePlaneAxis,
)
from openhcs.core.payload.runtime_slice_projection import RuntimeSliceProjection
from openhcs.core.source.source_binding_roles import PrimaryPlaneRole



@dataclass(frozen=True, slots=True)
class StepInputDependency(ABC):
    """Where one compiled step's main input comes from; each case is a subclass."""

    is_resolved: ClassVar[bool] = True
    """Whether compiled planning can use this dependency."""

    def predecessor_step_index(self) -> int | None:
        """The exact upstream compiled step, if one exists."""

        return None

    def uses_pipeline_start_anchors(self) -> bool:
        """Only a pipeline-start main input is filtered against raw source bindings."""

        return False

    def require_pipeline_start(self) -> None:
        """Prove that this terminal dependency reaches the pipeline source."""

        raise ValueError(
            "Terminal step-input dependency is not pipeline-start: "
            f"{type(self).__name__}."
        )

    def default_input_dir(self, planner: PathPlanner) -> Path:
        """The directory the step reads when its plan names none."""

        raise ValueError(f"Step main input dependency is unresolved: {self!r}.")

    def default_output_dir(self, planner: PathPlanner, input_dir: Path) -> Path:
        """The directory the step writes when its plan names none."""

        return input_dir

    def answer_is_resolved(self, producer_index) -> StepInputDependency:
        """Answer is_resolved branch on openhcs.core.util.step_dependencies.StepInputDependency."""
        return self

    def answer_uses_pipeline_start_anchors(self, binding, request, owner, edge: InvocationArtifactInputEdgePlan, SourceUniverseRequest):
        """Answer uses_pipeline_start_anchors branch on openhcs.core.util.step_dependencies.StepInputDependency."""
        return None

    def handle_detect_patterns(self, source_projection, plan, source_files):
        """Dispatch behavior for _detect_patterns."""
        return source_files

    def handle_filter_matching_files_for_group(self, matching_files: list[str], owner) -> list[str]:
        """Dispatch behavior for _filter_matching_files_for_group."""
        if owner.compiled_group.runtime_domain is RuntimeInvocationDomain.ARTIFACT_MANAGED:
            return matching_files
        if owner.main_flow_source_binding_plan.has_primary_content:
            return matching_files
        group_component = owner.execution_plan.execution_group_scope.component
        component_value = owner.component_value
        if group_component is None or component_value is None:
            return matching_files
        parser = owner.context.microscope_handler.parser
        filtered = owner.context.runtime_pattern_discovery_cache.files_for_component(parser, matching_files, group_component, component_value)
        if not filtered:
            raise ValueError(f'Pattern group {owner.pattern_repr} for {group_component}={component_value!r} matched files, but none carried the expected grouped component. Matched files: {matching_files}')
        return filtered

    def handle_filter_matching_files_for_source_bindings(self, matching_files: list[str], owner, SourceBindingCandidateMatcher, SourceBindingMatchedImageSet) -> list[str]:
        """Dispatch behavior for _filter_matching_files_for_source_bindings."""
        source_binding_plan = owner.main_flow_source_binding_plan
        if not source_binding_plan.has_primary_content:
            return matching_files
        bindings = tuple((binding for binding in source_binding_plan.bindings if binding.projection_role is PrimaryPlaneRole))
        if not bindings:
            return matching_files
        selector_bindings = SourceBindingCandidateMatcher.selector_bindings(bindings)
        source_context = owner._source_binding_candidate_context()
        if not selector_bindings and (not source_context.source_projections_by_virtual_path):
            return matching_files
        compatible = list(SourceBindingMatchedImageSet.from_plan(bindings=bindings, match_plan=source_binding_plan.match_plan, source_context=source_context, identity_policy=owner.context.source_image_set_identity_policy).expand(matching_files, source_universe=owner._source_binding_load_universe()))
        if compatible:
            return compatible
        raise ValueError(f'Source-bound step {owner.execution_plan.step_name!r} resolved no files for image bindings {[binding.alias for binding in bindings]!r} in pattern {owner.pattern_repr}. Matched files before source filtering: {matching_files!r}.')

    def handle_load_input_stack(self, plan):
        """Dispatch behavior for load_input_stack."""
        return Backend(plan.read_backend)

    def validate_connectivity(
        self,
        *,
        step_name: str,
        step_plan: object,
        plans: object,
        steps: object,
    ) -> None:
        """Validate path connectivity for this dependency on a compiled step."""
        del step_name, step_plan, plans, steps

    def when_step_output_scope(
        self,
        on_scope_id: object,
        *,
        default: object,
    ) -> object:
        """Invoke ``on_scope_id`` when this dependency comes from a prior step output."""
        del on_scope_id
        return default


@dataclass(frozen=True, slots=True)
class UnresolvedStepInput(StepInputDependency):
    """Not yet resolved by compilation."""

    is_resolved = False

    def answer_is_resolved(self, producer_index) -> StepInputDependency:
        raise RuntimeError(f'Main-flow-preserving step {producer_index} has no resolved main-input dependency.')

    def validate_connectivity(
        self,
        *,
        step_name: str,
        step_plan: object,
        plans: object,
        steps: object,
    ) -> None:
        del step_plan, plans, steps
        raise ValueError(f"Step {step_name} has unresolved main input dependency.")


@dataclass(frozen=True, slots=True)
class BuildOutputPathStepInputDependency(StepInputDependency):
    """Input dependency whose default output directory comes from planner build output."""

    def default_output_dir(self, planner: PathPlanner, input_dir: Path) -> Path:
        return planner.paths.build_output_path()


@dataclass(frozen=True, slots=True)
class NoMainFlowInput(BuildOutputPathStepInputDependency):
    """The step reads no main-flow image stack."""

    def default_input_dir(self, planner: PathPlanner) -> Path:
        return planner.paths.build_output_path()


@dataclass(frozen=True, slots=True)
class PipelineStartInput(BuildOutputPathStepInputDependency):
    """The step reads the pipeline's source planes."""

    def uses_pipeline_start_anchors(self) -> bool:
        return True

    def require_pipeline_start(self) -> None:
        return None

    def default_input_dir(self, planner: PathPlanner) -> Path:
        return planner.initial_input

    def answer_uses_pipeline_start_anchors(self, binding, request, owner, edge: InvocationArtifactInputEdgePlan, SourceUniverseRequest):
        return binding.origin.handle_answer_uses_pipeline_start_anchors(request, owner, edge, binding, SourceUniverseRequest)

    def handle_detect_patterns(self, source_projection, plan, source_files):
        if source_projection is not None:
            source_files = source_projection.pipeline_start_files(axis_id=plan.axis_id)
        return source_files


@dataclass(frozen=True, slots=True)
class StepOutputInput(StepInputDependency):
    """The step reads one upstream step's main-flow output."""

    source_step_index: int
    source_step_scope_id: str

    def __post_init__(self) -> None:
        if not self.source_step_scope_id:
            raise ValueError("StepOutputInput requires source_step_scope_id.")

    def predecessor_step_index(self) -> int:
        return self.source_step_index

    def default_input_dir(self, planner: PathPlanner) -> Path:
        return Path(planner.plans[self.source_step_index].output_dir)

    def handle_filter_matching_files_for_group(self, matching_files: list[str], owner) -> list[str]:
        return matching_files

    def handle_filter_matching_files_for_source_bindings(self, matching_files: list[str], owner, SourceBindingCandidateMatcher, SourceBindingMatchedImageSet) -> list[str]:
        return matching_files

    def handle_load_input_stack(self, plan):
        return Backend.MEMORY

    def validate_connectivity(
        self,
        *,
        step_name: str,
        step_plan: object,
        plans: object,
        steps: object,
    ) -> None:
        curr_in = step_plan.input_dir
        source_out = plans[self.source_step_index].output_dir
        if curr_in != source_out:
            has_artifact_bridge = any(
                inp.source_step_id in [self.source_step_index, "prev"]
                or inp.source_step_scope_id == self.source_step_scope_id
                for inp in step_plan.artifact_inputs.values()
            )
            if not has_artifact_bridge:
                producer_name = steps[self.source_step_index].name
                raise ValueError(f"Disconnect: {producer_name} -> {step_name}")

    def when_step_output_scope(
        self,
        on_scope_id: object,
        *,
        default: object,
    ) -> object:
        del default
        return on_scope_id(self.source_step_scope_id)
