"""Authoritative contribution contract for composed pipeline demonstrations."""

from __future__ import annotations

from collections.abc import Callable, Sequence
from dataclasses import dataclass, field
from pathlib import Path

from arraypipe.array_callable.function_pattern_syntax import AuthoredFunctionPattern
from arraypipe.dataset_sources.source_bindings_config import LazySourceBindingsConfig
from arraypipe.config.pipeline_config import (
    LazyPathPlanningConfig,
    PipelineConfig,
)
from arraypipe.config.streaming_config_base import PartitionFilterConfig
from arraypipe.array_pipeline.compiled_step_plan import CompiledStepPlan
from arraypipe.payload.aligned_image_slice_context import AlignedImageSliceContext
from arraypipe.dataset_sources.source_bindings import NamedSourceBinding
from arraypipe.dataset_sources.source_matchers import SourceFileName, TextEquals
from arraypipe.dataset_sources.source_metadata_filters import SourceFilterClause
from arraypipe.dataset_sources.source_selectors import ComponentSelector, SourceSelector
from arraypipe.array_steps.function_step import FunctionStep
from arraypipe.util.stated_types import require_stream_producer_identity
from polystore.streaming.identity import StreamProducerIdentity, StreamProducerOrigin
from objectstate import LazyDataclassFactory

from openhcs.domains.microscopy.axes import Microscopy
from openhcs.runtime.viewer.viewer_streaming_configs import LazyNapariStreamingConfig


def exact_filename_source_binding(
    *,
    alias: str,
    filename: str,
    well: str,
    site: str,
    channel: str,
    z_index: str,
    timepoint: str,
) -> NamedSourceBinding:
    """Bind one exact loose image filename to its declared microscopy coordinates."""
    return NamedSourceBinding(
        alias=alias,
        selector=SourceSelector(
            filters=(
                SourceFilterClause(
                    subject=SourceFileName,
                    match_type=TextEquals,
                    value=filename,
                ),
            ),
        ),
        component_identity=(
            ComponentSelector(Microscopy.Well, well),
            ComponentSelector(Microscopy.Site, site),
            ComponentSelector(Microscopy.Channel, channel),
            ComponentSelector(Microscopy.ZIndex, z_index),
            ComponentSelector(Microscopy.Timepoint, timepoint),
        ),
    )


@dataclass(frozen=True, kw_only=True)
class PresetPipelineInputs:
    """Shared input-plate and output-directory boundary for preset pipelines."""

    plate_path: Path
    output_root: Path
    viewer_port: int = 5888

    def napari_stream(self, colormap: str) -> LazyNapariStreamingConfig:
        """Build a persistent Napari streaming config bound to this preset's viewer port."""
        return LazyNapariStreamingConfig(
            enabled=True,
            persistent=True,
            port=self.viewer_port,
            colormap=colormap,
        )

    def build_pipeline_config(
        self,
        *,
        dataset_source: type[object],
        partition_filter: str,
        bindings: tuple[NamedSourceBinding, ...],
        source_voxel_spacing: tuple[float, float, float] | None = None,
    ) -> PipelineConfig:
        """Build the shared source-binding and materialization PipelineConfig."""
        source_bindings_config = (
            LazySourceBindingsConfig(bindings=bindings)
            if source_voxel_spacing is None
            else LazySourceBindingsConfig(
                bindings=bindings,
                source_voxel_spacing=source_voxel_spacing,
            )
        )
        return PipelineConfig(
            dataset_source=dataset_source,
            partition_filter_config=LazyDataclassFactory.make_lazy_simple(
                PartitionFilterConfig
            )(partition_filter=partition_filter),
            path_planning_config=LazyPathPlanningConfig(
                partition_filter=0,
                global_output_folder=self.output_root.expanduser().resolve(),
            ),
            materialization_results_path=Path("results"),
            materialize_runtime_artifacts=True,
            source_bindings_config=source_bindings_config,
        )


@dataclass(frozen=True, slots=True)
class PipelineDemoContribution:
    """One self-contained pipeline declaration accepted by demo schedulers."""

    demo_id: str
    title: str
    plate_path: Path
    pipeline_config: PipelineConfig
    pipeline_steps: tuple[FunctionStep, ...]
    presentation_identity: StreamProducerIdentity
    supporting_presentation_identities: tuple[StreamProducerIdentity, ...] = ()
    prepare: Callable[[], None] | None = field(
        default=None,
        repr=False,
        compare=False,
    )
    biological_question: str | None = None

    def __post_init__(self) -> None:
        if not self.demo_id.strip():
            raise ValueError("Pipeline demo contribution demo_id must be non-empty.")
        if not self.title.strip():
            raise ValueError("Pipeline demo contribution title must be non-empty.")
        if not self.pipeline_steps:
            raise TypeError(
                "Pipeline demo contribution pipeline_steps must be a non-empty "
                "tuple of FunctionStep declarations."
            )
        if self.prepare is not None and not callable(self.prepare):
            raise TypeError("Pipeline demo contribution prepare must be callable.")
        if self.biological_question is not None and (
            not isinstance(self.biological_question, str)
            or not self.biological_question.strip()
        ):
            raise ValueError(
                "Pipeline demo contribution biological_question must be non-empty."
            )

        step_names = tuple(step.name for step in self.pipeline_steps)
        for identity in self.presentation_identities:
            self._validate_presentation_identity(identity, step_names)

    @property
    def presentation_identities(self) -> tuple[StreamProducerIdentity, ...]:
        """Return the primary visual followed by supporting visual declarations."""

        return (
            self.presentation_identity,
            *self.supporting_presentation_identities,
        )

    @staticmethod
    def _validate_presentation_identity(
        identity: StreamProducerIdentity,
        step_names: tuple[str, ...],
    ) -> None:
        require_stream_producer_identity(
            identity,
            "Pipeline demo presentation identities must be "
            "StreamProducerIdentity declarations.",
        )
        has_runtime_scope = any(
            value is not None
            for value in (
                identity.pipeline_position,
                identity.step_scope_id,
                identity.invocation_key,
            )
        )
        is_declaration_pipeline_producer = (
            identity.origin == StreamProducerOrigin.PIPELINE.value
            and bool(identity.step_name)
        )
        if not is_declaration_pipeline_producer or has_runtime_scope:
            raise ValueError(
                "Pipeline demo presentation identities must be declaration-time "
                "pipeline producers without compiled/runtime scope."
            )
        if step_names.count(identity.step_name) != 1:
            raise ValueError(
                "Pipeline demo presentation identity must name exactly one "
                f"declared FunctionStep: {identity.step_name!r}."
            )

    @staticmethod
    def artifact_presentation(
        step_name: str,
        output_key: str,
        artifact_kind: str,
    ) -> StreamProducerIdentity:
        """Build a declaration-time artifact stream identity for one pipeline step."""
        return StreamProducerIdentity.pipeline_output(
            output_kind=CompiledStepPlan.ARTIFACT_OUTPUT_KIND,
            output_key=output_key,
            projection_key=output_key,
            step_name=step_name,
            pipeline_position=None,
            artifact_kind=artifact_kind,
        )

    @staticmethod
    def main_flow_presentation(
        step_name: str,
        output_key: str = AlignedImageSliceContext.ANONYMOUS_MAIN_FLOW_OUTPUT_KEY,
        *,
        artifact_kind: str | None = None,
    ) -> StreamProducerIdentity:
        """Build a declaration-time main-flow stream identity for one pipeline step."""
        return StreamProducerIdentity.pipeline_output(
            output_kind=AlignedImageSliceContext.MAIN_FLOW_OUTPUT_KIND,
            output_key=output_key,
            projection_key=AlignedImageSliceContext.MAIN_FLOW_OUTPUT_KIND,
            step_name=step_name,
            pipeline_position=None,
            artifact_kind=artifact_kind,
        )

    @staticmethod
    def single_step_for_callable(
        pipeline_steps: Sequence[FunctionStep],
        target_callable: object,
        *,
        error_message: str,
    ) -> FunctionStep:
        """Return the unique step whose first authored callable is ``target_callable``."""
        matches = tuple(
            step
            for step in pipeline_steps
            if AuthoredFunctionPattern.first_callable(step.func) is target_callable
        )
        if len(matches) != 1:
            raise ValueError(error_message)
        return matches[0]
