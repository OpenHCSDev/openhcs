"""Analysis result consolidation after a plate execution (a post-execute hook)."""

from __future__ import annotations

import logging
from collections.abc import Callable, Iterable, Mapping
from dataclasses import dataclass
from pathlib import Path

import pandas as pd
from arraypipe.axes.axis_declarations import AxisFamily
from arraypipe.context.processing_context import ExecutingContext
from arraypipe.execution.compiled_step_plan import CompiledStepPlan
from arraypipe.materialization.outputs import Output
from arraypipe.steps.function_artifact_materialization import (
    MaterializedRuntimeArtifact,
    RuntimeArtifactMaterialization,
)
from arraypipe.util.post_execute import PostExecuteHook
from polystore.filemanager import FileManager

from openhcs.domains.microscopy.config import (
    AnalysisConsolidationConfig,
    PlateMetadataConfig,
)
from openhcs.processing.backends.analysis.consolidate_analysis_results import (
    consolidate_runtime_analysis_table_output_groups,
)
from openhcs.processing.backends.analysis.consolidate_analysis_sources import (
    AnalysisSummaryWriter,
    RuntimeAnalysisTableOutput,
    analysis_file_path_is_included,
    consolidated_analysis_summary_csv,
)

logger = logging.getLogger(__name__)


@dataclass(frozen=True, slots=True)
class RuntimeAnalysisSummaryDestination:
    """Compiled persistent destination shared by runtime analysis outputs."""

    backend: str
    images_dir: str


@dataclass(frozen=True, slots=True)
class RuntimeAnalysisDirectoryInputs:
    """One result directory's observed tables and compiled storage context."""

    outputs: tuple[RuntimeAnalysisTableOutput, ...]
    destination: RuntimeAnalysisSummaryDestination


@dataclass(frozen=True, slots=True)
class RuntimeAnalysisConsolidationInputs:
    """Execution-ledger tables and their compiled summary destination."""

    groups: Mapping[Path, RuntimeAnalysisDirectoryInputs]
    destination: RuntimeAnalysisSummaryDestination

    @property
    def outputs_by_directory(
        self,
    ) -> Mapping[Path, tuple[RuntimeAnalysisTableOutput, ...]]:
        return {directory: group.outputs for directory, group in self.groups.items()}

    @classmethod
    def _from_persistent_outputs(
        cls,
        config: AnalysisConsolidationConfig,
        plan: CompiledStepPlan,
        materialization: RuntimeArtifactMaterialization,
        outputs_for_backend: Callable[[str], Iterable[tuple[Path, str]]],
    ) -> RuntimeAnalysisConsolidationInputs | None:
        """Filter persistent outputs for one step plan and bind table destinations."""
        if not plan.runtime_artifact_materialization.persistent_enabled:
            return None
        backend = plan.runtime_artifact_materialization.require_persistent_backend()
        return cls._from_table_contents(
            config,
            plan,
            materialization,
            (
                (path, text)
                for path, text in outputs_for_backend(backend)
                if analysis_file_path_is_included(
                    path,
                    analysis_consolidation_config=config,
                )
            ),
        )

    @classmethod
    def from_saved_outputs(
        cls,
        config: AnalysisConsolidationConfig,
        plan: CompiledStepPlan,
        saved: MaterializedRuntimeArtifact,
    ) -> RuntimeAnalysisConsolidationInputs | None:
        """Project the writer's actual saved CSV content without rendering again."""
        return cls._from_persistent_outputs(
            config,
            plan,
            saved.materialization,
            lambda backend: (
                (Path(output.path), output.require_text_content())
                for output in saved.outputs_by_backend.get(backend, ())
            ),
        )

    @classmethod
    def from_reused_outputs(
        cls,
        config: AnalysisConsolidationConfig,
        context: ExecutingContext,
        plan: CompiledStepPlan,
        materialization: RuntimeArtifactMaterialization,
        outputs: tuple[Output, ...],
    ) -> RuntimeAnalysisConsolidationInputs | None:
        """Read exact historical CSV text for explicitly reused debug outputs."""
        return cls._from_persistent_outputs(
            config,
            plan,
            materialization,
            lambda backend: (
                (Path(output.path), context.filemanager.load_text(output.path, backend))
                for output in outputs
            ),
        )

    @classmethod
    def _from_table_contents(
        cls,
        config: AnalysisConsolidationConfig,
        plan: CompiledStepPlan,
        materialization: RuntimeArtifactMaterialization,
        contents: Iterable[tuple[Path, str]],
    ) -> RuntimeAnalysisConsolidationInputs | None:
        """Bind table identity and destinations from this one materialization."""
        if not config.enabled:
            return None
        backend = plan.runtime_artifact_materialization.require_persistent_backend()
        destination = RuntimeAnalysisSummaryDestination(
            backend=backend,
            images_dir=plan.artifact_images_dir,
        )
        output_groups: dict[
            tuple[Path, RuntimeAnalysisSummaryDestination],
            list[RuntimeAnalysisTableOutput],
        ] = {}
        for output_dir, output_path, content in (
            materialization.spec.observed_runtime_export_contents(contents)
        ):
            output_groups.setdefault((output_dir, destination), []).append(
                runtime_analysis_table_output(
                    materialization,
                    output_path=output_path,
                    csv_content=content,
                    pipeline_position=plan.pipeline_position,
                )
            )
        return cls._from_groups(
            output_groups,
            {RuntimeAnalysisSummaryDestination(backend, str(plan.output_dir))},
        )

    @classmethod
    def combine(
        cls,
        inputs: Iterable[RuntimeAnalysisConsolidationInputs | None],
    ) -> RuntimeAnalysisConsolidationInputs | None:
        """Combine actual rendered projections without revisiting their payloads."""
        output_groups: dict[
            tuple[Path, RuntimeAnalysisSummaryDestination], list[RuntimeAnalysisTableOutput]
        ] = {}
        destinations: set[RuntimeAnalysisSummaryDestination] = set()
        seen_paths: set[tuple[str, Path]] = set()
        for item in inputs:
            if item is None:
                continue
            destinations.add(item.destination)
            for directory, group in item.groups.items():
                for output in group.outputs:
                    identity = (group.destination.backend, output.path)
                    if identity in seen_paths:
                        continue
                    seen_paths.add(identity)
                    output_groups.setdefault((directory, group.destination), []).append(output)
        return cls._from_groups(output_groups, destinations)


    @classmethod
    def _from_groups(
        cls,
        output_groups: Mapping[
            tuple[Path, RuntimeAnalysisSummaryDestination], list[RuntimeAnalysisTableOutput]
        ],
        destinations: set[RuntimeAnalysisSummaryDestination],
    ) -> RuntimeAnalysisConsolidationInputs | None:
        """Require one compiled summary destination for the projected tables."""
        if not output_groups:
            return None
        if len(destinations) != 1:
            raise RuntimeError(
                "Analysis outputs do not share one compiled main-flow summary destination: "
                f"{sorted(destinations, key=lambda value: (value.backend, value.images_dir))!r}."
            )
        return cls(
            groups={
                directory: RuntimeAnalysisDirectoryInputs(
                    outputs=tuple(outputs), destination=destination,
                )
                for (directory, destination), outputs in output_groups.items()
            },
            destination=next(iter(destinations)),
        )


@dataclass(frozen=True, slots=True)
class FileManagerAnalysisSummaryWriter(AnalysisSummaryWriter):
    """Persist summaries through the compiled PolyStore destination."""

    filemanager: FileManager
    destinations: Mapping[Path, RuntimeAnalysisSummaryDestination]

    def write(
        self,
        summary_df: pd.DataFrame,
        *,
        output_path: Path,
        results_dir: Path,
        analysis_consolidation_config: AnalysisConsolidationConfig,
        plate_metadata_config: PlateMetadataConfig,
    ) -> None:
        destination = self.destinations[results_dir]
        content = consolidated_analysis_summary_csv(
            summary_df,
            results_dir,
            analysis_consolidation_config,
            plate_metadata_config,
        )
        self.filemanager.ensure_directory(
            output_path.parent,
            destination.backend,
        )
        save_kwargs = self.filemanager.contextual_save_kwargs(
            destination.backend,
            images_dir=destination.images_dir,
        )
        self.filemanager.save(
            content,
            str(output_path),
            destination.backend,
            **save_kwargs,
        )


@dataclass(frozen=True)
class AnalysisConsolidationHook(PostExecuteHook):
    """Consolidate the analysis tables this execution saved into plate summaries."""

    hook_name = "analysis_consolidation"

    analysis_consolidation_config: AnalysisConsolidationConfig
    plate_metadata_config: PlateMetadataConfig

    @classmethod
    def bind(cls, global_config) -> AnalysisConsolidationHook:
        return cls(
            analysis_consolidation_config=global_config.analysis_consolidation_config,
            plate_metadata_config=global_config.plate_metadata_config,
        )

    def observe_saved_outputs(self, context, plan, saved):
        del context
        return RuntimeAnalysisConsolidationInputs.from_saved_outputs(
            self.analysis_consolidation_config, plan, saved
        )

    def observe_reused_outputs(self, context, plan, materialization, outputs):
        return RuntimeAnalysisConsolidationInputs.from_reused_outputs(
            self.analysis_consolidation_config, context, plan, materialization, outputs
        )

    @classmethod
    def combine(cls, observations):
        return RuntimeAnalysisConsolidationInputs.combine(observations)

    def run(
        self,
        executed_contexts: Mapping[str, ExecutingContext],
        observation: RuntimeAnalysisConsolidationInputs,
    ) -> None:
        if not self.analysis_consolidation_config.enabled:
            logger.info("CONSOLIDATION: Disabled")
            return
        first_context = next(iter(executed_contexts.values()))
        output_dataset_root = first_context.require_output_dataset_root()

        successful_dirs, failed_dirs = consolidate_runtime_analysis_table_output_groups(
            analysis_outputs_by_directory=observation.outputs_by_directory,
            plate_path=output_dataset_root,
            analysis_consolidation_config=self.analysis_consolidation_config,
            plate_metadata_config=self.plate_metadata_config,
            summary_writer=FileManagerAnalysisSummaryWriter(
                filemanager=first_context.filemanager,
                destinations={
                    **{
                        directory: group.destination
                        for directory, group in observation.groups.items()
                    },
                    output_dataset_root: observation.destination,
                },
            ),
        )
        if failed_dirs:
            raise RuntimeError(
                "Analysis consolidation failed for execution-owned outputs: "
                f"{failed_dirs!r}."
            )
        logger.info("CONSOLIDATION: %d directories consolidated", len(successful_dirs))


def runtime_analysis_table_output(
    materialization: RuntimeArtifactMaterialization,
    *,
    output_path: Path,
    csv_content: str,
    pipeline_position: int,
) -> RuntimeAnalysisTableOutput:
    """Project table identity from the typed runtime address, never its filename."""

    scope = materialization.record.key.scope
    partition_axis = AxisFamily.active().partition_axis()
    well_id = scope.value_text_for_component(partition_axis)
    if well_id is None:
        raise ValueError(
            f"Analysis consolidation requires a {partition_axis.name} coordinate in "
            f"the runtime artifact scope for {materialization.output_plan.name!r}."
        )
    coordinate_segments = tuple(
        f"{component.name}-{value}"
        for component, value in scope.presentation_component_values
        if component is not partition_axis
    )

    analysis_type = "_".join(
        (
            *coordinate_segments,
            f"{materialization.output_plan.name}_step{pipeline_position}",
        )
    )
    return RuntimeAnalysisTableOutput(
        path=output_path,
        well_id=well_id,
        analysis_type=analysis_type,
        csv_content=csv_content,
    )
