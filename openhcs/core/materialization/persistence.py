"""Shared persistence and export-observation policies for materialized artifacts."""

from __future__ import annotations

from collections.abc import Iterable
from pathlib import Path


from openhcs.core.materialization.core import MaterializationSpec
from openhcs.domains.microscopy.config import AnalysisConsolidationConfig


class TerminalMaterializationSpec(MaterializationSpec):
    """Retain internal artifacts without declaring an external pipeline export."""

    def participates_in_runtime_export_observation(self) -> bool:
        return False

    def filename_qualifier(self, output_plan: ArtifactOutputPlan) -> str | None:
        """Retain the compiled image role without changing its source address."""
        return output_plan.retained_filename_qualifier()

    def _from_table_contents(self, config: AnalysisConsolidationConfig, plan, contents: Iterable[tuple[Path, str]], materialization, owner, RuntimeAnalysisSummaryDestination, runtime_analysis_table_output):
        return None

    def for_participates_in_runtime_export_observation_from_output_specs(self, spec):
        return ()

    def for_participates_in_runtime_export_observation_observation(self, outputs):
        return ()

    def for_participates_in_runtime_export_observation_post_init(self, spec) -> None:
        raise TypeError(f'RuntimeExportExpectation.output_specs must contain pipeline-declared exports; {spec.name!r} is terminal persistence.')

    def for_participates_in_runtime_export_observation_reused_observation(self, outputs):
        return ()


class StreamingOnlyMaterializationSpec(MaterializationSpec):
    """Prepare viewer outputs without declaring persistent or external exports."""

    def participates_in_runtime_export_observation(self) -> bool:
        return False

    def participates_in_persistent_materialization(self) -> bool:
        return False

    def _from_table_contents(self, config: AnalysisConsolidationConfig, plan, contents: Iterable[tuple[Path, str]], materialization, owner, RuntimeAnalysisSummaryDestination, runtime_analysis_table_output):
        return None

    def for_participates_in_runtime_export_observation_from_output_specs(self, spec):
        return ()

    def for_participates_in_runtime_export_observation_observation(self, outputs):
        return ()

    def for_participates_in_runtime_export_observation_post_init(self, spec) -> None:
        raise TypeError(f'RuntimeExportExpectation.output_specs must contain pipeline-declared exports; {spec.name!r} is terminal persistence.')

    def for_participates_in_runtime_export_observation_reused_observation(self, outputs):
        return ()

    def for_participates_in_persistent_materialization_backend_kwargs(self, persistent_backend_kwargs):
        return {}

    def for_participates_in_persistent_materialization_materialize_outputs(self, persistent_backend_kwargs):
        return ()

    def for_participates_in_persistent_materialization_reused_observation(self, owner, outputs, backend, RuntimeArtifactAddress, RuntimeArtifactLocation):
        return {}
