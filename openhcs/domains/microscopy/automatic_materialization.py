"""What OpenHCS materializes automatically for each of its artifact types.

The generic planner (:mod:`openhcs.core.pipeline.artifact_planning`) asks the most
derived strategy registered for an output's artifact type. OpenHCS images become
TIFF files, object labels become ImageJ ROI archives plus label images, and
measurement tables become CSV files. Registered from ``openhcs/__init__.py``.
"""
from __future__ import annotations

from openhcs.core.artifacts.kinds import (
    ImageArtifactType,
    MeasurementsArtifactType,
    ObjectLabelsArtifactType,
)
from openhcs.core.materialization.options import (
    CsvOptions,
    ImageFileOptions,
    NameByArtifactName,
)
from openhcs.core.materialization.persistence import TerminalMaterializationSpec
from arraypipe.artifacts.payloads import ArtifactMaterializationPayload
from openhcs.core.pipeline.artifact_planning import AutomaticArtifactOutputMaterializationStrategy
from openhcs.domains.microscopy.roi.options import ROIOptions


class AutomaticImageArtifactOutputMaterializationStrategy(
    AutomaticArtifactOutputMaterializationStrategy,
):
    """Materialize unconsumed image-family outputs as TIFF files."""

    artifact_type = ImageArtifactType

    def materialization(self) -> ArtifactMaterializationPayload:
        return TerminalMaterializationSpec(ImageFileOptions(filename_suffix=".tif"))


class AutomaticObjectLabelsArtifactOutputMaterializationStrategy(
    AutomaticArtifactOutputMaterializationStrategy,
):
    """Retain and stream object labels through their canonical representations."""

    artifact_type = ObjectLabelsArtifactType

    def materialization(self) -> ArtifactMaterializationPayload:
        return TerminalMaterializationSpec(
            ROIOptions(
                min_area=1,
                filename_identity=NameByArtifactName,
            ),
            ImageFileOptions(
                filename_suffix=".labels.tif",
                filename_identity=NameByArtifactName,
            ),
        )

    def materializes_consumed_outputs(self) -> bool:
        return True


class AutomaticMeasurementsArtifactOutputMaterializationStrategy(
    AutomaticArtifactOutputMaterializationStrategy,
):
    """Retain terminal measurement tables as artifact-named CSV files."""

    artifact_type = MeasurementsArtifactType

    def materialization(self) -> ArtifactMaterializationPayload:
        return TerminalMaterializationSpec(
            CsvOptions(
                filename_identity=NameByArtifactName,
            )
        )
