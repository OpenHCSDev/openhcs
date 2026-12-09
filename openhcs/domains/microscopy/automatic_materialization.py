"""What OpenHCS materializes automatically for each of its artifact types.

The generic planner (:mod:`arraypipe.pipeline.artifact_planning`) asks the most
derived strategy registered for an output's artifact type. OpenHCS images become
TIFF files, object labels become ImageJ ROI archives plus label images, and
measurement tables become CSV files. Registered from ``openhcs/__init__.py``.
"""
from __future__ import annotations

from arraypipe.artifacts.payload_kinds import (
    ImageArtifactType,
    MeasurementsArtifactType,
    ObjectLabelsArtifactType,
)
from arraypipe.materialization.options import (
    CsvOptions,
    ImageFileOptions,
    NameByArtifactName,
)
from arraypipe.materialization.persistence import TerminalMaterializationSpec
from arraypipe.pipeline.artifact_planning import AutomaticArtifactOutputMaterializationStrategy

from arraypipe.artifacts.payloads import ArtifactMaterializationPayload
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
