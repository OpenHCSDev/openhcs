"""ImageJ ROI materialization, archive result-file kind, and automatic artifact strategies.

The generic materialization core knows nothing about ROIs; these modules register
their options, outputs, writers, result-file formats, and automatic output strategies
into its families. Imported from ``openhcs/__init__.py``.
"""

from __future__ import annotations

from pathlib import Path

from arraypipe.array_artifacts.payload_kinds import (
    ImageArtifactType,
    MeasurementsArtifactType,
    ObjectLabelsArtifactType,
)
from arraypipe.artifacts.payloads import ArtifactMaterializationPayload
from arraypipe.io.result_file_formats import (
    ResultFileFormat,
    ResultFilePreviewReader,
    RoiStreamOpener,
)
from arraypipe.materialization.options import (
    CsvOptions,
    ImageFileOptions,
    NameByArtifactName,
)
from arraypipe.materialization.persistence import TerminalMaterializationSpec
from arraypipe.array_pipeline.artifact_planning import AutomaticArtifactOutputMaterializationStrategy

from openhcs.domains.microscopy.roi import writers as writers
from openhcs.domains.microscopy.roi.options import ROIOptions


class RoiArchiveResultFile(ResultFileFormat):
    """A ``.roi.zip`` archive of ROIs."""

    name = "ROI"
    suffixes = (".roi.zip",)

    @classmethod
    def viewer_stream_path(cls, full_path: str | None, key: str) -> str | None:
        return full_path or key

    @classmethod
    def names_path(cls, file_path: Path) -> bool:
        return file_path.name.endswith(cls.suffixes)

    @classmethod
    def preview(
        cls, reader: type[ResultFilePreviewReader], record, *, max_lines, max_bytes
    ):
        return reader.roi_preview(
            record, max_examples=max_lines, max_bytes=max_bytes
        )

    @classmethod
    def open_with(cls, opener: RoiStreamOpener, file_path: Path) -> None:
        opener.stream_rois(file_path)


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

    materializes_consumed_outputs = True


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
