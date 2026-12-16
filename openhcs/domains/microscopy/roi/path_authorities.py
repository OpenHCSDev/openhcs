from __future__ import annotations

from dataclasses import dataclass

from arraypipe.materialization.backend_saver import PathHelper
from arraypipe.materialization.materialization_path_authorities import PrimaryPathAuthority
from arraypipe.materialization.options import FileOutputOptions
from arraypipe.materialization.outputs import Output
from arraypipe.payload.runtime_image_values import ImagePayloadMetadata

from openhcs.domains.microscopy.roi.options import ROIOptions

ROI_ARCHIVE_SUFFIX = ".roi.zip"




def roi_candidate_paths(options: FileOutputOptions, base_path: str) -> tuple[str, ...]:
    """Candidate paths emitted by ROI materialization."""
    if not isinstance(options, ROIOptions):
        raise TypeError(
            "roi_candidate_paths requires ROIOptions, "
            f"got {options.__class__.__name__}."
        )
    paths = PathHelper(base_path, options)
    return (
        paths.primary_output_path(),
        paths.related_output_path(options.summary_suffix),
    )


def roi_primary_path(outs: list[Output]) -> str:
    """Resolve the user-visible primary path for ROI materialization outputs."""
    for out in outs:
        if out.path.endswith(ROI_ARCHIVE_SUFFIX):
            return out.path
    return PrimaryPathAuthority.first_output_path(outs)


@dataclass(frozen=True)
class ROIMaterializationPathContext:
    """Path-selection facts derived from the projected ROI plane set."""

    source_stems: tuple[str, ...]
    metadata_items: tuple[ImagePayloadMetadata, ...]

    @property
    def reference_source_stem(self) -> str:
        return self.source_stems[0]

    @property
    def reference_metadata(self) -> ImagePayloadMetadata:
        return self.metadata_items[0]
