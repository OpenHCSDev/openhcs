from __future__ import annotations


from arraypipe.materialization.backend_saver import PathHelper
from arraypipe.materialization.materialization_path_authorities import PrimaryPathAuthority
from arraypipe.materialization.options import FileOutputOptions
from arraypipe.materialization.outputs import Output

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
