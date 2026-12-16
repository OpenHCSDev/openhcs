from openhcs.processing.backends.analysis.cell_counting_common import (
    CellCountResult,
    CellDetectionParams,
    DetectionMethod,
    finalize_blob_detections,
)
from arraypipe.util.import_utils import optional_import_placeholder

cp = optional_import_placeholder('cupy')
cucim_feature = optional_import_placeholder('cucim.skimage.feature')


blob_log = cucim_feature.blob_log


blob_dog = cucim_feature.blob_dog


blob_doh = cucim_feature.blob_doh


def _detect_cells_blob_log(
    image: cp.ndarray, slice_idx: int, params: CellDetectionParams
) -> CellCountResult:
    """Detect cells using Laplacian of Gaussian blob detection."""
    blobs = blob_log(
        image,
        min_sigma=params.min_sigma,
        max_sigma=params.max_sigma,
        num_sigma=params.num_sigma,
        threshold=params.threshold,
        overlap=params.overlap,
    )
    return finalize_blob_detections(
        image, blobs, slice_idx, DetectionMethod.BLOB_LOG, params
    )


def _detect_cells_blob_dog(
    image: cp.ndarray, slice_idx: int, params: CellDetectionParams
) -> CellCountResult:
    """Detect cells using Difference of Gaussian blob detection."""
    blobs = blob_dog(
        image,
        min_sigma=params.min_sigma,
        max_sigma=params.max_sigma,
        threshold=params.threshold,
        overlap=params.overlap,
    )
    return finalize_blob_detections(
        image, blobs, slice_idx, DetectionMethod.BLOB_DOG, params
    )


def _detect_cells_blob_doh(
    image: cp.ndarray, slice_idx: int, params: CellDetectionParams
) -> CellCountResult:
    """Detect cells using Determinant of Hessian blob detection."""
    blobs = blob_doh(
        image,
        min_sigma=params.min_sigma,
        max_sigma=params.max_sigma,
        num_sigma=params.num_sigma,
        threshold=params.threshold,
        overlap=params.overlap,
    )
    return finalize_blob_detections(
        image, blobs, slice_idx, DetectionMethod.BLOB_DOH, params
    )
