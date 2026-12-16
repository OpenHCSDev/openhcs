from __future__ import annotations

import numpy as np
from skimage.feature import blob_dog, blob_doh, blob_log

from openhcs.processing.backends.analysis.cell_counting_common import (
    CellCountResult,
    CpuCellDetectionParams,
    DetectionMethod,
    finalize_blob_detections,
)


def _detect_cells_blob_log(
    image: np.ndarray, slice_idx: int, params: CpuCellDetectionParams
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
    image: np.ndarray, slice_idx: int, params: CpuCellDetectionParams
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
    image: np.ndarray, slice_idx: int, params: CpuCellDetectionParams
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
