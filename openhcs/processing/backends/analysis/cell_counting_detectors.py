from __future__ import annotations

import logging
from typing import Callable

import numpy as np
from scipy import ndimage
from skimage.feature import peak_local_max
from skimage.filters import threshold_li, threshold_otsu
from skimage.measure import label, regionprops, regionprops_table
from skimage.morphology import remove_small_objects
from skimage.segmentation import clear_border, watershed

from skimage.feature import blob_dog, blob_doh, blob_log
from openhcs.processing.backends.analysis.cell_counting_common import (
    CellCountResult,
    CpuCellDetectionParams,
    DetectionMethod,
    finalize_blob_detections,
)
from openhcs.processing.backends.analysis.cell_counting_common import (
    ThresholdMethod,
    WatershedThresholdBackend,
    build_region_detections,
    detect_cells_single_method,
    detection_method_catalog,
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


logger = logging.getLogger(__name__)


_LABEL_CENTROID_AREA_MEAN_INTENSITY_ROSTER: tuple[str, ...] = ('label', 'centroid', 'area', 'mean_intensity')
_REGIONPROPS_TABLE_COLUMNS: tuple[str, ...] = ('label', 'centroid-0', 'centroid-1', 'area', 'mean_intensity')


WATERSHED_THRESHOLD_BACKEND = WatershedThresholdBackend(
    otsu=threshold_otsu,
    li=threshold_li,
)


def _detect_cells_single_method(
    image: np.ndarray,
    slice_idx: int,
    method: DetectionMethod,
    params: CpuCellDetectionParams,
) -> CellCountResult:
    return detect_cells_single_method(
        image, slice_idx, method, params, methods=DETECTION_METHODS,
    )


def _detect_cells_watershed(
    image: np.ndarray, slice_idx: int, params: CpuCellDetectionParams
) -> CellCountResult:
    """Detect cells using shape-aware watershed segmentation.

    Only applies watershed splitting to round objects (low eccentricity).
    Elongated objects (high eccentricity) are kept as single cells.
    """
    threshold_val = ThresholdMethod.resolve_threshold(
        WATERSHED_THRESHOLD_BACKEND,
        image,
        params.watershed_threshold_method,
    )

    # Create binary mask
    binary = image > threshold_val

    # Remove small objects and border objects
    binary = remove_small_objects(binary, min_size=params.min_cell_area)
    if params.remove_border_cells:
        binary = clear_border(binary)

    # First pass: get connected components to check eccentricity
    initial_labels = label(binary)
    num_objects = initial_labels.max()

    # Fast path for dense cultures: skip eccentricity check if >500 objects
    # For dense cultures, shape-aware processing is too slow and most cells are round anyway
    if num_objects > 500:
        logger.info(
            f"Dense culture detected ({num_objects} objects), using fast watershed without shape analysis"
        )
        round_mask = binary
        elongated_labels = np.zeros_like(initial_labels)
        next_elongated_label = 1
    else:
        # Sparse culture: use shape-aware watershed
        initial_regions = regionprops(initial_labels)
        max_eccentricity = params.watershed_max_eccentricity

        # Separate round objects (need watershed) from elongated objects (keep as-is)
        round_mask = np.zeros_like(binary, dtype=bool)
        elongated_labels = np.zeros_like(initial_labels)
        next_elongated_label = 1

        for region in initial_regions:
            # Eccentricity: 0 = perfect circle, 1 = line segment
            # Only apply watershed to round objects
            if region.eccentricity < max_eccentricity:
                # Round object - add to mask for watershed processing
                round_mask[initial_labels == region.label] = True
            else:
                # Elongated object - keep as single cell
                elongated_labels[initial_labels == region.label] = next_elongated_label
                next_elongated_label += 1

    # Apply watershed only to round objects
    if np.any(round_mask):
        # Auto-calculate min_distance if None
        min_distance = params.watershed_min_distance
        if min_distance is None:
            # For dense cultures, we don't have initial_regions, so calculate from binary mask
            if num_objects > 500:
                # Fast estimation: use binary mask area
                total_area = np.sum(round_mask)
                avg_area = total_area / num_objects if num_objects > 0 else 100
                min_distance = int(np.sqrt(avg_area / np.pi) * 1.5)
                min_distance = max(min_distance, 5)
            else:
                # Use round objects only for distance calculation
                round_regions = [
                    r for r in initial_regions if r.eccentricity < max_eccentricity
                ]
                if len(round_regions) > 0:
                    areas = [r.area for r in round_regions]
                    median_area = np.median(areas)
                    min_distance = int(np.sqrt(median_area / np.pi) * 1.5)
                    min_distance = max(min_distance, 5)
                else:
                    min_distance = 10

        # Find local maxima as seeds (only in round objects)
        distance = ndimage.distance_transform_edt(round_mask)
        local_maxima = peak_local_max(
            distance,
            min_distance=min_distance,
            footprint=np.ones(
                (params.watershed_footprint_size, params.watershed_footprint_size)
            ),
        )

        # Create markers for watershed
        local_maxima_mask = np.zeros_like(distance, dtype=bool)
        if len(local_maxima) > 0:
            local_maxima_mask[local_maxima[:, 0], local_maxima[:, 1]] = True

        markers = label(local_maxima_mask.astype(np.uint8))

        # Apply watershed to round objects only
        watershed_labels = watershed(-distance, markers, mask=round_mask)

        # Offset watershed labels to not conflict with elongated labels
        if next_elongated_label > 1:
            watershed_labels = np.where(
                watershed_labels > 0, watershed_labels + next_elongated_label - 1, 0
            )

        # Combine watershed results with elongated objects
        combined_labels = np.where(
            elongated_labels > 0, elongated_labels, watershed_labels
        )
    else:
        # No round objects, just use elongated labels
        combined_labels = elongated_labels

    return _finalize_region_table_detections(
        combined_labels,
        image,
        slice_idx,
        DetectionMethod.WATERSHED,
        params,
        use_intensity_confidence=False,
    )


def _finalize_region_table_detections(
    labels: np.ndarray,
    image: np.ndarray,
    slice_idx: int,
    method: DetectionMethod,
    params: CpuCellDetectionParams,
    *,
    use_intensity_confidence: bool,
) -> CellCountResult:
    props = regionprops_table(
        labels,
        intensity_image=image,
        properties=_LABEL_CENTROID_AREA_MEAN_INTENSITY_ROSTER,
    )
    label_col, y_col, x_col, area_col, intensity_col = (
        props[key] for key in _REGIONPROPS_TABLE_COLUMNS
    )
    positions, areas, intensities, confidences, valid_labels = build_region_detections(
        zip(label_col, y_col, x_col, area_col, intensity_col, strict=True),
        image_max=float(image.max()) if use_intensity_confidence else 1.0,
        params=params,
        use_intensity_confidence=use_intensity_confidence,
    )
    filtered_labeled_mask = np.where(np.isin(labels, valid_labels), labels, 0)
    return CellCountResult.from_measurements(
        slice_idx,
        method.value,
        positions,
        areas,
        intensities,
        confidences,
        params.as_mapping(),
        binary_mask=filtered_labeled_mask,
    )


def _detect_cells_threshold(
    image: np.ndarray, slice_idx: int, params: CpuCellDetectionParams
) -> CellCountResult:
    """Detect cells using simple thresholding and connected components."""
    # Apply threshold
    binary = image > params.threshold * image.max()

    # Remove small objects and border objects
    binary = remove_small_objects(binary, min_size=params.min_cell_area)
    if params.remove_border_cells:
        binary = clear_border(binary)

    # Label connected components
    labels = label(binary)
    return _finalize_region_table_detections(
        labels,
        image,
        slice_idx,
        DetectionMethod.THRESHOLD,
        params,
        use_intensity_confidence=True,
    )


DetectionMethodHandler = Callable[
    [np.ndarray, int, CpuCellDetectionParams],
    CellCountResult,
]


DETECTION_METHODS: dict[DetectionMethod, DetectionMethodHandler] = detection_method_catalog(
    blob_log=_detect_cells_blob_log,
    blob_dog=_detect_cells_blob_dog,
    blob_doh=_detect_cells_blob_doh,
    watershed=_detect_cells_watershed,
    threshold=_detect_cells_threshold,
)
