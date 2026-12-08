from __future__ import annotations

import logging
from typing import Callable

import numpy as np
from scipy import ndimage
from skimage.feature import blob_dog, blob_doh, blob_log, peak_local_max
from skimage.filters import threshold_li, threshold_otsu
from skimage.measure import label, regionprops, regionprops_table
from skimage.morphology import remove_small_objects
from skimage.segmentation import clear_border, watershed

from openhcs.processing.backends.analysis.cell_counting_common import (
    AreaFilter,
    AreaFilterRequest,
    CellCountResult,
    CpuCellDetectionParams,
    DetectionMethod,
    WatershedThresholdBackend,
    WatershedThresholdMethodStrategy,
    detect_cells_single_method,
    detection_method_catalog,
)

logger = logging.getLogger(__name__)


_LABEL_CENTROID_AREA_MEAN_INTENSITY_ROSTER: tuple[str, ...] = ('label', 'centroid', 'area', 'mean_intensity')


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

    # Extract positions, areas, and intensities
    positions = []
    areas = []
    intensities = []
    confidences = []

    for blob in blobs:
        y, x, sigma = blob
        positions.append((float(x), float(y)))

        # Estimate area from sigma (blob radius ≈ sigma * sqrt(2))
        radius = sigma * np.sqrt(2)
        area = np.pi * radius**2
        areas.append(float(area))

        # Sample intensity at blob center
        intensity = float(image[int(y), int(x)])
        intensities.append(intensity)

        # Use sigma as confidence measure (larger blobs = higher confidence)
        confidence = float(sigma / params.max_sigma)
        confidences.append(confidence)

    # Filter by area constraints
    filtered_data = (
        AreaFilter()
        .apply(
            AreaFilterRequest.from_measurements(
                positions,
                areas,
                intensities,
                confidences,
                min_area=params.min_cell_area,
                max_area=params.max_cell_area,
            )
        )
        .as_measurement_args()
    )

    return CellCountResult.from_measurements(
        slice_idx, DetectionMethod.BLOB_LOG.value, *filtered_data, params.as_mapping()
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

    # Process similar to blob_log
    positions = []
    areas = []
    intensities = []
    confidences = []

    for blob in blobs:
        y, x, sigma = blob
        positions.append((float(x), float(y)))

        radius = sigma * np.sqrt(2)
        area = np.pi * radius**2
        areas.append(float(area))

        intensity = float(image[int(y), int(x)])
        intensities.append(intensity)

        confidence = float(sigma / params.max_sigma)
        confidences.append(confidence)

    filtered_data = (
        AreaFilter()
        .apply(
            AreaFilterRequest.from_measurements(
                positions,
                areas,
                intensities,
                confidences,
                min_area=params.min_cell_area,
                max_area=params.max_cell_area,
            )
        )
        .as_measurement_args()
    )

    return CellCountResult.from_measurements(
        slice_idx, DetectionMethod.BLOB_DOG.value, *filtered_data, params.as_mapping()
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

    # Process similar to other blob methods
    positions = []
    areas = []
    intensities = []
    confidences = []

    for blob in blobs:
        y, x, sigma = blob
        positions.append((float(x), float(y)))

        radius = sigma * np.sqrt(2)
        area = np.pi * radius**2
        areas.append(float(area))

        intensity = float(image[int(y), int(x)])
        intensities.append(intensity)

        confidence = float(sigma / params.max_sigma)
        confidences.append(confidence)

    filtered_data = (
        AreaFilter()
        .apply(
            AreaFilterRequest.from_measurements(
                positions,
                areas,
                intensities,
                confidences,
                min_area=params.min_cell_area,
                max_area=params.max_cell_area,
            )
        )
        .as_measurement_args()
    )

    return CellCountResult.from_measurements(
        slice_idx, DetectionMethod.BLOB_DOH.value, *filtered_data, params.as_mapping()
    )


def _detect_cells_watershed(
    image: np.ndarray, slice_idx: int, params: CpuCellDetectionParams
) -> CellCountResult:
    """Detect cells using shape-aware watershed segmentation.

    Only applies watershed splitting to round objects (low eccentricity).
    Elongated objects (high eccentricity) are kept as single cells.
    """
    threshold_val = WatershedThresholdMethodStrategy.for_method_value(
        params.watershed_threshold_method,
    ).threshold(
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

    # Extract region properties from combined labels
    # For dense cultures, regionprops is extremely slow because it calculates
    # many properties we don't need. Use regionprops_table for better performance.
    props = regionprops_table(
        combined_labels,
        intensity_image=image,
        properties=_LABEL_CENTROID_AREA_MEAN_INTENSITY_ROSTER,
    )

    positions = []
    areas = []
    intensities = []
    confidences = []
    valid_labels = []

    for i in range(len(props["label"])):
        area = props["area"][i]
        # Filter by area
        if params.min_cell_area <= area <= params.max_cell_area:
            x = float(props["centroid-1"][i])  # centroid-1 is x (column)
            y = float(props["centroid-0"][i])  # centroid-0 is y (row)
            positions.append((x, y))
            areas.append(float(area))
            intensities.append(float(props["mean_intensity"][i]))
            confidence = min(1.0, area / params.max_cell_area)
            confidences.append(confidence)
            valid_labels.append(props["label"][i])

    # Create filtered labeled mask
    filtered_labeled_mask = np.where(
        np.isin(combined_labels, valid_labels), combined_labels, 0
    )

    return CellCountResult.from_measurements(
        slice_idx,
        DetectionMethod.WATERSHED.value,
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

    # Use regionprops_table for better performance with dense cultures
    props = regionprops_table(
        labels,
        intensity_image=image,
        properties=_LABEL_CENTROID_AREA_MEAN_INTENSITY_ROSTER,
    )

    positions = []
    areas = []
    intensities = []
    confidences = []
    valid_labels = []  # Track which labels pass the size filter

    for i in range(len(props["label"])):
        area = props["area"][i]
        # Filter by area
        if params.min_cell_area <= area <= params.max_cell_area:
            x = float(props["centroid-1"][i])  # centroid-1 is x (column)
            y = float(props["centroid-0"][i])  # centroid-0 is y (row)
            positions.append((x, y))
            areas.append(float(area))
            intensities.append(float(props["mean_intensity"][i]))

            # Use intensity as confidence measure
            confidence = float(props["mean_intensity"][i] / image.max())
            confidences.append(confidence)

            # Track this label as valid
            valid_labels.append(props["label"][i])

    # Create filtered labeled mask with only cells that passed size filter
    # Keep the connected component labels instead of converting to binary
    filtered_labeled_mask = np.where(np.isin(labels, valid_labels), labels, 0)

    return CellCountResult.from_measurements(
        slice_idx,
        DetectionMethod.THRESHOLD.value,
        positions,
        areas,
        intensities,
        confidences,
        params.as_mapping(),
        binary_mask=filtered_labeled_mask,  # Labeled mask with only cells that passed all filters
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
