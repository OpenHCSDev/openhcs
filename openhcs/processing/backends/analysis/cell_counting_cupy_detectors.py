"""Single-channel CuPy/CuCIM cell-detection methods."""

from typing import Any, Callable, Dict

from skimage.segmentation import watershed as skimage_watershed

from openhcs.constants.constants import MemoryType
from openhcs.processing.backends.analysis.cell_counting_common import (
    CellCountResult,
    CellDetectionParams,
    DetectionMethod,
    WatershedThresholdBackend,
    WatershedThresholdMethodStrategy,
    detect_cells_single_method,
    detection_method_catalog,
)
from openhcs.processing.backends.analysis.cell_counting_cupy_blobs import (
    _detect_cells_blob_dog,
    _detect_cells_blob_doh,
    _detect_cells_blob_log,
)
from arraypipe.util.import_utils import optional_import_placeholder

cp = optional_import_placeholder("cupy")


# Optional imports using established pattern
cupyx_scipy = optional_import_placeholder("cupyx.scipy")


cucim_feature = optional_import_placeholder("cucim.skimage.feature")


cucim_filters = optional_import_placeholder("cucim.skimage.filters")


cucim_segmentation = optional_import_placeholder("cucim.skimage.segmentation")


cucim_morphology = optional_import_placeholder("cucim.skimage.morphology")


cucim_measure = optional_import_placeholder("cucim.skimage.measure")


ndimage = cupyx_scipy.ndimage


peak_local_max = cucim_feature.peak_local_max


threshold_otsu = cucim_filters.threshold_otsu


threshold_li = cucim_filters.threshold_li


clear_border = cucim_segmentation.clear_border


remove_small_objects = cucim_morphology.remove_small_objects


label = cucim_measure.label


regionprops = cucim_measure.regionprops


WATERSHED_THRESHOLD_BACKEND = WatershedThresholdBackend(
    otsu=threshold_otsu,
    li=threshold_li,
)


def _watershed_with_cpu_partition(image, markers, *, mask):
    """Run watershed through the CPU fallback and restore the CuPy device."""


    device = MemoryType.CUPY.library.device_of(image)
    labels = skimage_watershed(
        MemoryType.CUPY.library.to_numpy(image),
        MemoryType.CUPY.library.to_numpy(markers),
        mask=MemoryType.CUPY.library.to_numpy(mask),
    )
    return MemoryType.CUPY.library.from_numpy(labels, device)


def _detect_cells_single_method(
    image: cp.ndarray, slice_idx: int, method: DetectionMethod, params: CellDetectionParams
) -> CellCountResult:
    return detect_cells_single_method(
        image, slice_idx, method, params, methods=DETECTION_METHODS,
    )


def _detect_cells_watershed(
    image: cp.ndarray, slice_idx: int, params: CellDetectionParams
) -> CellCountResult:
    """Detect cells using watershed segmentation."""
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

    # Find local maxima as seeds
    distance = ndimage.distance_transform_edt(binary)
    local_maxima = peak_local_max(
        distance,
        min_distance=params.watershed_min_distance,
        footprint=cp.ones(
            (params.watershed_footprint_size, params.watershed_footprint_size)
        ),
    )

    # Convert coordinates to binary mask
    local_maxima_mask = cp.zeros_like(distance, dtype=bool)
    if len(local_maxima) > 0:
        local_maxima_mask[local_maxima[:, 0], local_maxima[:, 1]] = True

    # Create markers for watershed
    # Convert boolean mask to integer labels for connected components
    markers = label(local_maxima_mask.astype(cp.uint8))

    # Apply watershed
    labels = _watershed_with_cpu_partition(-distance, markers, mask=binary)

    # Extract region properties
    regions = regionprops(labels, intensity_image=image)

    positions = []
    areas = []
    intensities = []
    confidences = []
    valid_labels = []  # Track which labels pass the size filter

    for region in regions:
        # Filter by area
        if params.min_cell_area <= region.area <= params.max_cell_area:
            # Centroid (note: regionprops returns (row, col) = (y, x))
            y, x = region.centroid
            positions.append((float(x), float(y)))

            areas.append(float(region.area))
            intensities.append(float(region.mean_intensity))

            # Use area as confidence measure (normalized)
            confidence = min(1.0, region.area / params.max_cell_area)
            confidences.append(confidence)

            # Track this label as valid
            valid_labels.append(region.label)

    # Create filtered binary mask with only cells that passed size filter
    filtered_binary_mask = cp.isin(labels, cp.array(valid_labels))

    return CellCountResult.from_measurements(
        slice_idx,
        DetectionMethod.WATERSHED.value,
        positions,
        areas,
        intensities,
        confidences,
        params.as_mapping(),
        binary_mask=filtered_binary_mask,  # Only cells that passed all filters
    )


def _detect_cells_threshold(
    image: cp.ndarray, slice_idx: int, params: CellDetectionParams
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
    regions = regionprops(labels, intensity_image=image)

    positions = []
    areas = []
    intensities = []
    confidences = []
    valid_labels = []  # Track which labels pass the size filter

    for region in regions:
        # Filter by area
        if params.min_cell_area <= region.area <= params.max_cell_area:
            y, x = region.centroid
            positions.append((float(x), float(y)))

            areas.append(float(region.area))
            intensities.append(float(region.mean_intensity))

            # Use intensity as confidence measure
            confidence = float(region.mean_intensity / image.max())
            confidences.append(confidence)

            # Track this label as valid
            valid_labels.append(region.label)

    # Create filtered binary mask with only cells that passed size filter
    filtered_binary_mask = cp.isin(labels, cp.array(valid_labels))

    return CellCountResult.from_measurements(
        slice_idx,
        DetectionMethod.THRESHOLD.value,
        positions,
        areas,
        intensities,
        confidences,
        params.as_mapping(),
        binary_mask=filtered_binary_mask,  # Only cells that passed all filters
    )


DetectionMethodHandler = Callable[
    [cp.ndarray, int, Dict[str, Any]],
    CellCountResult,
]


DETECTION_METHODS: dict[DetectionMethod, DetectionMethodHandler] = detection_method_catalog(
    blob_log=_detect_cells_blob_log,
    blob_dog=_detect_cells_blob_dog,
    blob_doh=_detect_cells_blob_doh,
    watershed=_detect_cells_watershed,
    threshold=_detect_cells_threshold,
)
