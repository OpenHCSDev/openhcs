"""Single-channel CuPy/CuCIM cell-detection methods."""

from typing import Any, Callable, Dict

from skimage.segmentation import watershed as skimage_watershed

from arraybridge.types import MemoryType
from openhcs.processing.backends.analysis.cell_counting_common import (
    CellCountResult,
    CellDetectionParams,
    DetectionMethod,
    ThresholdMethod,
    WatershedThresholdBackend,
    build_region_detections,
    detect_cells_single_method,
    detection_method_catalog,
)
from openhcs.processing.backends.analysis.cell_counting_common import (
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


def _clean_binary_mask(binary: Any, params: CellDetectionParams) -> Any:
    """Remove small and optional border components from a CuPy binary foreground mask."""
    cleaned = remove_small_objects(binary, min_size=params.min_cell_area)
    if params.remove_border_cells:
        cleaned = clear_border(cleaned)
    return cleaned


def _detect_cells_watershed(
    image: cp.ndarray, slice_idx: int, params: CellDetectionParams
) -> CellCountResult:
    """Detect cells using watershed segmentation."""
    threshold_val = ThresholdMethod.resolve_threshold(
        WATERSHED_THRESHOLD_BACKEND,
        image,
        params.watershed_threshold_method,
    )
    binary = _clean_binary_mask(image > threshold_val, params)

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
    return _finalize_cupy_region_detections(
        labels,
        image,
        slice_idx,
        DetectionMethod.WATERSHED,
        params,
        use_intensity_confidence=False,
    )


def _finalize_cupy_region_detections(
    labels: cp.ndarray,
    image: cp.ndarray,
    slice_idx: int,
    method: DetectionMethod,
    params: CellDetectionParams,
    *,
    use_intensity_confidence: bool,
) -> CellCountResult:
    regions = regionprops(labels, intensity_image=image)
    positions, areas, intensities, confidences, valid_labels = build_region_detections(
        (
            (r.label, r.centroid[0], r.centroid[1], r.area, r.mean_intensity)
            for r in regions
        ),
        image_max=float(image.max()) if use_intensity_confidence else 1.0,
        params=params,
        use_intensity_confidence=use_intensity_confidence,
    )
    filtered_binary_mask = cp.isin(labels, cp.array(valid_labels))
    return CellCountResult.from_measurements(
        slice_idx,
        method.value,
        positions,
        areas,
        intensities,
        confidences,
        params.as_mapping(),
        binary_mask=filtered_binary_mask,
    )


def _detect_cells_threshold(
    image: cp.ndarray, slice_idx: int, params: CellDetectionParams
) -> CellCountResult:
    """Detect cells using simple thresholding and connected components."""
    binary = _clean_binary_mask(image > params.threshold * image.max(), params)
    labels = label(binary)
    return _finalize_cupy_region_detections(
        labels,
        image,
        slice_idx,
        DetectionMethod.THRESHOLD,
        params,
        use_intensity_confidence=True,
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
