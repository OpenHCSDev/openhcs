"""
CuPy-based cell counting and multi-channel colocalization analysis for OpenHCS.

This module provides comprehensive cell counting capabilities using CuPy and CuCIM,
supporting both single-channel and multi-channel analysis with various detection
methods and colocalization metrics.
"""

import logging
from typing import List, Tuple

from arraypipe.memory import cupy as cupy_func
from arraypipe.pipeline.function_contracts import artifact_outputs


from openhcs.processing.backends.analysis.cell_counting_common import (
    MULTI_CHANNEL_ARTIFACT_OUTPUT,
    CellCountResult,
    CellDetectionParams,
    ColocalizationMethod,
    DetectionMethod,
    MultiChannelResult,
    ThresholdMethod,
    draw_circular_cell_markers,
    run_multi_channel_colocalization,
    run_single_channel_slices,
)
from typing import Any, Callable, Dict
from skimage.segmentation import watershed as skimage_watershed
from arraybridge.types import MemoryType
from openhcs.processing.backends.analysis.cell_counting_common import (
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


logger = logging.getLogger(__name__)
gaussian = cucim_filters.gaussian
median = cucim_filters.median
disk = cucim_morphology.disk


def count_cells_single_channel(
    image_stack: cp.ndarray,
    # Detection method and parameters
    detection_method: DetectionMethod = DetectionMethod.BLOB_LOG,  # UI will show radio buttons
    # Blob detection parameters
    min_sigma: float = 1.0,  # Minimum blob size (pixels)
    max_sigma: float = 10.0,  # Maximum blob size (pixels)
    num_sigma: int = 10,  # Number of sigma values to test
    threshold: float = 0.1,  # Detection threshold (0.0-1.0)
    overlap: float = 0.5,  # Maximum overlap between blobs (0.0-1.0)
    # Watershed parameters
    watershed_footprint_size: int = 3,  # Local maxima footprint size
    watershed_min_distance: int = 5,  # Minimum distance between peaks
    watershed_threshold_method: ThresholdMethod = ThresholdMethod.OTSU,  # UI will show threshold methods
    # Preprocessing parameters
    enable_preprocessing: bool = True,
    gaussian_sigma: float = 1.0,  # Gaussian blur sigma
    median_disk_size: int = 1,  # Median filter disk size
    # Filtering parameters
    min_cell_area: int = 10,  # Minimum cell area (pixels)
    max_cell_area: int = 1000,  # Maximum cell area (pixels)
    remove_border_cells: bool = True,  # Remove cells touching image border
    # Output parameters
    return_segmentation_mask: bool = False,
) -> Tuple[cp.ndarray, List[CellCountResult]]:
    """
    Count cells in single-channel image stack using various detection methods.

    Args:
        image_stack: 3D CuPy array (Z, Y, X) where each Z slice is processed independently
        detection_method: Method for cell detection (see DetectionMethod enum)
        min_sigma: Minimum blob size for blob detection methods
        max_sigma: Maximum blob size for blob detection methods
        num_sigma: Number of sigma values to test for blob detection
        threshold: Detection threshold (method-dependent)
        overlap: Maximum overlap between detected blobs
        watershed_footprint_size: Footprint size for local maxima detection
        watershed_min_distance: Minimum distance between watershed peaks
        watershed_threshold_method: Thresholding method for watershed
        enable_preprocessing: Apply Gaussian and median filtering
        gaussian_sigma: Standard deviation for Gaussian blur
        median_disk_size: Disk size for median filtering
        min_cell_area: Minimum area for valid cells
        max_cell_area: Maximum area for valid cells
        remove_border_cells: Remove cells touching image borders
        return_segmentation_mask: Return segmentation masks in output

    Returns:
        output_stack: Original image stack unchanged (Z, Y, X)
        cell_count_results: List of CellCountResult objects for each slice
        segmentation_masks: (Special output) List of segmentation mask arrays if return_segmentation_mask=True
    """
    parameters = CellDetectionParams.from_options(
        detection_method=detection_method,
        min_sigma=min_sigma,
        max_sigma=max_sigma,
        num_sigma=num_sigma,
        threshold=threshold,
        overlap=overlap,
        watershed_footprint_size=watershed_footprint_size,
        watershed_min_distance=watershed_min_distance,
        watershed_threshold_method=watershed_threshold_method,
        gaussian_sigma=gaussian_sigma,
        median_disk_size=median_disk_size,
        min_cell_area=min_cell_area,
        max_cell_area=max_cell_area,
        remove_border_cells=remove_border_cells,
    )
    prepare = (
        (lambda s: _preprocess_image(s.astype(cp.float64), gaussian_sigma, median_disk_size))
        if enable_preprocessing
        else (lambda s: s.astype(cp.float64))
    )
    _, results, segmentation_masks = run_single_channel_slices(
        image_stack,
        detection_method=detection_method,
        parameters=parameters,
        prepare_slice=prepare,
        detect_slice=_detect_cells_single_method,
        build_mask=(
            (
                lambda slice_img, result: _create_segmentation_visualization(
                    slice_img,
                    result.cell_positions,
                    max_sigma,
                    result.cell_areas,
                    result.binary_mask,
                )
            )
            if return_segmentation_mask
            else None
        ),
    )
    return image_stack, results, segmentation_masks


@cupy_func
@artifact_outputs(MULTI_CHANNEL_ARTIFACT_OUTPUT)
def count_cells_multi_channel(
    image_stack: cp.ndarray,
    chan_1: int,  # Index of first channel (positional arg)
    chan_2: int,  # Index of second channel (positional arg)
    # Detection parameters for channel 1 (all single-channel params available)
    chan_1_method: DetectionMethod = DetectionMethod.BLOB_LOG,  # UI will show radio buttons
    chan_1_min_sigma: float = 1.0,  # Minimum blob size (pixels)
    chan_1_max_sigma: float = 10.0,  # Maximum blob size (pixels)
    chan_1_num_sigma: int = 10,  # Number of sigma values to test
    chan_1_threshold: float = 0.1,  # Detection threshold (0.0-1.0)
    chan_1_overlap: float = 0.5,  # Maximum overlap between blobs (0.0-1.0)
    chan_1_watershed_footprint_size: int = 3,  # Local maxima footprint size
    chan_1_watershed_min_distance: int = 5,  # Minimum distance between peaks
    chan_1_watershed_threshold_method: ThresholdMethod = ThresholdMethod.OTSU,  # Thresholding method
    chan_1_enable_preprocessing: bool = True,  # Apply preprocessing
    chan_1_gaussian_sigma: float = 1.0,  # Gaussian blur sigma
    chan_1_median_disk_size: int = 1,  # Median filter disk size
    chan_1_min_area: int = 10,  # Minimum cell area (pixels)
    chan_1_max_area: int = 1000,  # Maximum cell area (pixels)
    chan_1_remove_border_cells: bool = True,  # Remove cells touching border
    # Detection parameters for channel 2 (all single-channel params available)
    chan_2_method: DetectionMethod = DetectionMethod.BLOB_LOG,  # UI will show radio buttons
    chan_2_min_sigma: float = 1.0,  # Minimum blob size (pixels)
    chan_2_max_sigma: float = 10.0,  # Maximum blob size (pixels)
    chan_2_num_sigma: int = 10,  # Number of sigma values to test
    chan_2_threshold: float = 0.1,  # Detection threshold (0.0-1.0)
    chan_2_overlap: float = 0.5,  # Maximum overlap between blobs (0.0-1.0)
    chan_2_watershed_footprint_size: int = 3,  # Local maxima footprint size
    chan_2_watershed_min_distance: int = 5,  # Minimum distance between peaks
    chan_2_watershed_threshold_method: ThresholdMethod = ThresholdMethod.OTSU,  # Thresholding method
    chan_2_enable_preprocessing: bool = True,  # Apply preprocessing
    chan_2_gaussian_sigma: float = 1.0,  # Gaussian blur sigma
    chan_2_median_disk_size: int = 1,  # Median filter disk size
    chan_2_min_area: int = 10,  # Minimum cell area (pixels)
    chan_2_max_area: int = 1000,  # Maximum cell area (pixels)
    chan_2_remove_border_cells: bool = True,  # Remove cells touching border
    # Colocalization parameters
    colocalization_method: ColocalizationMethod = ColocalizationMethod.DISTANCE_BASED,  # UI will show coloc methods
    max_distance: float = 5.0,  # Maximum distance for colocalization (pixels)
    min_overlap_area: float = 0.3,  # Minimum overlap fraction for area-based method
    intensity_threshold: float = 0.5,  # Threshold for intensity-based methods
    # Output parameters
    return_colocalization_map: bool = False,
) -> Tuple[cp.ndarray, List[MultiChannelResult]]:
    """
    Count cells in multi-channel image stack with colocalization analysis.

    Each channel can be processed with independent parameters, providing the same
    flexibility as the single-channel function for each channel separately.

    Args:
        image_stack: 3D CuPy array (Z, Y, X) where Z represents different channels
        chan_1: Index of first channel in the stack (positional)
        chan_2: Index of second channel in the stack (positional)

        # Channel 1 detection parameters (same as single-channel function)
        chan_1_method: Detection method for channel 1 (DetectionMethod enum)
        chan_1_min_sigma: Minimum blob size for channel 1
        chan_1_max_sigma: Maximum blob size for channel 1
        chan_1_num_sigma: Number of sigma values to test for channel 1
        chan_1_threshold: Detection threshold for channel 1 (0.0-1.0)
        chan_1_overlap: Maximum overlap between blobs for channel 1
        chan_1_watershed_footprint_size: Local maxima footprint size for channel 1
        chan_1_watershed_min_distance: Minimum distance between peaks for channel 1
        chan_1_watershed_threshold_method: Thresholding method for channel 1
        chan_1_enable_preprocessing: Apply preprocessing to channel 1
        chan_1_gaussian_sigma: Gaussian blur sigma for channel 1
        chan_1_median_disk_size: Median filter size for channel 1
        chan_1_min_area: Minimum cell area for channel 1
        chan_1_max_area: Maximum cell area for channel 1
        chan_1_remove_border_cells: Remove border cells for channel 1

        # Channel 2 detection parameters (same as single-channel function)
        chan_2_method: Detection method for channel 2 (DetectionMethod enum)
        chan_2_min_sigma: Minimum blob size for channel 2
        chan_2_max_sigma: Maximum blob size for channel 2
        chan_2_num_sigma: Number of sigma values to test for channel 2
        chan_2_threshold: Detection threshold for channel 2 (0.0-1.0)
        chan_2_overlap: Maximum overlap between blobs for channel 2
        chan_2_watershed_footprint_size: Local maxima footprint size for channel 2
        chan_2_watershed_min_distance: Minimum distance between peaks for channel 2
        chan_2_watershed_threshold_method: Thresholding method for channel 2
        chan_2_enable_preprocessing: Apply preprocessing to channel 2
        chan_2_gaussian_sigma: Gaussian blur sigma for channel 2
        chan_2_median_disk_size: Median filter size for channel 2
        chan_2_min_area: Minimum cell area for channel 2
        chan_2_max_area: Maximum cell area for channel 2
        chan_2_remove_border_cells: Remove border cells for channel 2

        # Colocalization parameters
        colocalization_method: Method for determining colocalization (ColocalizationMethod enum)
        max_distance: Maximum distance for distance-based colocalization (pixels)
        min_overlap_area: Minimum overlap fraction for area-based colocalization
        intensity_threshold: Threshold for intensity-based colocalization (0.0-1.0)
        return_colocalization_map: Return colocalization visualization

    Returns:
        output_stack: Original images or colocalization maps
        multi_channel_results: List of MultiChannelResult objects
    """
    chan_1_params = CellDetectionParams.from_options(
        detection_method=chan_1_method,
        min_sigma=chan_1_min_sigma,
        max_sigma=chan_1_max_sigma,
        num_sigma=chan_1_num_sigma,
        threshold=chan_1_threshold,
        overlap=chan_1_overlap,
        watershed_footprint_size=chan_1_watershed_footprint_size,
        watershed_min_distance=chan_1_watershed_min_distance,
        watershed_threshold_method=chan_1_watershed_threshold_method,
        gaussian_sigma=chan_1_gaussian_sigma,
        median_disk_size=chan_1_median_disk_size,
        min_cell_area=chan_1_min_area,
        max_cell_area=chan_1_max_area,
        remove_border_cells=chan_1_remove_border_cells,
    )
    chan_2_params = CellDetectionParams.from_options(
        detection_method=chan_2_method,
        min_sigma=chan_2_min_sigma,
        max_sigma=chan_2_max_sigma,
        num_sigma=chan_2_num_sigma,
        threshold=chan_2_threshold,
        overlap=chan_2_overlap,
        watershed_footprint_size=chan_2_watershed_footprint_size,
        watershed_min_distance=chan_2_watershed_min_distance,
        watershed_threshold_method=chan_2_watershed_threshold_method,
        gaussian_sigma=chan_2_gaussian_sigma,
        median_disk_size=chan_2_median_disk_size,
        min_cell_area=chan_2_min_area,
        max_cell_area=chan_2_max_area,
        remove_border_cells=chan_2_remove_border_cells,
    )
    return run_multi_channel_colocalization(
        image_stack,
        chan_1,
        chan_2,
        chan_1_method=chan_1_method,
        chan_1_params=chan_1_params,
        chan_1_prepare=(
            (lambda s: _preprocess_image(s.astype(cp.float64), chan_1_gaussian_sigma, chan_1_median_disk_size))
            if chan_1_enable_preprocessing
            else (lambda s: s.astype(cp.float64))
        ),
        chan_2_method=chan_2_method,
        chan_2_params=chan_2_params,
        chan_2_prepare=(
            (lambda s: _preprocess_image(s.astype(cp.float64), chan_2_gaussian_sigma, chan_2_median_disk_size))
            if chan_2_enable_preprocessing
            else (lambda s: s.astype(cp.float64))
        ),
        detect_slice=_detect_cells_single_method,
        colocalization_method=colocalization_method,
        max_distance=max_distance,
        min_overlap_area=min_overlap_area,
        intensity_threshold=intensity_threshold,
        return_colocalization_map=return_colocalization_map,
        stack_fn=cp.stack,
        xp=cp,
    )


def _preprocess_image(
    image: cp.ndarray, gaussian_sigma: float, median_disk_size: int
) -> cp.ndarray:
    """Apply preprocessing to enhance cell detection."""
    # Gaussian blur to reduce noise
    if gaussian_sigma > 0:
        image = gaussian(image, sigma=gaussian_sigma, preserve_range=True)

    # Median filter to remove salt-and-pepper noise
    if median_disk_size > 0:
        image = median(image, disk(median_disk_size))

    return image


def _create_segmentation_visualization(
    image: cp.ndarray,
    positions: List[Tuple[float, float]],
    max_sigma: float,
    cell_areas: List[float] = None,
    binary_mask: cp.ndarray = None,
) -> cp.ndarray:
    """Create segmentation visualization using actual binary mask if available."""
    if binary_mask is not None:
        max_intensity = image.max() if image.max() > 0 else 65535
        return (binary_mask * max_intensity).astype(image.dtype)
    visualization = image.copy()
    bright_marker = visualization.max()
    return draw_circular_cell_markers(
        visualization,
        positions,
        max_sigma,
        cell_areas,
        xp=cp,
        label_value=lambda _idx: bright_marker,
    )
