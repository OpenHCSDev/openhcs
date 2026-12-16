"""
GPU-accelerated cell counting and multi-channel colocalization analysis for OpenHCS.

This module provides comprehensive cell counting capabilities using pyclesperanto,
supporting both single-channel and multi-channel analysis with various detection
methods and colocalization metrics.
"""


import numpy as np
import logging
from typing import Any, List, Tuple

from openhcs.processing.backends.analysis.cell_counting_pyclesperanto_detectors import _detect_cells_single_method

logger = logging.getLogger(__name__)

import pyclesperanto as cle

# OpenHCS imports
from arraypipe.memory import pyclesperanto as pyclesperanto_func
from arraypipe.pipeline.function_contracts import artifact_outputs
from arraypipe.materialization.contracts import MaterializationSpec
from arraypipe.materialization.options import CsvOptions, JsonOptions
from openhcs.processing.backends.analysis.cell_counting_colocalization import (
    analyze_colocalization,
    create_colocalization_map,
)
from openhcs.processing.backends.analysis.cell_counting_common import (
    CellCountResult,
    CellDetectionParams,
    ColocalizationMethod,
    DetectionMethod,
    MultiChannelResult,
    ThresholdMethod,
    run_multi_channel_colocalization,
    run_single_channel_slices,
)


def count_cells_single_channel(
    image_stack: np.ndarray,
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
) -> Tuple[np.ndarray, List[CellCountResult], List[Any]]:
    """
    Count cells in single-channel image stack using various detection methods.

    Args:
        image_stack: 3D array (Z, Y, X) where each Z slice is processed independently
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
        (lambda s: _preprocess_image(s, gaussian_sigma, median_disk_size))
        if enable_preprocessing
        else (lambda s: s)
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
                    slice_img, result.cell_positions, max_sigma
                )
            )
            if return_segmentation_mask
            else None
        ),
    )
    return image_stack, results, segmentation_masks


@pyclesperanto_func
@artifact_outputs(
    (
        "multi_channel_counts",
        MaterializationSpec(
            JsonOptions(filename_suffix=".json", wrap_list=True),
            CsvOptions(filename_suffix="_details.csv"),
            primary=0,
        ),
    )
)
def count_cells_multi_channel(
    image_stack: np.ndarray,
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
) -> Tuple[np.ndarray, List[MultiChannelResult]]:
    """
    Count cells in multi-channel image stack with colocalization analysis.

    Each channel can be processed with independent parameters, providing the same
    flexibility as the single-channel function for each channel separately.

    Args:
        image_stack: 3D array (Z, Y, X) where Z represents different channels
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
            (lambda s: _preprocess_image(s, chan_1_gaussian_sigma, chan_1_median_disk_size))
            if chan_1_enable_preprocessing
            else (lambda s: s)
        ),
        chan_2_method=chan_2_method,
        chan_2_params=chan_2_params,
        chan_2_prepare=(
            (lambda s: _preprocess_image(s, chan_2_gaussian_sigma, chan_2_median_disk_size))
            if chan_2_enable_preprocessing
            else (lambda s: s)
        ),
        detect_slice=_detect_cells_single_method,
        colocalization_method=colocalization_method,
        max_distance=max_distance,
        min_overlap_area=min_overlap_area,
        intensity_threshold=intensity_threshold,
        return_colocalization_map=return_colocalization_map,
        analyze_colocalization_fn=analyze_colocalization,
        create_colocalization_map_fn=create_colocalization_map,
        stack_fn=np.stack,
    )


def _preprocess_image(image, gaussian_sigma: float, median_disk_size: int):
    """Apply preprocessing to enhance cell detection using pyclesperanto."""
    # Assume image is already a pyclesperanto array
    gpu_image = image

    # Gaussian blur to reduce noise
    if gaussian_sigma > 0:
        gpu_image = cle.gaussian_blur(
            gpu_image, sigma_x=gaussian_sigma, sigma_y=gaussian_sigma
        )

    # Median filter to remove salt-and-pepper noise
    if median_disk_size > 0:
        gpu_image = cle.median_box(
            gpu_image, radius_x=median_disk_size, radius_y=median_disk_size
        )

    # Return the GPU array
    return gpu_image


def _create_segmentation_visualization(
    image: np.ndarray, positions: List[Tuple[float, float]], max_sigma: float
) -> np.ndarray:
    """Create segmentation visualization with detected cells marked."""
    if isinstance(image, np.ndarray):
        visualization = image.copy()
    else:
        visualization = cle.pull(image).copy()

    # Mark detected cells
    for x, y in positions:
        # Create small circular markers
        rr, cc = np.ogrid[: image.shape[0], : image.shape[1]]
        mask = (rr - y) ** 2 + (cc - x) ** 2 <= (max_sigma * 2) ** 2

        # Ensure indices are within bounds
        valid_mask = (
            (rr >= 0) & (rr < image.shape[0]) & (cc >= 0) & (cc < image.shape[1])
        )
        mask = mask & valid_mask

        visualization[mask] = visualization.max()  # Bright markers

    return visualization
