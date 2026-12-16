"""
CPU-based cell counting and multi-channel colocalization analysis for OpenHCS.

This module provides comprehensive cell counting capabilities using scikit-image,
supporting both single-channel and multi-channel analysis with various detection
methods and colocalization metrics.
"""

from __future__ import annotations

import logging
from dataclasses import dataclass
from typing import List, Optional, Tuple

# Core scientific computing imports
import numpy as np
from arraypipe.artifacts.payload_kinds import (
    MeasurementsArtifactType,
    ObjectLabelsArtifactType,
)
from arraypipe.artifacts.payload_relations import ArtifactMeasurementSubjectRelation
from arraypipe.artifacts.specs import ArtifactSpec
from arraypipe.materialization.contracts import MaterializationSpec
from arraypipe.materialization.options import CsvOptions, JsonOptions
from arraypipe.measurements.measurement_row_materialization import DataclassMeasurementColumnarRows
from arraypipe.memory import numpy as numpy_func
from arraypipe.pipeline.function_contracts import artifact_outputs
from skimage.filters import gaussian, median
from skimage.morphology import disk

# OpenHCS imports
from openhcs.domains.microscopy.roi.options import ROIOptions
from openhcs.processing.backends.analysis.cell_counting_colocalization import (
    analyze_colocalization,
    create_colocalization_map,
)
from openhcs.processing.backends.analysis.cell_counting_common import (
    CellCountMeasurementFields,
    CellCountResult,
    ColocalizationMethod,
    CpuCellDetectionParams,
    DetectionMethod,
    MultiChannelResult,
    ThresholdMethod,
    run_multi_channel_colocalization,
    run_single_channel_slices,
)
from openhcs.processing.backends.analysis.cell_counting_detectors import _detect_cells_single_method

logger = logging.getLogger(__name__)

DEFAULT_WATERSHED_MAX_ECCENTRICITY = 0.95


@dataclass(frozen=True)
class CellCountMeasurementRow(CellCountMeasurementFields):
    """Serializable per-plane measurements without the label-array payload."""

    @classmethod
    def from_result(cls, result: CellCountResult) -> CellCountMeasurementRow:
        return cls(
            slice_index=result.slice_index,
            method=result.method,
            cell_count=result.cell_count,
            cell_positions=result.cell_positions,
            cell_areas=result.cell_areas,
            cell_intensities=result.cell_intensities,
            detection_confidence=result.detection_confidence,
            parameters_used=result.parameters_used,
        )


@numpy_func
@artifact_outputs(
    ArtifactSpec(
        name="cell_counts",
        artifact_type=MeasurementsArtifactType,
        materialization=MaterializationSpec(CsvOptions(filename_suffix="_details.csv")),
        relations=(ArtifactMeasurementSubjectRelation(),),
    ),
    ArtifactSpec(
        name="segmentation_masks",
        artifact_type=ObjectLabelsArtifactType,
        materialization=MaterializationSpec(ROIOptions()),
    ),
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
    watershed_min_distance: Optional[
        int
    ] = None,  # Minimum distance between peaks (None = auto-calculate)
    watershed_threshold_method: ThresholdMethod = ThresholdMethod.OTSU,  # UI will show threshold methods
    watershed_max_eccentricity: float = DEFAULT_WATERSHED_MAX_ECCENTRICITY,  # Max eccentricity to apply watershed (0=circle, 1=line)
    # Preprocessing parameters
    enable_preprocessing: bool = True,
    gaussian_sigma: float = 1.0,  # Gaussian blur sigma
    median_disk_size: int = 1,  # Median filter disk size
    # Filtering parameters
    min_cell_area: int = 10,  # Minimum cell area (pixels)
    max_cell_area: int = 1000,  # Maximum cell area (pixels)
    remove_border_cells: bool = True,  # Remove cells touching image border
) -> tuple[np.ndarray, DataclassMeasurementColumnarRows, np.ndarray]:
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
        watershed_max_eccentricity: Maximum object eccentricity eligible for watershed splitting (0=circle, 1=line)
        enable_preprocessing: Apply Gaussian and median filtering
        gaussian_sigma: Standard deviation for Gaussian blur
        median_disk_size: Disk size for median filtering
        min_cell_area: Minimum area for valid cells
        max_cell_area: Maximum area for valid cells
        remove_border_cells: Remove cells touching image borders
    Returns:
        output_stack: Original image stack unchanged (Z, Y, X)
        cell_count_results: List of CellCountResult objects for each slice
        segmentation_masks: Aligned segmentation labels for each slice
    """
    parameters = CpuCellDetectionParams.from_cpu_options(
        detection_method=detection_method,
        min_sigma=min_sigma,
        max_sigma=max_sigma,
        num_sigma=num_sigma,
        threshold=threshold,
        overlap=overlap,
        watershed_footprint_size=watershed_footprint_size,
        watershed_min_distance=watershed_min_distance,
        watershed_threshold_method=watershed_threshold_method,
        watershed_max_eccentricity=watershed_max_eccentricity,
        gaussian_sigma=gaussian_sigma,
        median_disk_size=median_disk_size,
        min_cell_area=min_cell_area,
        max_cell_area=max_cell_area,
        remove_border_cells=remove_border_cells,
    )
    prepare = (
        (lambda s: _preprocess_image(s.astype(np.float64), gaussian_sigma, median_disk_size))
        if enable_preprocessing
        else (lambda s: s.astype(np.float64))
    )
    processed_slices, results, segmentation_masks = run_single_channel_slices(
        image_stack,
        detection_method=detection_method,
        parameters=parameters,
        prepare_slice=prepare,
        detect_slice=_detect_cells_single_method,
        build_mask=lambda slice_img, result: _create_segmentation_visualization(
            slice_img,
            result.cell_positions,
            max_sigma,
            result.cell_areas,
            result.binary_mask,
        ),
    )
    output_stack = np.stack(processed_slices) if processed_slices else np.zeros_like(image_stack, dtype=np.float64)
    return (
        output_stack,
        DataclassMeasurementColumnarRows(
            tuple(CellCountMeasurementRow.from_result(result) for result in results),
            row_type=CellCountMeasurementRow,
        ),
        np.stack(segmentation_masks),
    )


@numpy_func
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
    chan_1_params = CpuCellDetectionParams.from_cpu_options(
        detection_method=chan_1_method,
        min_sigma=chan_1_min_sigma,
        max_sigma=chan_1_max_sigma,
        num_sigma=chan_1_num_sigma,
        threshold=chan_1_threshold,
        overlap=chan_1_overlap,
        watershed_footprint_size=chan_1_watershed_footprint_size,
        watershed_min_distance=chan_1_watershed_min_distance,
        watershed_threshold_method=chan_1_watershed_threshold_method,
        watershed_max_eccentricity=DEFAULT_WATERSHED_MAX_ECCENTRICITY,
        gaussian_sigma=chan_1_gaussian_sigma,
        median_disk_size=chan_1_median_disk_size,
        min_cell_area=chan_1_min_area,
        max_cell_area=chan_1_max_area,
        remove_border_cells=chan_1_remove_border_cells,
    )
    chan_2_params = CpuCellDetectionParams.from_cpu_options(
        detection_method=chan_2_method,
        min_sigma=chan_2_min_sigma,
        max_sigma=chan_2_max_sigma,
        num_sigma=chan_2_num_sigma,
        threshold=chan_2_threshold,
        overlap=chan_2_overlap,
        watershed_footprint_size=chan_2_watershed_footprint_size,
        watershed_min_distance=chan_2_watershed_min_distance,
        watershed_threshold_method=chan_2_watershed_threshold_method,
        watershed_max_eccentricity=DEFAULT_WATERSHED_MAX_ECCENTRICITY,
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
            (lambda s: _preprocess_image(s.astype(np.float64), chan_1_gaussian_sigma, chan_1_median_disk_size))
            if chan_1_enable_preprocessing
            else (lambda s: s.astype(np.float64))
        ),
        chan_2_method=chan_2_method,
        chan_2_params=chan_2_params,
        chan_2_prepare=(
            (lambda s: _preprocess_image(s.astype(np.float64), chan_2_gaussian_sigma, chan_2_median_disk_size))
            if chan_2_enable_preprocessing
            else (lambda s: s.astype(np.float64))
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


def _preprocess_image(
    image: np.ndarray, gaussian_sigma: float, median_disk_size: int
) -> np.ndarray:
    """Apply preprocessing to enhance cell detection."""
    # Gaussian blur to reduce noise
    if gaussian_sigma > 0:
        logger.info(f"Applying Gaussian blur with sigma={gaussian_sigma}")
        image = gaussian(image, sigma=gaussian_sigma, preserve_range=True)

    # Median filter to remove salt-and-pepper noise
    if median_disk_size > 0:
        logger.info(f"Applying median filter with disk size={median_disk_size}")
        image = median(image, disk(median_disk_size))

    return image


def _create_segmentation_visualization(
    image: np.ndarray,
    positions: List[Tuple[float, float]],
    max_sigma: float,
    cell_areas: List[float] = None,
    binary_mask: np.ndarray = None,
) -> np.ndarray:
    """Create labeled segmentation mask from binary mask or positions.

    Returns a labeled mask where each connected region has a unique integer ID.
    This is required for ROI extraction in materialization.
    """

    # If we have a labeled mask from detection (watershed/threshold), use it directly
    # After the fix, binary_mask is actually a labeled mask for these methods
    if binary_mask is not None:
        # The mask is already labeled with unique IDs for each cell
        # Just ensure it's uint16 to support up to 65535 labels
        return binary_mask.astype(np.uint16)

    # Fallback to original circular marker approach for blob methods
    visualization = np.zeros(image.shape, dtype=np.int32)

    # Mark detected cells with their actual sizes
    for position_index, (x, y) in enumerate(positions):
        label_id = position_index + 1
        # Use actual cell area if available, otherwise fall back to max_sigma
        if cell_areas and position_index < len(cell_areas):
            # Convert area to radius (assuming circular cells)
            radius = np.sqrt(cell_areas[position_index] / np.pi)
        else:
            # Fallback to max_sigma for backward compatibility
            radius = max_sigma * 2

        # Create circular markers with actual cell size
        rr, cc = np.ogrid[: image.shape[0], : image.shape[1]]
        mask = (rr - y) ** 2 + (cc - x) ** 2 <= radius**2

        # Ensure indices are within bounds
        valid_mask = (
            (rr >= 0) & (rr < image.shape[0]) & (cc >= 0) & (cc < image.shape[1])
        )
        mask = mask & valid_mask

        visualization[mask] = label_id

    return visualization
