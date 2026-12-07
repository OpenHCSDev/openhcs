"""
CPU-based cell counting and multi-channel colocalization analysis for OpenHCS.

This module provides comprehensive cell counting capabilities using scikit-image,
supporting both single-channel and multi-channel analysis with various detection
methods and colocalization metrics.
"""

from __future__ import annotations

import logging
from dataclasses import dataclass
from typing import Any, Callable, Dict, List, Optional, Tuple

# Core scientific computing imports
import numpy as np
from scipy import ndimage
from skimage.feature import blob_log, blob_dog, blob_doh, peak_local_max
from skimage.filters import threshold_otsu, threshold_li, gaussian, median
from skimage.segmentation import watershed, clear_border
from skimage.morphology import remove_small_objects, disk
from skimage.measure import label, regionprops, regionprops_table

# OpenHCS imports
from openhcs.core.artifacts.relations import ArtifactMeasurementSubjectRelation
from openhcs.core.artifacts.specs import ArtifactSpec
from openhcs.core.artifacts.kinds import (
    MeasurementsArtifactType,
    ObjectLabelsArtifactType,
)
from openhcs.core.memory import numpy as numpy_func
from openhcs.core.measurements.measurement_row_materialization import (
    DataclassMeasurementColumnarRows,
)
from openhcs.core.pipeline.function_contracts import artifact_outputs
from openhcs.core.materialization.core import MaterializationSpec
from openhcs.core.materialization.options import CsvOptions, JsonOptions, ROIOptions
from openhcs.processing.backends.analysis.cell_counting_common import (
    AreaFilter,
    AreaFilterRequest,
    CellCountMeasurementFields,
    CellCountResult,
    ColocalizationAnalysis,
    ColocalizationAnalyzer,
    ColocalizationMethod,
    DetectionMethod,
    MultiChannelResult,
    analyze_colocalization,
    detect_cells_single_method,
    ThresholdMethod,
    WatershedThresholdBackend,
    WatershedThresholdMethodStrategy,
    colocalization_analyzer_catalog,
    detection_method_catalog,
)
from openhcs.processing.backends.analysis.cell_counting_cupy import (
    _MISSING_KEY,
    _MISSING_KEY_2,
    MinCellAreaRemoveBorderCellsMixin,
    WatershedThresholdMethodWatershedMinDistanceMixin,
    _DetectCellsBlobDogParamsRecord,
    _DetectCellsBlobLogParamsRecord,
    _DetectCellsThresholdParamsRecord,
)

_LABEL_CENTROID_AREA_MEAN_INTENSITY_ROSTER: tuple[str, ...] = ('label', 'centroid', 'area', 'mean_intensity')

_MISSING_KEY = object()

logger = logging.getLogger(__name__)

DEFAULT_WATERSHED_MAX_ECCENTRICITY = 0.95

WATERSHED_THRESHOLD_BACKEND = WatershedThresholdBackend(
    otsu=threshold_otsu,
    li=threshold_li,
)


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
    if image_stack.ndim != 3:
        raise ValueError(f"Expected 3D image stack, got {image_stack.ndim}D")

    results = []
    segmentation_masks = []

    # Store parameters for reproducibility (convert enums to values)
    parameters = {
        "detection_method": detection_method.value,
        "min_sigma": min_sigma,
        "max_sigma": max_sigma,
        "num_sigma": num_sigma,
        "threshold": threshold,
        "overlap": overlap,
        "watershed_footprint_size": watershed_footprint_size,
        "watershed_min_distance": watershed_min_distance,
        "watershed_threshold_method": watershed_threshold_method.value,
        "watershed_max_eccentricity": watershed_max_eccentricity,
        "gaussian_sigma": gaussian_sigma,
        "median_disk_size": median_disk_size,
        "min_cell_area": min_cell_area,
        "max_cell_area": max_cell_area,
        "remove_border_cells": remove_border_cells,
    }

    logging.info(
        f"Processing {image_stack.shape[0]} slices with {detection_method.value} method"
    )

    # Create output stack (will be preprocessed if enabled, otherwise original)
    output_stack = np.zeros_like(image_stack, dtype=np.float64)

    for z_idx in range(image_stack.shape[0]):
        slice_img = image_stack[z_idx].astype(np.float64)

        # Apply preprocessing if enabled
        if enable_preprocessing:
            slice_img = _preprocess_image(slice_img, gaussian_sigma, median_disk_size)

        # Store preprocessed (or original) slice in output stack
        output_stack[z_idx] = slice_img

        # Detect cells using specified method
        result = _detect_cells_single_method(
            slice_img, z_idx, detection_method, parameters
        )

        results.append(result)

        segmentation_mask = _create_segmentation_visualization(
            slice_img,
            result.cell_positions,
            max_sigma,
            result.cell_areas,
            result.binary_mask,
        )
        segmentation_masks.append(segmentation_mask)

    # Return preprocessed stack if preprocessing was enabled, otherwise original
    # This ensures consistent return signature for special outputs system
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
    if image_stack.ndim != 3:
        raise ValueError(f"Expected 3D image stack, got {image_stack.ndim}D")

    if chan_1 >= image_stack.shape[0] or chan_2 >= image_stack.shape[0]:
        raise ValueError(
            f"Channel indices {chan_1}, {chan_2} exceed stack size {image_stack.shape[0]}"
        )

    if chan_1 == chan_2:
        raise ValueError("Channel 1 and Channel 2 must be different")

    # Extract channel images
    chan_1_img = image_stack[chan_1 : chan_1 + 1]  # Keep 3D shape for consistency
    chan_2_img = image_stack[chan_2 : chan_2 + 1]

    # Count cells in each channel separately using the single-channel function
    # Channel 1 parameters (all explicit)
    chan_1_params = {
        "detection_method": chan_1_method.value,
        "min_sigma": chan_1_min_sigma,
        "max_sigma": chan_1_max_sigma,
        "num_sigma": chan_1_num_sigma,
        "threshold": chan_1_threshold,
        "overlap": chan_1_overlap,
        "watershed_footprint_size": chan_1_watershed_footprint_size,
        "watershed_min_distance": chan_1_watershed_min_distance,
        "watershed_threshold_method": chan_1_watershed_threshold_method.value,
        "watershed_max_eccentricity": DEFAULT_WATERSHED_MAX_ECCENTRICITY,
        "gaussian_sigma": chan_1_gaussian_sigma,
        "median_disk_size": chan_1_median_disk_size,
        "min_cell_area": chan_1_min_area,
        "max_cell_area": chan_1_max_area,
        "remove_border_cells": chan_1_remove_border_cells,
    }

    # Channel 2 parameters (all explicit)
    chan_2_params = {
        "detection_method": chan_2_method.value,
        "min_sigma": chan_2_min_sigma,
        "max_sigma": chan_2_max_sigma,
        "num_sigma": chan_2_num_sigma,
        "threshold": chan_2_threshold,
        "overlap": chan_2_overlap,
        "watershed_footprint_size": chan_2_watershed_footprint_size,
        "watershed_min_distance": chan_2_watershed_min_distance,
        "watershed_threshold_method": chan_2_watershed_threshold_method.value,
        "watershed_max_eccentricity": DEFAULT_WATERSHED_MAX_ECCENTRICITY,
        "gaussian_sigma": chan_2_gaussian_sigma,
        "median_disk_size": chan_2_median_disk_size,
        "min_cell_area": chan_2_min_area,
        "max_cell_area": chan_2_max_area,
        "remove_border_cells": chan_2_remove_border_cells,
    }

    # Keep the detector's canonical result objects for colocalization instead of
    # round-tripping through the public measurement-row projection.
    channel_results: list[CellCountResult] = []
    for channel_image, method, parameters, preprocess, sigma, disk_size in (
        (
            chan_1_img,
            chan_1_method,
            chan_1_params,
            chan_1_enable_preprocessing,
            chan_1_gaussian_sigma,
            chan_1_median_disk_size,
        ),
        (
            chan_2_img,
            chan_2_method,
            chan_2_params,
            chan_2_enable_preprocessing,
            chan_2_gaussian_sigma,
            chan_2_median_disk_size,
        ),
    ):
        channel_slice = channel_image[0].astype(np.float64)
        if preprocess:
            channel_slice = _preprocess_image(channel_slice, sigma, disk_size)
        channel_results.append(
            _detect_cells_single_method(
                channel_slice,
                0,
                method,
                parameters,
            )
        )

    # Perform colocalization analysis
    multi_results = []
    output_stack = image_stack.copy()

    chan_1_result, chan_2_result = channel_results

    # Analyze colocalization
    coloc_result = _analyze_colocalization(
        chan_1_result,
        chan_2_result,
        colocalization_method,
        max_distance,
        min_overlap_area,
        intensity_threshold,
    )

    multi_results.append(coloc_result)

    # Create colocalization visualization if requested
    if return_colocalization_map:
        coloc_map = _create_colocalization_map(
            image_stack[chan_1], image_stack[chan_2], coloc_result
        )
        # Replace one of the channels with the colocalization map
        output_stack = np.stack([image_stack[chan_1], image_stack[chan_2], coloc_map])

    return output_stack, multi_results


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


def _detect_cells_single_method(
    image: np.ndarray, slice_idx: int, method: DetectionMethod, params: Dict[str, Any]
) -> CellCountResult:
    return detect_cells_single_method(
        image, slice_idx, method, params, methods=DETECTION_METHODS,
    )


def _detect_cells_blob_log(
    image: np.ndarray, slice_idx: int, params: Dict[str, Any]
) -> CellCountResult:
    """Detect cells using Laplacian of Gaussian blob detection."""
    _decoded_params = _DetectCellsBlobLogParamsRecord(
        min_sigma=params['min_sigma'],
        max_sigma=params['max_sigma'],
        num_sigma=params['num_sigma'],
        threshold=params['threshold'],
        overlap=params['overlap'],
        min_cell_area=params.get('min_cell_area', _MISSING_KEY),
        max_cell_area=params.get('max_cell_area', _MISSING_KEY),
    )
    blobs = blob_log(
        image,
        min_sigma=_decoded_params.min_sigma,
        max_sigma=_decoded_params.max_sigma,
        num_sigma=_decoded_params.num_sigma,
        threshold=_decoded_params.threshold,
        overlap=_decoded_params.overlap,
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
        confidence = float(sigma / _decoded_params.max_sigma)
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
                min_area=_decoded_params.require_min_cell_area(),
                max_area=_decoded_params.require_max_cell_area(),
            )
        )
        .as_measurement_args()
    )

    return CellCountResult.from_measurements(
        slice_idx, DetectionMethod.BLOB_LOG.value, *filtered_data, params
    )


def _detect_cells_blob_dog(
    image: np.ndarray, slice_idx: int, params: Dict[str, Any]
) -> CellCountResult:
    """Detect cells using Difference of Gaussian blob detection."""
    _decoded_params = _DetectCellsBlobDogParamsRecord(
        min_sigma=params['min_sigma'],
        max_sigma=params['max_sigma'],
        threshold=params['threshold'],
        overlap=params['overlap'],
        min_cell_area=params.get('min_cell_area', _MISSING_KEY),
        max_cell_area=params.get('max_cell_area', _MISSING_KEY),
    )
    blobs = blob_dog(
        image,
        min_sigma=_decoded_params.min_sigma,
        max_sigma=_decoded_params.max_sigma,
        threshold=_decoded_params.threshold,
        overlap=_decoded_params.overlap,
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

        confidence = float(sigma / _decoded_params.max_sigma)
        confidences.append(confidence)

    filtered_data = (
        AreaFilter()
        .apply(
            AreaFilterRequest.from_measurements(
                positions,
                areas,
                intensities,
                confidences,
                min_area=_decoded_params.require_min_cell_area(),
                max_area=_decoded_params.require_max_cell_area(),
            )
        )
        .as_measurement_args()
    )

    return CellCountResult.from_measurements(
        slice_idx, DetectionMethod.BLOB_DOG.value, *filtered_data, params
    )


def _detect_cells_blob_doh(
    image: np.ndarray, slice_idx: int, params: Dict[str, Any]
) -> CellCountResult:
    """Detect cells using Determinant of Hessian blob detection."""
    _decoded_params = _DetectCellsBlobLogParamsRecord(
        min_sigma=params['min_sigma'],
        max_sigma=params['max_sigma'],
        num_sigma=params['num_sigma'],
        threshold=params['threshold'],
        overlap=params['overlap'],
        min_cell_area=params.get('min_cell_area', _MISSING_KEY),
        max_cell_area=params.get('max_cell_area', _MISSING_KEY),
    )
    blobs = blob_doh(
        image,
        min_sigma=_decoded_params.min_sigma,
        max_sigma=_decoded_params.max_sigma,
        num_sigma=_decoded_params.num_sigma,
        threshold=_decoded_params.threshold,
        overlap=_decoded_params.overlap,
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

        confidence = float(sigma / _decoded_params.max_sigma)
        confidences.append(confidence)

    filtered_data = (
        AreaFilter()
        .apply(
            AreaFilterRequest.from_measurements(
                positions,
                areas,
                intensities,
                confidences,
                min_area=_decoded_params.require_min_cell_area(),
                max_area=_decoded_params.require_max_cell_area(),
            )
        )
        .as_measurement_args()
    )

    return CellCountResult.from_measurements(
        slice_idx, DetectionMethod.BLOB_DOH.value, *filtered_data, params
    )


@dataclass(frozen=True)
class _DetectCellsWatershedParamsRecord:
    detect_cells_watershed_params_record2: _DetectCellsWatershedParamsRecord2
    watershed_max_eccentricity: object = _MISSING_KEY
    watershed_min_distance: object = _MISSING_KEY
    watershed_footprint_size: object = _MISSING_KEY
    max_cell_area: object = _MISSING_KEY

    def require_watershed_max_eccentricity(self) -> object:
        if self.watershed_max_eccentricity is _MISSING_KEY:
            raise KeyError('watershed_max_eccentricity')
        return self.watershed_max_eccentricity

    def require_watershed_min_distance(self) -> object:
        if self.watershed_min_distance is _MISSING_KEY:
            raise KeyError('watershed_min_distance')
        return self.watershed_min_distance

    def require_watershed_footprint_size(self) -> object:
        if self.watershed_footprint_size is _MISSING_KEY:
            raise KeyError('watershed_footprint_size')
        return self.watershed_footprint_size

    def require_max_cell_area(self) -> object:
        if self.max_cell_area is _MISSING_KEY:
            raise KeyError('max_cell_area')
        return self.max_cell_area


@dataclass(frozen=True, kw_only=True)
class _DetectCellsWatershedParamsRecord2(
    WatershedThresholdMethodWatershedMinDistanceMixin,
    MinCellAreaRemoveBorderCellsMixin,
):
    watershed_max_eccentricity: object


def _detect_cells_watershed(
    image: np.ndarray, slice_idx: int, params: Dict[str, Any]
) -> CellCountResult:
    """Detect cells using shape-aware watershed segmentation.

    Only applies watershed splitting to round objects (low eccentricity).
    Elongated objects (high eccentricity) are kept as single cells.
    """
    _decoded_params_2 = _DetectCellsWatershedParamsRecord2(
        watershed_threshold_method=params['watershed_threshold_method'],
        min_cell_area=params['min_cell_area'],
        remove_border_cells=params['remove_border_cells'],
        watershed_max_eccentricity=params.get('watershed_max_eccentricity', _MISSING_KEY),
        watershed_min_distance=params.get('watershed_min_distance', _MISSING_KEY),
        watershed_footprint_size=params.get('watershed_footprint_size', _MISSING_KEY),
        max_cell_area=params.get('max_cell_area', _MISSING_KEY),
    )
    _decoded_params = _DetectCellsWatershedParamsRecord(
        detect_cells_watershed_params_record2=_decoded_params_2,
        watershed_max_eccentricity=_decoded_params_2.watershed_max_eccentricity,
        watershed_min_distance=_decoded_params_2.watershed_min_distance,
        watershed_footprint_size=_decoded_params_2.watershed_footprint_size,
        max_cell_area=_decoded_params_2.max_cell_area,
    )
    threshold_val = WatershedThresholdMethodStrategy.for_method_value(
        _decoded_params.detect_cells_watershed_params_record2.watershed_threshold_method,
    ).threshold(
        WATERSHED_THRESHOLD_BACKEND,
        image,
        _decoded_params.detect_cells_watershed_params_record2.watershed_threshold_method,
    )

    # Create binary mask
    binary = image > threshold_val

    # Remove small objects and border objects
    binary = remove_small_objects(binary, min_size=_decoded_params.detect_cells_watershed_params_record2.min_cell_area)
    if _decoded_params.detect_cells_watershed_params_record2.remove_border_cells:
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
        max_eccentricity = _decoded_params.require_watershed_max_eccentricity()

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
        min_distance = _decoded_params.require_watershed_min_distance()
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
                (_decoded_params.require_watershed_footprint_size(), _decoded_params.require_watershed_footprint_size())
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
        if _decoded_params.detect_cells_watershed_params_record2.min_cell_area <= area <= _decoded_params.require_max_cell_area():
            x = float(props["centroid-1"][i])  # centroid-1 is x (column)
            y = float(props["centroid-0"][i])  # centroid-0 is y (row)
            positions.append((x, y))
            areas.append(float(area))
            intensities.append(float(props["mean_intensity"][i]))
            confidence = min(1.0, area / _decoded_params.require_max_cell_area())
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
        params,
        binary_mask=filtered_labeled_mask,
    )


def _detect_cells_threshold(
    image: np.ndarray, slice_idx: int, params: Dict[str, Any]
) -> CellCountResult:
    """Detect cells using simple thresholding and connected components."""
    # Apply threshold
    _decoded_params = _DetectCellsThresholdParamsRecord(
        threshold=params['threshold'],
        min_cell_area=params['min_cell_area'],
        remove_border_cells=params['remove_border_cells'],
        max_cell_area=params.get('max_cell_area', _MISSING_KEY_2),
    )
    binary = image > _decoded_params.threshold * image.max()

    # Remove small objects and border objects
    binary = remove_small_objects(binary, min_size=_decoded_params.min_cell_area)
    if _decoded_params.remove_border_cells:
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
        if _decoded_params.min_cell_area <= area <= _decoded_params.require_max_cell_area():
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
        params,
        binary_mask=filtered_labeled_mask,  # Labeled mask with only cells that passed all filters
    )


DetectionMethodHandler = Callable[
    [np.ndarray, int, Dict[str, Any]],
    CellCountResult,
]


DETECTION_METHODS: dict[DetectionMethod, DetectionMethodHandler] = detection_method_catalog(
    blob_log=_detect_cells_blob_log,
    blob_dog=_detect_cells_blob_dog,
    blob_doh=_detect_cells_blob_doh,
    watershed=_detect_cells_watershed,
    threshold=_detect_cells_threshold,
)


def _analyze_colocalization(
    chan_1_result: CellCountResult,
    chan_2_result: CellCountResult,
    method: ColocalizationMethod,
    max_distance: float,
    min_overlap_area: float,
    intensity_threshold: float,
) -> MultiChannelResult:
    return analyze_colocalization(
        chan_1_result, chan_2_result, method,
        max_distance, min_overlap_area, intensity_threshold,
        analyzers=COLOCALIZATION_ANALYZERS,
    )


COLOCALIZATION_ANALYZERS: dict[ColocalizationMethod, ColocalizationAnalyzer] = (
    colocalization_analyzer_catalog(
        distance_based=(
            lambda chan_1_result, chan_2_result, max_distance, _min_overlap_area, _intensity_threshold: ColocalizationAnalysis().distance_based(
                chan_1_result,
                chan_2_result,
                max_distance,
            )
        ),
        overlap_area=(
            lambda chan_1_result, chan_2_result, _max_distance, min_overlap_area, _intensity_threshold: ColocalizationAnalysis().overlap_based(
                chan_1_result,
                chan_2_result,
                min_overlap_area,
            )
        ),
        intensity_correlation=(
            lambda chan_1_result, chan_2_result, _max_distance, _min_overlap_area, intensity_threshold: ColocalizationAnalysis().intensity_based(
                chan_1_result,
                chan_2_result,
                intensity_threshold,
            )
        ),
        manders_coefficients=(
            lambda chan_1_result, chan_2_result, _max_distance, _min_overlap_area, intensity_threshold: ColocalizationAnalysis().manders(
                chan_1_result,
                chan_2_result,
                intensity_threshold,
            )
        ),
    )
)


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


def _create_colocalization_map(
    chan_1_img: np.ndarray, chan_2_img: np.ndarray, coloc_result: MultiChannelResult
) -> np.ndarray:
    """Create colocalization visualization map."""
    # Create RGB-like visualization
    coloc_map = np.zeros_like(chan_1_img)

    # Mark colocalized positions
    for x, y in coloc_result.overlap_positions:
        # Create markers for colocalized cells
        rr, cc = np.ogrid[: chan_1_img.shape[0], : chan_1_img.shape[1]]
        mask = (rr - y) ** 2 + (cc - x) ** 2 <= 25  # 5-pixel radius

        valid_mask = (
            (rr >= 0)
            & (rr < chan_1_img.shape[0])
            & (cc >= 0)
            & (cc < chan_1_img.shape[1])
        )
        mask = mask & valid_mask

        coloc_map[mask] = chan_1_img.max()  # Bright colocalization markers

    return coloc_map
