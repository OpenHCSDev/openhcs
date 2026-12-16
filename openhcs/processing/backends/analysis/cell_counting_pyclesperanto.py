"""
GPU-accelerated cell counting and multi-channel colocalization analysis for OpenHCS.

This module provides comprehensive cell counting capabilities using pyclesperanto,
supporting both single-channel and multi-channel analysis with various detection
methods and colocalization metrics.
"""


from __future__ import annotations

import numpy as np
import logging
from typing import Any, List, Tuple

import gc
from collections.abc import Callable, Sequence
import pyclesperanto as cle
from openhcs.processing.backends.analysis.cell_counting_common import (
    CellCountResult,
    CellDetectionParams,
    DetectionMethod,
    detect_cells_single_method,
    detection_method_catalog,
)

logger = logging.getLogger(__name__)


# OpenHCS imports
from arraypipe.memory import pyclesperanto as pyclesperanto_func
from arraypipe.pipeline.function_contracts import artifact_outputs
from openhcs.processing.backends.analysis.cell_counting_common import (
    MULTI_CHANNEL_ARTIFACT_OUTPUT,
    ColocalizationMethod,
    MultiChannelResult,
    ThresholdMethod,
    draw_circular_cell_markers,
    run_multi_channel_colocalization,
    run_single_channel_slices,
)
from dataclasses import dataclass


REQUIRED_DISTRIBUTIONS = ("pyclesperanto",)

def _detect_cells_single_method(
    image: np.ndarray, slice_idx: int, method: DetectionMethod, params: CellDetectionParams
) -> CellCountResult:
    return detect_cells_single_method(
        image, slice_idx, method, params, methods=_DETECTION_METHODS,
    )

@dataclass(frozen=True)
class _LabelledPixelStats:
    label: Sequence[int] = ()
    centroid_x: Sequence[float] | None = None
    centroid_y: Sequence[float] | None = None
    area: Sequence[float] = ()
    mean_intensity: Sequence[float] = ()

    @classmethod
    def from_dict(cls, stats_dict: dict[str, Any]) -> _LabelledPixelStats:
        return cls(
            label=stats_dict.get("label", ()),
            centroid_x=stats_dict.get("centroid_x"),
            centroid_y=stats_dict.get("centroid_y"),
            area=stats_dict.get("area", ()),
            mean_intensity=stats_dict.get("mean_intensity", ()),
        )

    def _collect(
        self,
        count: int,
        area_for_index: Callable[[int], float],
        confidence_for_item: Callable[[float, float], float],
        accept_area: Callable[[float], bool],
    ) -> tuple[list[tuple[float, float]], list[float], list[float], list[float]]:
        assert self.centroid_x is not None and self.centroid_y is not None
        positions: list[tuple[float, float]] = []
        areas: list[float] = []
        intensities: list[float] = []
        confidences: list[float] = []
        for i in range(count):
            area = area_for_index(i)
            if not accept_area(area):
                continue
            positions.append((float(self.centroid_x[i]), float(self.centroid_y[i])))
            areas.append(area)
            intensity = float(self.mean_intensity[i]) if i < len(self.mean_intensity) else 1.0
            intensities.append(intensity)
            confidences.append(confidence_for_item(area, intensity))
        return positions, areas, intensities, confidences

    def extract_detections(
        self, *, sigma: float, max_response: float
    ) -> tuple[list[tuple[float, float]], list[float], list[float], list[float]]:
        if self.centroid_x is None or len(self.centroid_x) == 0:
            return [], [], [], []
        if self.centroid_y is None:
            raise KeyError("centroid_y")
        default_area = sigma**2
        return self._collect(
            min(len(self.centroid_x), len(self.centroid_y)),
            lambda i: float(self.area[i]) if i < len(self.area) else default_area,
            lambda _area, intensity: min(1.0, intensity / max_response),
            lambda _area: True,
        )

    def extract_area_filtered_detections(
        self,
        *,
        min_cell_area: float,
        max_cell_area: float,
        confidence_scale: float,
        use_intensity_confidence: bool = False,
    ) -> tuple[list[tuple[float, float]], list[float], list[float], list[float]]:
        if not self.label or self.centroid_x is None or self.centroid_y is None:
            return [], [], [], []
        count = min(len(self.label), len(self.centroid_x), len(self.centroid_y), len(self.area))
        score_fn: Callable[[float, float], float] = (
            (lambda _area, intensity: intensity / confidence_scale if confidence_scale > 0 else 1.0)
            if use_intensity_confidence
            else (lambda area, _intensity: min(1.0, area / confidence_scale))
        )
        return self._collect(
            count,
            lambda i: float(self.area[i]),
            score_fn,
            lambda area: min_cell_area <= area <= max_cell_area,
        )

def _label_and_filter_cle(
    binary: np.ndarray,
    params: CellDetectionParams,
    *,
    filter_large_labels: bool = True,
):
    labels = cle.connected_components_labeling(binary)
    labels = cle.remove_small_labels(labels, minimum_size=params.min_cell_area)
    if filter_large_labels:
        labels = cle.remove_large_labels(labels, maximum_size=params.max_cell_area)
    return labels

def _detect_cells_cle_dog_blob(
    gpu_image: np.ndarray,
    slice_idx: int,
    params: CellDetectionParams,
    *,
    sigma1: float,
    sigma2: float,
    dilation_steps: int,
    method_name: str,
) -> CellCountResult:
    blurred1 = cle.gaussian_blur(gpu_image, sigma_x=sigma1, sigma_y=sigma1)
    blurred2 = cle.gaussian_blur(gpu_image, sigma_x=sigma2, sigma_y=sigma2)
    abs_edges = cle.absolute(cle.subtract_images(blurred1, blurred2))
    max_response = cle.maximum_of_all_pixels(abs_edges)
    thresholded = cle.greater_constant(abs_edges, scalar=params.threshold * max_response)
    maxima = cle.detect_maxima(abs_edges, radius_x=int(sigma1), radius_y=int(sigma1))
    dilated = cle.binary_and(thresholded, maxima)
    for _ in range(dilation_steps):
        dilated = cle.dilate_box(dilated)
    labels = _label_and_filter_cle(dilated, params)
    if cle.maximum_of_all_pixels(labels) > 0:
        stats_dict = cle.statistics_of_labelled_pixels(gpu_image, labels)
        detections = _LabelledPixelStats.from_dict(stats_dict).extract_detections(
            sigma=sigma1, max_response=max_response
        )
    else:
        detections = ([], [], [], [])
    return CellCountResult.from_measurements(
        slice_idx, method_name, *detections, params.as_mapping()
    )

def _detect_cells_blob_log(
    image: np.ndarray, slice_idx: int, params: CellDetectionParams
) -> CellCountResult:
    """Detect cells using fast LoG-like blob detection."""
    sigma = (params.min_sigma + params.max_sigma) / 2
    return _detect_cells_cle_dog_blob(
        image,
        slice_idx,
        params,
        sigma1=sigma,
        sigma2=sigma * 1.6,
        dilation_steps=6,
        method_name="blob_log_pyclesperanto",
    )

def _detect_cells_blob_dog(
    image: np.ndarray, slice_idx: int, params: CellDetectionParams
) -> CellCountResult:
    """Detect cells using fast Difference of Gaussians blob detection."""
    return _detect_cells_cle_dog_blob(
        image,
        slice_idx,
        params,
        sigma1=params.min_sigma,
        sigma2=params.max_sigma,
        dilation_steps=3,
        method_name="blob_dog_pyclesperanto",
    )

def _detect_cells_blob_doh(
    image: np.ndarray, slice_idx: int, params: CellDetectionParams
) -> CellCountResult:
    """Detect cells using Hessian-like detection with pyclesperanto."""
    sigma = (params.min_sigma + params.max_sigma) / 2
    edges = cle.binary_edge_detection(cle.gaussian_blur(image, sigma_x=sigma, sigma_y=sigma))
    threshold_val = params.threshold * cle.maximum_of_all_pixels(image)
    thresholded = cle.greater_constant(image, scalar=threshold_val)
    maxima = cle.detect_maxima_box(
        edges, radius_x=int(params.min_sigma), radius_y=int(params.min_sigma)
    )
    dilated = cle.dilate_box(cle.binary_and(thresholded, maxima))
    labels = _label_and_filter_cle(dilated, params)
    stats_dict = cle.statistics_of_labelled_pixels(image, labels)
    filtered_data = _LabelledPixelStats.from_dict(
        stats_dict
    ).extract_area_filtered_detections(
        min_cell_area=params.min_cell_area,
        max_cell_area=params.max_cell_area,
        confidence_scale=float(np.pi * params.max_sigma**2),
    )
    return CellCountResult.from_measurements(
        slice_idx, "blob_doh_pyclesperanto", *filtered_data, params.as_mapping()
    )

def _finalize_cle_binary_detections(
    gpu_image: np.ndarray,
    binary: np.ndarray,
    slice_idx: int,
    params: CellDetectionParams,
    *,
    method_name: str,
    confidence_scale: float,
    filter_large_labels: bool,
    use_intensity_confidence: bool,
) -> CellCountResult:
    temp_labels_filtered = _label_and_filter_cle(
        binary, params, filter_large_labels=filter_large_labels
    )
    binary = cle.greater_constant(temp_labels_filtered, scalar=0)
    del temp_labels_filtered
    if params.remove_border_cells:
        temp_labels_no_border = cle.remove_labels_on_edges(
            cle.connected_components_labeling(binary)
        )
        binary = cle.greater_constant(temp_labels_no_border, scalar=0)
        del temp_labels_no_border
    labels = cle.connected_components_labeling(binary)
    del binary
    stats_dict = cle.statistics_of_labelled_pixels(gpu_image, labels)
    del labels
    filtered_data = _LabelledPixelStats.from_dict(
        stats_dict
    ).extract_area_filtered_detections(
        min_cell_area=params.min_cell_area,
        max_cell_area=params.max_cell_area,
        confidence_scale=confidence_scale,
        use_intensity_confidence=use_intensity_confidence,
    )
    gc.collect()
    return CellCountResult.from_measurements(
        slice_idx, method_name, *filtered_data, params.as_mapping()
    )

def _detect_cells_watershed(
    image: np.ndarray, slice_idx: int, params: CellDetectionParams
) -> CellCountResult:
    """Detect cells using watershed segmentation with pyclesperanto."""
    binary = cle.threshold_otsu(image)
    return _finalize_cle_binary_detections(
        image,
        binary,
        slice_idx,
        params,
        method_name="watershed_pyclesperanto",
        confidence_scale=float(params.max_cell_area),
        filter_large_labels=True,
        use_intensity_confidence=False,
    )

def _detect_cells_threshold(
    image: np.ndarray, slice_idx: int, params: CellDetectionParams
) -> CellCountResult:
    """Detect cells using simple thresholding and connected components with pyclesperanto."""
    max_intensity = cle.maximum_of_all_pixels(image)
    binary = cle.greater_constant(image, scalar=params.threshold * max_intensity)
    return _finalize_cle_binary_detections(
        image,
        binary,
        slice_idx,
        params,
        method_name="threshold_pyclesperanto",
        confidence_scale=float(max_intensity),
        filter_large_labels=False,
        use_intensity_confidence=True,
    )

_DETECTION_METHODS = detection_method_catalog(
    blob_log=_detect_cells_blob_log,
    blob_dog=_detect_cells_blob_dog,
    blob_doh=_detect_cells_blob_doh,
    watershed=_detect_cells_watershed,
    threshold=_detect_cells_threshold,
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
@artifact_outputs(MULTI_CHANNEL_ARTIFACT_OUTPUT)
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
    visualization = (
        image.copy() if isinstance(image, np.ndarray) else cle.pull(image).copy()
    )
    bright_marker = visualization.max()
    return draw_circular_cell_markers(
        visualization,
        positions,
        max_sigma,
        None,
        xp=np,
        label_value=lambda _idx: bright_marker,
    )
