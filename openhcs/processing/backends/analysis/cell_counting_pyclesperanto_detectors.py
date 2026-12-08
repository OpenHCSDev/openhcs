"""Single-channel pyclesperanto cell-detection methods."""

import gc
from collections.abc import Sequence
from dataclasses import dataclass
from typing import Any, List, Tuple

import numpy as np
import pyclesperanto as cle

from openhcs.processing.backends.analysis.cell_counting_common import (
    CellCountResult,
    CellDetectionParams,
    DetectionMethod,
    detect_cells_single_method,
    detection_method_catalog,
)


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

    def extract_detections(
        self,
        *,
        sigma: float,
        max_response: float,
    ) -> tuple[list[tuple[float, float]], list[float], list[float], list[float]]:
        positions: list[tuple[float, float]] = []
        areas: list[float] = []
        intensities: list[float] = []
        confidences: list[float] = []
        if self.centroid_x is None or len(self.centroid_x) == 0:
            return positions, areas, intensities, confidences
        if self.centroid_y is None:
            raise KeyError("centroid_y")
        for i, (x, y) in enumerate(zip(self.centroid_x, self.centroid_y)):
            positions.append((float(x), float(y)))
            area = float(self.area[i]) if i < len(self.area) else sigma**2
            intensity = (
                float(self.mean_intensity[i])
                if i < len(self.mean_intensity)
                else 1.0
            )
            areas.append(area)
            intensities.append(intensity)
            confidences.append(min(1.0, intensity / max_response))
        return positions, areas, intensities, confidences

    def extract_area_filtered_detections(
        self,
        *,
        min_cell_area: float,
        max_cell_area: float,
        confidence_scale: float,
        use_intensity_confidence: bool = False,
    ) -> tuple[list[tuple[float, float]], list[float], list[float], list[float]]:
        positions: list[tuple[float, float]] = []
        filtered_areas: list[float] = []
        intensities: list[float] = []
        confidences: list[float] = []
        if not self.label or self.centroid_x is None or self.centroid_y is None:
            return positions, filtered_areas, intensities, confidences
        for i in range(len(self.label)):
            if (
                i < len(self.centroid_x)
                and i < len(self.centroid_y)
                and i < len(self.area)
            ):
                area = float(self.area[i])
                if min_cell_area <= area <= max_cell_area:
                    positions.append((float(self.centroid_x[i]), float(self.centroid_y[i])))
                    filtered_areas.append(area)
                    intensity = (
                        float(self.mean_intensity[i])
                        if i < len(self.mean_intensity)
                        else 1.0
                    )
                    intensities.append(intensity)
                    if use_intensity_confidence:
                        confidence = (
                            intensity / confidence_scale
                            if confidence_scale > 0
                            else 1.0
                        )
                    else:
                        confidence = min(1.0, area / confidence_scale)
                    confidences.append(confidence)
        return positions, filtered_areas, intensities, confidences


def _decode_labelled_pixel_stats(stats_dict: dict[str, Any]) -> _LabelledPixelStats:
    return _LabelledPixelStats(
        label=stats_dict.get("label", ()),
        centroid_x=stats_dict.get("centroid_x"),
        centroid_y=stats_dict.get("centroid_y"),
        area=stats_dict.get("area", ()),
        mean_intensity=stats_dict.get("mean_intensity", ()),
    )


def _detect_cells_blob_log(
    image: np.ndarray, slice_idx: int, params: CellDetectionParams
) -> CellCountResult:
    """Detect cells using fast LoG-like blob detection."""
    gpu_image = image

    # Use single scale for speed - average of min and max sigma
    sigma = (params.min_sigma + params.max_sigma) / 2

    # Fast LoG approximation: Use DoG like blob_dog but with closer scales
    blurred1 = cle.gaussian_blur(gpu_image, sigma_x=sigma, sigma_y=sigma)
    blurred2 = cle.gaussian_blur(gpu_image, sigma_x=sigma * 1.6, sigma_y=sigma * 1.6)

    # Difference approximates Laplacian
    edges = cle.subtract_images(blurred1, blurred2)

    # Threshold the edge response
    max_response = cle.maximum_of_all_pixels(cle.absolute(edges))
    threshold_val = params.threshold * max_response
    thresholded = cle.greater_constant(cle.absolute(edges), scalar=threshold_val)

    # Find local maxima
    maxima = cle.detect_maxima(
        cle.absolute(edges), radius_x=int(sigma), radius_y=int(sigma)
    )

    # Combine threshold and maxima
    valid_maxima = cle.binary_and(thresholded, maxima)

    # Dilate maxima more aggressively to create proper cell-sized regions
    dilated = valid_maxima
    for _ in range(6):  # More aggressive dilation
        dilated = cle.dilate_box(dilated)

    # Label connected components
    labels = cle.connected_components_labeling(dilated)

    # Remove small and large objects
    labels = cle.remove_small_labels(labels, minimum_size=params.min_cell_area)
    labels = cle.remove_large_labels(labels, maximum_size=params.max_cell_area)

    # Get statistics
    if cle.maximum_of_all_pixels(labels) > 0:
        stats_dict = cle.statistics_of_labelled_pixels(gpu_image, labels)

        positions, areas, intensities, confidences = _decode_labelled_pixel_stats(
            stats_dict
        ).extract_detections(sigma=sigma, max_response=max_response)
    else:
        positions = []
        areas = []
        intensities = []
        confidences = []

    return CellCountResult.from_measurements(
        slice_idx,
        "blob_log_pyclesperanto",
        positions,
        areas,
        intensities,
        confidences,
        params.as_mapping(),
    )


def _detect_cells_blob_dog(
    image: np.ndarray, slice_idx: int, params: CellDetectionParams
) -> CellCountResult:
    """Detect cells using fast Difference of Gaussians blob detection."""
    gpu_image = image

    # Use only two scales for speed
    sigma1 = params.min_sigma
    sigma2 = params.max_sigma

    # Apply Gaussian blurs
    blur1 = cle.gaussian_blur(gpu_image, sigma_x=sigma1, sigma_y=sigma1)
    blur2 = cle.gaussian_blur(gpu_image, sigma_x=sigma2, sigma_y=sigma2)

    # Difference of Gaussians
    dog = cle.subtract_images(blur1, blur2)

    # Threshold the DoG response
    max_response = cle.maximum_of_all_pixels(cle.absolute(dog))
    threshold_val = params.threshold * max_response
    thresholded = cle.greater_constant(cle.absolute(dog), scalar=threshold_val)

    # Find local maxima
    maxima = cle.detect_maxima(
        cle.absolute(dog), radius_x=int(sigma1), radius_y=int(sigma1)
    )

    # Combine threshold and maxima
    valid_maxima = cle.binary_and(thresholded, maxima)

    # Dilate maxima to create regions for area calculation
    dilated = valid_maxima
    for _ in range(3):  # Moderate dilation
        dilated = cle.dilate_box(dilated)

    # Label connected components
    labels = cle.connected_components_labeling(dilated)

    # Remove small and large objects
    labels = cle.remove_small_labels(labels, minimum_size=params.min_cell_area)
    labels = cle.remove_large_labels(labels, maximum_size=params.max_cell_area)

    # Get statistics
    if cle.maximum_of_all_pixels(labels) > 0:
        stats_dict = cle.statistics_of_labelled_pixels(gpu_image, labels)
        positions, areas, intensities, confidences = _decode_labelled_pixel_stats(
            stats_dict
        ).extract_detections(sigma=sigma1, max_response=max_response)
    else:
        positions = []
        areas = []
        intensities = []
        confidences = []

    return CellCountResult.from_measurements(
        slice_idx,
        "blob_dog_pyclesperanto",
        positions,
        areas,
        intensities,
        confidences,
        params.as_mapping(),
    )


def _detect_cells_blob_doh(
    image: np.ndarray, slice_idx: int, params: CellDetectionParams
) -> CellCountResult:
    """Detect cells using Hessian-like detection with pyclesperanto."""
    # Assume image is already a pyclesperanto array
    gpu_image = image

    # Apply Gaussian blur for smoothing
    sigma = (params.min_sigma + params.max_sigma) / 2
    blurred = cle.gaussian_blur(gpu_image, sigma_x=sigma, sigma_y=sigma)

    # Apply edge detection (approximates Hessian determinant)
    edges = cle.binary_edge_detection(blurred)

    # Apply threshold to original image for valid regions
    threshold_val = params.threshold * cle.maximum_of_all_pixels(gpu_image)
    thresholded = cle.greater_constant(gpu_image, scalar=threshold_val)

    # Detect local maxima in edge response
    maxima = cle.detect_maxima_box(
        edges, radius_x=int(params.min_sigma), radius_y=int(params.min_sigma)
    )

    # Combine threshold and maxima
    combined = cle.binary_and(thresholded, maxima)

    # Dilate the maxima points to create proper regions
    dilated = cle.dilate_box(combined)

    # Label the dilated regions
    labels = cle.connected_components_labeling(dilated)

    # Remove small and large objects (same as simple baseline)
    labels = cle.remove_small_labels(labels, minimum_size=params.min_cell_area)
    labels = cle.remove_large_labels(labels, maximum_size=params.max_cell_area)

    # Get statistics - this returns a dictionary with centroids included
    stats_dict = cle.statistics_of_labelled_pixels(gpu_image, labels)
    filtered_data = _decode_labelled_pixel_stats(
        stats_dict
    ).extract_area_filtered_detections(
        min_cell_area=params.min_cell_area,
        max_cell_area=params.max_cell_area,
        confidence_scale=float(np.pi * params.max_sigma**2),
    )

    return CellCountResult.from_measurements(
        slice_idx, "blob_doh_pyclesperanto", *filtered_data, params.as_mapping()
    )


def _filter_by_area(
    positions: List[Tuple[float, float]],
    areas: List[float],
    intensities: List[float],
    confidences: List[float],
    min_area: float,
    max_area: float,
) -> Tuple[List[Tuple[float, float]], List[float], List[float], List[float]]:
    """Filter detected cells by area constraints."""
    filtered_positions = []
    filtered_areas = []
    filtered_intensities = []
    filtered_confidences = []

    for pos, area, intensity, confidence in zip(
        positions, areas, intensities, confidences
    ):
        if min_area <= area <= max_area:
            filtered_positions.append(pos)
            filtered_areas.append(area)
            filtered_intensities.append(intensity)
            filtered_confidences.append(confidence)

    return (
        filtered_positions,
        filtered_areas,
        filtered_intensities,
        filtered_confidences,
    )


def _detect_cells_watershed(
    image: np.ndarray, slice_idx: int, params: CellDetectionParams
) -> CellCountResult:
    """Detect cells using watershed segmentation with pyclesperanto."""
    # Assume image is already a pyclesperanto array
    gpu_image = image

    # Use Otsu thresholding (optimal for microscopy images)
    binary = cle.threshold_otsu(gpu_image)

    # Remove small and large objects with explicit memory cleanup
    temp_labels = cle.connected_components_labeling(binary)

    # Clean up intermediate arrays to prevent GPU OOM
    temp_labels_filtered = cle.remove_small_labels(
        temp_labels, minimum_size=params.min_cell_area
    )
    del temp_labels  # Explicit cleanup

    temp_labels = cle.remove_large_labels(
        temp_labels_filtered, maximum_size=params.max_cell_area
    )
    del temp_labels_filtered  # Explicit cleanup

    binary_filtered = cle.greater_constant(temp_labels, scalar=0)
    del binary  # Cleanup original binary
    binary = binary_filtered

    # Remove border objects if requested
    if params.remove_border_cells:
        temp_labels_border = cle.connected_components_labeling(binary)
        del temp_labels  # Cleanup previous temp_labels

        temp_labels = cle.remove_labels_on_edges(temp_labels_border)
        del temp_labels_border  # Explicit cleanup

        binary_final = cle.greater_constant(temp_labels, scalar=0)
        del binary  # Cleanup previous binary
        binary = binary_final

    # Since pyclesperanto doesn't have watershed, use connected components directly
    labels = cle.connected_components_labeling(binary)
    del binary  # Cleanup binary mask

    # Get statistics - this returns a dictionary with centroids included
    stats_dict = cle.statistics_of_labelled_pixels(gpu_image, labels)

    # Cleanup labels array after getting statistics
    del labels

    positions, filtered_areas, intensities, confidences = _decode_labelled_pixel_stats(
        stats_dict
    ).extract_area_filtered_detections(
        min_cell_area=params.min_cell_area,
        max_cell_area=params.max_cell_area,
        confidence_scale=float(params.max_cell_area),
    )

    # Force garbage collection to free GPU memory
    gc.collect()

    return CellCountResult.from_measurements(
        slice_idx,
        "watershed_pyclesperanto",
        positions,
        filtered_areas,
        intensities,
        confidences,
        params.as_mapping(),
    )


def _detect_cells_threshold(
    image: np.ndarray, slice_idx: int, params: CellDetectionParams
) -> CellCountResult:
    """Detect cells using simple thresholding and connected components with pyclesperanto."""
    # Image is already a pyclesperanto array - no conversion needed
    gpu_image = image

    # Apply threshold (all operations stay on GPU)
    max_intensity = cle.maximum_of_all_pixels(gpu_image)
    threshold_val = params.threshold * max_intensity
    binary = cle.greater_constant(gpu_image, scalar=threshold_val)

    # Remove small objects with explicit memory cleanup
    temp_labels = cle.connected_components_labeling(binary)
    temp_labels_filtered = cle.remove_small_labels(
        temp_labels, minimum_size=params.min_cell_area
    )
    del temp_labels  # Explicit cleanup

    binary_filtered = cle.greater_constant(temp_labels_filtered, scalar=0)
    del binary  # Cleanup original binary
    del temp_labels_filtered  # Cleanup filtered labels
    binary = binary_filtered

    # Remove border objects if requested with explicit cleanup
    if params.remove_border_cells:
        temp_labels = cle.connected_components_labeling(binary)
        temp_labels_no_border = cle.remove_labels_on_edges(temp_labels)
        del temp_labels  # Explicit cleanup

        binary_final = cle.greater_constant(temp_labels_no_border, scalar=0)
        del binary  # Cleanup previous binary
        del temp_labels_no_border  # Cleanup no border labels
        binary = binary_final

    # Label connected components (final labeling on GPU)
    labels = cle.connected_components_labeling(binary)
    del binary  # Cleanup binary mask

    # Get statistics (operates on GPU arrays, returns dictionary)
    stats_dict = cle.statistics_of_labelled_pixels(gpu_image, labels)
    del labels  # Cleanup labels after getting statistics

    positions, filtered_areas, intensities, confidences = _decode_labelled_pixel_stats(
        stats_dict
    ).extract_area_filtered_detections(
        min_cell_area=params.min_cell_area,
        max_cell_area=params.max_cell_area,
        confidence_scale=float(max_intensity),
        use_intensity_confidence=True,
    )

    # Force garbage collection to free GPU memory
    gc.collect()

    return CellCountResult.from_measurements(
        slice_idx,
        "threshold_pyclesperanto",
        positions,
        filtered_areas,
        intensities,
        confidences,
        params.as_mapping(),
    )


_DETECTION_METHODS = detection_method_catalog(
    blob_log=_detect_cells_blob_log,
    blob_dog=_detect_cells_blob_dog,
    blob_doh=_detect_cells_blob_doh,
    watershed=_detect_cells_watershed,
    threshold=_detect_cells_threshold,
)
