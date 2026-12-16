"""Single-channel pyclesperanto cell-detection methods."""

import gc
from collections.abc import Sequence
from dataclasses import dataclass
from typing import Any

import numpy as np
import pyclesperanto as cle

from openhcs.processing.backends.analysis.cell_counting_common import (
    CellCountResult,
    CellDetectionParams,
    DetectionMethod,
    detect_cells_single_method,
    detection_method_catalog,
)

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
    edges = cle.subtract_images(blurred1, blurred2)
    abs_edges = cle.absolute(edges)
    max_response = cle.maximum_of_all_pixels(abs_edges)
    thresholded = cle.greater_constant(abs_edges, scalar=params.threshold * max_response)
    maxima = cle.detect_maxima(abs_edges, radius_x=int(sigma1), radius_y=int(sigma1))
    dilated = cle.binary_and(thresholded, maxima)
    for _ in range(dilation_steps):
        dilated = cle.dilate_box(dilated)
    labels = cle.connected_components_labeling(dilated)
    labels = cle.remove_small_labels(labels, minimum_size=params.min_cell_area)
    labels = cle.remove_large_labels(labels, maximum_size=params.max_cell_area)

    if cle.maximum_of_all_pixels(labels) > 0:
        stats_dict = cle.statistics_of_labelled_pixels(gpu_image, labels)
        positions, areas, intensities, confidences = _decode_labelled_pixel_stats(
            stats_dict
        ).extract_detections(sigma=sigma1, max_response=max_response)
    else:
        positions, areas, intensities, confidences = [], [], [], []

    return CellCountResult.from_measurements(
        slice_idx,
        method_name,
        positions,
        areas,
        intensities,
        confidences,
        params.as_mapping(),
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
    temp_labels = cle.connected_components_labeling(binary)
    temp_labels_filtered = cle.remove_small_labels(
        temp_labels, minimum_size=params.min_cell_area
    )
    del temp_labels
    if filter_large_labels:
        temp_labels_large = cle.remove_large_labels(
            temp_labels_filtered, maximum_size=params.max_cell_area
        )
        del temp_labels_filtered
        temp_labels_filtered = temp_labels_large
    binary = cle.greater_constant(temp_labels_filtered, scalar=0)
    del temp_labels_filtered

    if params.remove_border_cells:
        temp_labels_border = cle.connected_components_labeling(binary)
        temp_labels_no_border = cle.remove_labels_on_edges(temp_labels_border)
        del temp_labels_border
        binary = cle.greater_constant(temp_labels_no_border, scalar=0)
        del temp_labels_no_border

    labels = cle.connected_components_labeling(binary)
    del binary
    stats_dict = cle.statistics_of_labelled_pixels(gpu_image, labels)
    del labels

    positions, filtered_areas, intensities, confidences = _decode_labelled_pixel_stats(
        stats_dict
    ).extract_area_filtered_detections(
        min_cell_area=params.min_cell_area,
        max_cell_area=params.max_cell_area,
        confidence_scale=confidence_scale,
        use_intensity_confidence=use_intensity_confidence,
    )
    gc.collect()
    return CellCountResult.from_measurements(
        slice_idx,
        method_name,
        positions,
        filtered_areas,
        intensities,
        confidences,
        params.as_mapping(),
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
