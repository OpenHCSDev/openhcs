"""
GPU-accelerated cell counting and multi-channel colocalization analysis for OpenHCS.

This module provides comprehensive cell counting capabilities using pyclesperanto,
supporting both single-channel and multi-channel analysis with various detection
methods and colocalization metrics.
"""

from __future__ import annotations

from collections.abc import Mapping, Sequence
import numpy as np
from arraybridge.types import Array

import gc
import logging
from collections.abc import Callable, Sequence
from dataclasses import dataclass
import numpy as np
import pyclesperanto as cle
from arraypipe.memory import pyclesperanto as pyclesperanto_func

from openhcs.processing.backends.analysis.cell_counting_common import (
    CellCountingBackend,
    CellCountResult,
    CellDetectionParams,
    draw_circular_cell_markers,
)

logger = logging.getLogger(__name__)

REQUIRED_DISTRIBUTIONS = ("pyclesperanto",)


@dataclass(frozen=True)
class _LabelledPixelStats:
    label: Sequence[int] = ()
    centroid_x: Sequence[float] | None = None
    centroid_y: Sequence[float] | None = None
    area: Sequence[float] = ()
    mean_intensity: Sequence[float] = ()

    @classmethod
    def from_dict(cls, stats_dict: Mapping[str, Sequence[int]]) -> _LabelledPixelStats:
        return cls(
            label=stats_dict.get("label", ()),
            centroid_x=stats_dict.get("centroid_x"),
            centroid_y=stats_dict.get("centroid_y"),
            area=stats_dict.get("area", ()),
            mean_intensity=stats_dict.get("mean_intensity", ()),
        )

    def _area_filtered_count(self) -> int:
        if self.centroid_x is None or self.centroid_y is None:
            return 0
        if not self.label:
            return 0
        return min(
            len(self.label), len(self.centroid_x), len(self.centroid_y), len(self.area)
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
        count = self._area_filtered_count()
        if count == 0:
            return [], [], [], []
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


class PyclesperantoCellCountingBackend(CellCountingBackend):
    """pyclesperanto OpenCL GPU cell counting backend."""

    def normalize_slice(self, slice_img: np.ndarray) -> np.ndarray:
        return slice_img

    def preprocess_image(
        self, image: np.ndarray, gaussian_sigma: float, median_disk_size: int
    ) -> np.ndarray:
        gpu_image = image
        if gaussian_sigma > 0:
            gpu_image = cle.gaussian_blur(
                gpu_image, sigma_x=gaussian_sigma, sigma_y=gaussian_sigma
            )
        if median_disk_size > 0:
            gpu_image = cle.median_box(
                gpu_image, radius_x=median_disk_size, radius_y=median_disk_size
            )
        return gpu_image

    def _detect_dog_blob(
        self,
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
        thresholded = cle.greater_constant(
            abs_edges, scalar=params.threshold * max_response
        )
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

    def _finalize_binary_detections(
        self,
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

    def detect_blob_log(
        self, image: np.ndarray, slice_idx: int, params: CellDetectionParams
    ) -> CellCountResult:
        sigma = (params.min_sigma + params.max_sigma) / 2
        return self._detect_dog_blob(
            image,
            slice_idx,
            params,
            sigma1=sigma,
            sigma2=sigma * 1.6,
            dilation_steps=6,
            method_name="blob_log_pyclesperanto",
        )

    def detect_blob_dog(
        self, image: np.ndarray, slice_idx: int, params: CellDetectionParams
    ) -> CellCountResult:
        return self._detect_dog_blob(
            image,
            slice_idx,
            params,
            sigma1=params.min_sigma,
            sigma2=params.max_sigma,
            dilation_steps=3,
            method_name="blob_dog_pyclesperanto",
        )

    def detect_blob_doh(
        self, image: np.ndarray, slice_idx: int, params: CellDetectionParams
    ) -> CellCountResult:
        sigma = (params.min_sigma + params.max_sigma) / 2
        edges = cle.binary_edge_detection(
            cle.gaussian_blur(image, sigma_x=sigma, sigma_y=sigma)
        )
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

    def detect_watershed(
        self, image: np.ndarray, slice_idx: int, params: CellDetectionParams
    ) -> CellCountResult:
        binary = cle.threshold_otsu(image)
        return self._finalize_binary_detections(
            image,
            binary,
            slice_idx,
            params,
            method_name="watershed_pyclesperanto",
            confidence_scale=float(params.max_cell_area),
            filter_large_labels=True,
            use_intensity_confidence=False,
        )

    def detect_threshold(
        self, image: np.ndarray, slice_idx: int, params: CellDetectionParams
    ) -> CellCountResult:
        max_intensity = cle.maximum_of_all_pixels(image)
        binary = cle.greater_constant(image, scalar=params.threshold * max_intensity)
        return self._finalize_binary_detections(
            image,
            binary,
            slice_idx,
            params,
            method_name="threshold_pyclesperanto",
            confidence_scale=float(max_intensity),
            filter_large_labels=False,
            use_intensity_confidence=True,
        )

    def create_segmentation_visualization(
        self,
        image: np.ndarray,
        positions: list[tuple[float, float]],
        max_sigma: float,
        cell_areas: list[float] | None = None,
        binary_mask: np.ndarray | None = None,
    ) -> np.ndarray:
        del cell_areas, binary_mask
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


_BACKEND = PyclesperantoCellCountingBackend()

count_cells_single_channel = _BACKEND.build_optional_mask_single_channel_counter(
    module_name=__name__,
)
count_cells_multi_channel = _BACKEND.build_multi_channel_counter(
    module_name=__name__,
    memory_decorator=pyclesperanto_func,
)
