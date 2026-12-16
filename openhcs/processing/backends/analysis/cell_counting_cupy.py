"""
CuPy-based cell counting and multi-channel colocalization analysis for OpenHCS.

This module provides comprehensive cell counting capabilities using CuPy and CuCIM,
supporting both single-channel and multi-channel analysis with various detection
methods and colocalization metrics.
"""

from __future__ import annotations

import logging
from typing import Any

from arraybridge.types import MemoryType
from arraypipe.memory import cupy as cupy_func
from arraypipe.util.import_utils import optional_import_placeholder
from skimage.segmentation import watershed as skimage_watershed

from openhcs.processing.backends.analysis.cell_counting_common import (
    CellCountResult,
    CellDetectionParams,
    DetectionMethod,
    SkimageLikeCellCountingBackend,
    build_region_detections,
    draw_circular_cell_markers,
)

logger = logging.getLogger(__name__)

cp = optional_import_placeholder("cupy")
cupyx_scipy = optional_import_placeholder("cupyx.scipy")
cucim_feature = optional_import_placeholder("cucim.skimage.feature")
cucim_filters = optional_import_placeholder("cucim.skimage.filters")
cucim_segmentation = optional_import_placeholder("cucim.skimage.segmentation")
cucim_morphology = optional_import_placeholder("cucim.skimage.morphology")
cucim_measure = optional_import_placeholder("cucim.skimage.measure")


def _watershed_with_cpu_partition(image: Any, markers: Any, *, mask: Any) -> Any:
    """Run watershed through the CPU fallback and restore the CuPy device."""
    device = MemoryType.CUPY.library.device_of(image)
    labels = skimage_watershed(
        MemoryType.CUPY.library.to_numpy(image),
        MemoryType.CUPY.library.to_numpy(markers),
        mask=MemoryType.CUPY.library.to_numpy(mask),
    )
    return MemoryType.CUPY.library.from_numpy(labels, device)


class CupyCellCountingBackend(SkimageLikeCellCountingBackend):
    """CuPy / CuCIM GPU cell counting backend."""

    xp = cp
    blob_log = staticmethod(cucim_feature.blob_log)
    blob_dog = staticmethod(cucim_feature.blob_dog)
    blob_doh = staticmethod(cucim_feature.blob_doh)
    gaussian = staticmethod(cucim_filters.gaussian)
    median = staticmethod(cucim_filters.median)
    disk = staticmethod(cucim_morphology.disk)
    remove_small_objects = staticmethod(cucim_morphology.remove_small_objects)
    clear_border = staticmethod(cucim_segmentation.clear_border)
    label = staticmethod(cucim_measure.label)
    threshold_otsu = staticmethod(cucim_filters.threshold_otsu)
    threshold_li = staticmethod(cucim_filters.threshold_li)

    def finalize_region_detections(
        self,
        labels: Any,
        image: Any,
        slice_idx: int,
        method: DetectionMethod,
        params: CellDetectionParams,
        *,
        use_intensity_confidence: bool,
    ) -> CellCountResult:
        regions = cucim_measure.regionprops(labels, intensity_image=image)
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

    def detect_watershed(
        self,
        image: Any,
        slice_idx: int,
        params: CellDetectionParams,
    ) -> CellCountResult:
        """Detect cells using watershed segmentation."""
        binary = self.watershed_binary_mask(image, params)
        distance = cupyx_scipy.ndimage.distance_transform_edt(binary)
        local_maxima = cucim_feature.peak_local_max(
            distance,
            min_distance=params.watershed_min_distance,
            footprint=cp.ones(
                (params.watershed_footprint_size, params.watershed_footprint_size)
            ),
        )
        local_maxima_mask = cp.zeros_like(distance, dtype=bool)
        if len(local_maxima) > 0:
            local_maxima_mask[local_maxima[:, 0], local_maxima[:, 1]] = True
        markers = cucim_measure.label(local_maxima_mask.astype(cp.uint8))
        labels = _watershed_with_cpu_partition(-distance, markers, mask=binary)
        return self.finalize_region_detections(
            labels,
            image,
            slice_idx,
            DetectionMethod.WATERSHED,
            params,
            use_intensity_confidence=False,
        )

    def create_segmentation_visualization(
        self,
        image: Any,
        positions: list[tuple[float, float]],
        max_sigma: float,
        cell_areas: list[float] | None = None,
        binary_mask: Any = None,
    ) -> Any:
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


_BACKEND = CupyCellCountingBackend()

count_cells_single_channel = _BACKEND.build_optional_mask_single_channel_counter(
    module_name=__name__,
)
count_cells_multi_channel = _BACKEND.build_multi_channel_counter(
    module_name=__name__,
    memory_decorator=cupy_func,
)
