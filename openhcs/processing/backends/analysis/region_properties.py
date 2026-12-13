"""Reusable dense-label region-property backends."""

from __future__ import annotations

from abc import abstractmethod
from dataclasses import dataclass

import numpy as np
import skimage.measure
from metaclass_registry import AutoRegisterMeta

from openhcs.processing.backends.analysis.region_properties_numba import (
    _dense_label_region_properties_2d_numba,
    _label_area_rounded_perimeter_2d_numba,
    _label_orientations_2d,
)
from openhcs.processing.backends.analysis.region_properties_numba_primitives import _binary_area_perimeter_2d_numba
from openhcs.processing.backends.cellprofiler.shared._backend import (
    CellProfilerBackendStrategyMixin,
    NumbaNumpyDefaultBackend,
    NumpyNonDefaultBackend,
    SkimageBackendProvider,
)


@dataclass(frozen=True, slots=True)
class DenseLabelRegionProperties:
    """Dense per-label properties indexed by positive label order."""

    label: np.ndarray
    area: np.ndarray
    perimeter: np.ndarray
    bbox_min_y: np.ndarray
    bbox_min_x: np.ndarray
    bbox_max_y: np.ndarray
    bbox_max_x: np.ndarray
    bbox_area: np.ndarray
    centroid_y: np.ndarray
    centroid_x: np.ndarray
    equivalent_diameter: np.ndarray
    extent: np.ndarray
    major_axis_length: np.ndarray
    minor_axis_length: np.ndarray
    eccentricity: np.ndarray
    orientation: np.ndarray
    euler_number: np.ndarray
    moments: np.ndarray
    moments_central: np.ndarray
    moments_normalized: np.ndarray
    moments_hu: np.ndarray
    inertia_tensor: np.ndarray
    inertia_tensor_eigvals: np.ndarray


class LabelRegionPropertiesBackendStrategy(
    CellProfilerBackendStrategyMixin,
    metaclass=AutoRegisterMeta,
):
    """Dense label-region properties keyed by OpenHCS memory type/provider."""

    @abstractmethod
    def measure_2d(
        self,
        labels: np.ndarray,
        *,
        include_advanced: bool = False,
    ) -> DenseLabelRegionProperties:
        """Measure reusable 2-D dense-label region properties."""


class NumbaNumpyLabelRegionPropertiesBackendStrategy(
    NumbaNumpyDefaultBackend,
    LabelRegionPropertiesBackendStrategy,
):
    """Numba-accelerated NumPy dense-label region properties."""

    def prepare_backend(self) -> None:
        labels = np.array([[0, 1, 1], [0, 1, 0], [2, 2, 0]], dtype=np.int32)
        self.measure_2d(labels, include_advanced=False)
        self.measure_2d(labels, include_advanced=True)

    def measure_2d(
        self,
        labels: np.ndarray,
        *,
        include_advanced: bool = False,
    ) -> DenseLabelRegionProperties:
        label_array = np.asarray(labels, dtype=np.int32)
        if label_array.ndim != 2:
            raise NotImplementedError(
                "Numba label-region properties currently support 2-D labels."
            )
        arrays = _dense_label_region_properties_2d_numba(
            np.ascontiguousarray(label_array),
            bool(include_advanced),
        )
        return DenseLabelRegionProperties(*arrays)


class SkimageNumpyLabelRegionPropertiesBackendStrategy(
    NumpyNonDefaultBackend,
    LabelRegionPropertiesBackendStrategy,
):
    """scikit-image region-property backend for native CellProfiler parity."""

    backend_provider = SkimageBackendProvider

    def prepare_backend(self) -> None:
        # Orientation is the one Numba kernel behind the scikit-image table,
        # whose bounding-box columns are strided for several labels and
        # contiguous for one.
        labels = np.array([[0, 1, 1], [0, 1, 0], [2, 2, 0]], dtype=np.int32)
        self.measure_2d(labels, include_advanced=False)
        self.measure_2d(np.minimum(labels, 1), include_advanced=False)

    def measure_2d(
        self,
        labels: np.ndarray,
        *,
        include_advanced: bool = False,
    ) -> DenseLabelRegionProperties:
        label_array = np.asarray(labels, dtype=np.int32)
        if label_array.ndim != 2:
            raise NotImplementedError(
                "scikit-image label-region properties currently support 2-D labels."
            )
        props = skimage.measure.regionprops_table(
            label_array,
            properties=_skimage_region_properties(include_advanced),
        )
        label = np.asarray(props["label"], dtype=np.int64)
        area = np.asarray(props["area"], dtype=np.float64)
        bbox_min_y = np.asarray(props["bbox-0"], dtype=np.int64)
        bbox_min_x = np.asarray(props["bbox-1"], dtype=np.int64)
        bbox_max_y = np.asarray(props["bbox-2"], dtype=np.int64)
        bbox_max_x = np.asarray(props["bbox-3"], dtype=np.int64)
        return DenseLabelRegionProperties(
            label=label,
            area=area,
            perimeter=np.asarray(props["perimeter"], dtype=np.float64),
            bbox_min_y=bbox_min_y,
            bbox_min_x=bbox_min_x,
            bbox_max_y=bbox_max_y,
            bbox_max_x=bbox_max_x,
            bbox_area=np.asarray(props["bbox_area"], dtype=np.float64),
            centroid_y=np.asarray(props["centroid-0"], dtype=np.float64),
            centroid_x=np.asarray(props["centroid-1"], dtype=np.float64),
            equivalent_diameter=np.asarray(
                props["equivalent_diameter"], dtype=np.float64
            ),
            extent=np.asarray(props["extent"], dtype=np.float64),
            major_axis_length=np.asarray(props["major_axis_length"], dtype=np.float64),
            minor_axis_length=np.asarray(props["minor_axis_length"], dtype=np.float64),
            eccentricity=np.asarray(props["eccentricity"], dtype=np.float64),
            orientation=_label_orientations_2d(
                np.ascontiguousarray(label_array),
                label,
                bbox_min_y,
                bbox_min_x,
                bbox_max_y,
                bbox_max_x,
                area,
            ),
            euler_number=np.asarray(props["euler_number"], dtype=np.int64),
            moments=_regionprops_matrix(props, "moments", 4, 4, include_advanced),
            moments_central=_regionprops_matrix(
                props, "moments_central", 4, 4, include_advanced
            ),
            moments_normalized=_regionprops_matrix(
                props, "moments_normalized", 4, 4, include_advanced
            ),
            moments_hu=_regionprops_vector(props, "moments_hu", 7, include_advanced),
            inertia_tensor=_regionprops_matrix(
                props, "inertia_tensor", 2, 2, include_advanced
            ),
            inertia_tensor_eigvals=_regionprops_vector(
                props, "inertia_tensor_eigvals", 2, include_advanced
            ),
        )


def _skimage_region_properties(include_advanced: bool) -> tuple[str, ...]:
    properties = (
        "label",
        "area",
        "perimeter",
        "bbox",
        "bbox_area",
        "centroid",
        "equivalent_diameter",
        "extent",
        "major_axis_length",
        "minor_axis_length",
        "eccentricity",
        "euler_number",
    )
    if not include_advanced:
        return properties
    return (
        *properties,
        "moments",
        "moments_central",
        "moments_normalized",
        "moments_hu",
        "inertia_tensor",
        "inertia_tensor_eigvals",
    )


def _regionprops_matrix(
    props: dict[str, np.ndarray],
    name: str,
    rows: int,
    columns: int,
    include_advanced: bool,
) -> np.ndarray:
    count = len(props["label"])
    values = np.zeros((count, rows, columns), dtype=np.float64)
    if not include_advanced:
        return values
    for row in range(rows):
        for column in range(columns):
            values[:, row, column] = np.asarray(
                props[f"{name}-{row}-{column}"], dtype=np.float64
            )
    return values


def _regionprops_vector(
    props: dict[str, np.ndarray],
    name: str,
    length: int,
    include_advanced: bool,
) -> np.ndarray:
    count = len(props["label"])
    values = np.zeros((count, length), dtype=np.float64)
    if not include_advanced:
        return values
    for index in range(length):
        values[:, index] = np.asarray(props[f"{name}-{index}"], dtype=np.float64)
    return values


def binary_area_and_perimeter_2d(mask: np.ndarray) -> tuple[float, float]:
    """Return skimage-compatible foreground area and Crookes perimeter."""
    mask_array = np.asarray(mask, dtype=np.bool_)
    if mask_array.ndim != 2:
        raise NotImplementedError(
            "Numba binary area/perimeter currently supports 2-D masks."
        )
    area, perimeter = _binary_area_perimeter_2d_numba(np.ascontiguousarray(mask_array))
    return float(area), float(perimeter)


def label_area_and_rounded_perimeter_2d(labels: np.ndarray) -> tuple[float, float]:
    """Return summed label area and CellProfiler-style rounded per-label perimeter."""
    labels_array = np.asarray(labels, dtype=np.int32)
    if labels_array.ndim != 2:
        raise NotImplementedError(
            "Numba label area/perimeter currently supports 2-D labels."
        )
    area, perimeter = _label_area_rounded_perimeter_2d_numba(
        np.ascontiguousarray(labels_array)
    )
    return float(area), float(perimeter)


__all__ = [
    "binary_area_and_perimeter_2d",
    "DenseLabelRegionProperties",
    "label_area_and_rounded_perimeter_2d",
    "LabelRegionPropertiesBackendStrategy",
    "NumbaNumpyLabelRegionPropertiesBackendStrategy",
    "SkimageNumpyLabelRegionPropertiesBackendStrategy",
]
