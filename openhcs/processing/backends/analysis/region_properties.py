"""Reusable dense-label region-property backends."""

from __future__ import annotations

from abc import abstractmethod
from dataclasses import dataclass

import numpy as np
import skimage.measure
from metaclass_registry import AutoRegisterMeta

from openhcs.processing.backends.analysis.region_properties_numba_primitives import (
    _label_border_pixels_4,
    _label_euler_number_2d,
    _label_perimeter_from_border_pixels_2d,
    _label_second_central_moments_2d,
    _orientation_from_second_central_moments_2d,
)
from openhcs.processing.backends.analysis.region_properties_numba_primitives import _binary_area_perimeter_2d_numba
from openhcs.processing.backends.cellprofiler.shared._backend import (
    CellProfilerBackendStrategyMixin,
    NumbaNumpyDefaultBackend,
    NumpyNonDefaultBackend,
    SkimageBackendProvider,
)


def _dense_label_region_properties_2d_numba(
    labels: np.ndarray,
    include_advanced: bool,
):
    height, width = labels.shape
    max_label = 0
    for row in range(height):
        for col in range(width):
            label_id = int(labels[row, col])
            if label_id > max_label:
                max_label = label_id

    area_dense = np.zeros(max_label + 1, dtype=np.float64)
    sum_y = np.zeros(max_label + 1, dtype=np.float64)
    sum_x = np.zeros(max_label + 1, dtype=np.float64)
    min_y = np.full(max_label + 1, height, dtype=np.int64)
    min_x = np.full(max_label + 1, width, dtype=np.int64)
    max_y = np.zeros(max_label + 1, dtype=np.int64)
    max_x = np.zeros(max_label + 1, dtype=np.int64)

    for row in range(height):
        for col in range(width):
            label_id = int(labels[row, col])
            if label_id <= 0:
                continue
            area_dense[label_id] += 1.0
            sum_y[label_id] += row
            sum_x[label_id] += col
            if row < min_y[label_id]:
                min_y[label_id] = row
            if col < min_x[label_id]:
                min_x[label_id] = col
            if row + 1 > max_y[label_id]:
                max_y[label_id] = row + 1
            if col + 1 > max_x[label_id]:
                max_x[label_id] = col + 1

    border_labels = _label_border_pixels_4(labels)

    object_count = 0
    for label_id in range(1, max_label + 1):
        if area_dense[label_id] > 0.0:
            object_count += 1

    label = np.empty(object_count, dtype=np.int32)
    area = np.empty(object_count, dtype=np.float64)
    perimeter = np.empty(object_count, dtype=np.float64)
    bbox_min_y = np.empty(object_count, dtype=np.int64)
    bbox_min_x = np.empty(object_count, dtype=np.int64)
    bbox_max_y = np.empty(object_count, dtype=np.int64)
    bbox_max_x = np.empty(object_count, dtype=np.int64)
    bbox_area = np.empty(object_count, dtype=np.float64)
    centroid_y = np.empty(object_count, dtype=np.float64)
    centroid_x = np.empty(object_count, dtype=np.float64)
    equivalent_diameter = np.empty(object_count, dtype=np.float64)
    extent = np.empty(object_count, dtype=np.float64)
    major_axis_length = np.empty(object_count, dtype=np.float64)
    minor_axis_length = np.empty(object_count, dtype=np.float64)
    eccentricity = np.empty(object_count, dtype=np.float64)
    orientation = np.empty(object_count, dtype=np.float64)
    euler_number = np.empty(object_count, dtype=np.int64)
    moments = np.zeros((object_count, 4, 4), dtype=np.float64)
    moments_central = np.zeros((object_count, 4, 4), dtype=np.float64)
    moments_normalized = np.full((object_count, 4, 4), np.nan, dtype=np.float64)
    moments_hu = np.zeros((object_count, 7), dtype=np.float64)
    inertia_tensor = np.zeros((object_count, 2, 2), dtype=np.float64)
    inertia_tensor_eigvals = np.zeros((object_count, 2), dtype=np.float64)
    dense_to_index = np.full(max_label + 1, -1, dtype=np.int64)

    index = 0
    for label_id in range(1, max_label + 1):
        count = area_dense[label_id]
        if count <= 0.0:
            continue
        dense_to_index[label_id] = index
        label[index] = label_id
        area[index] = count
        bbox_min_y[index] = min_y[label_id]
        bbox_min_x[index] = min_x[label_id]
        bbox_max_y[index] = max_y[label_id]
        bbox_max_x[index] = max_x[label_id]
        box_area = (max_y[label_id] - min_y[label_id]) * (
            max_x[label_id] - min_x[label_id]
        )
        bbox_area[index] = float(box_area)
        centroid_y[index] = sum_y[label_id] / count
        centroid_x[index] = sum_x[label_id] / count
        equivalent_diameter[index] = np.sqrt(4.0 * count / np.pi)
        extent[index] = count / float(box_area) if box_area > 0 else 0.0
        index += 1

    for row in range(height):
        for col in range(width):
            label_id = int(labels[row, col])
            if label_id <= 0:
                continue
            index = dense_to_index[label_id]
            local_y = float(row - bbox_min_y[index])
            local_x = float(col - bbox_min_x[index])
            if include_advanced:
                centered_y = float(row) - centroid_y[index]
                centered_x = float(col) - centroid_x[index]
                powers_y = np.empty(4, dtype=np.float64)
                powers_x = np.empty(4, dtype=np.float64)
                powers_cy = np.empty(4, dtype=np.float64)
                powers_cx = np.empty(4, dtype=np.float64)
                powers_y[0] = 1.0
                powers_x[0] = 1.0
                powers_cy[0] = 1.0
                powers_cx[0] = 1.0
                for power in range(1, 4):
                    powers_y[power] = powers_y[power - 1] * local_y
                    powers_x[power] = powers_x[power - 1] * local_x
                    powers_cy[power] = powers_cy[power - 1] * centered_y
                    powers_cx[power] = powers_cx[power - 1] * centered_x
                for p in range(4):
                    for q in range(4):
                        moments[index, p, q] += powers_y[p] * powers_x[q]
                        if p + q != 2:
                            moments_central[index, p, q] += powers_cy[p] * powers_cx[q]
            else:
                moments_central[index, 0, 0] += 1.0

    for index in range(object_count):
        m00 = area[index] if not include_advanced else moments_central[index, 0, 0]
        moments_central[index, 0, 0] = m00
        if m00 <= 0.0:
            continue
        orientation_mu20, orientation_mu02, orientation_mu11 = (
            _label_second_central_moments_2d(
                labels,
                label[index],
                bbox_min_y[index],
                bbox_min_x[index],
                bbox_max_y[index],
                bbox_max_x[index],
                m00,
            )
        )
        moments_central[index, 2, 0] = orientation_mu20
        moments_central[index, 0, 2] = orientation_mu02
        moments_central[index, 1, 1] = orientation_mu11
        if include_advanced:
            for p in range(4):
                for q in range(4):
                    if p + q >= 2:
                        moments_normalized[index, p, q] = moments_central[
                            index, p, q
                        ] / (m00 ** (1.0 + (p + q) / 2.0))
        nu20 = moments_normalized[index, 2, 0]
        nu02 = moments_normalized[index, 0, 2]
        nu11 = moments_normalized[index, 1, 1]
        nu30 = moments_normalized[index, 3, 0]
        nu12 = moments_normalized[index, 1, 2]
        nu21 = moments_normalized[index, 2, 1]
        nu03 = moments_normalized[index, 0, 3]
        if include_advanced:
            moments_hu[index, 0] = nu20 + nu02
            moments_hu[index, 1] = (nu20 - nu02) ** 2 + 4.0 * nu11**2
            moments_hu[index, 2] = (nu30 - 3.0 * nu12) ** 2 + (3.0 * nu21 - nu03) ** 2
            moments_hu[index, 3] = (nu30 + nu12) ** 2 + (nu21 + nu03) ** 2
            moments_hu[index, 4] = (nu30 - 3.0 * nu12) * (nu30 + nu12) * (
                (nu30 + nu12) ** 2 - 3.0 * (nu21 + nu03) ** 2
            ) + (3.0 * nu21 - nu03) * (nu21 + nu03) * (
                3.0 * (nu30 + nu12) ** 2 - (nu21 + nu03) ** 2
            )
            moments_hu[index, 5] = (nu20 - nu02) * (
                (nu30 + nu12) ** 2 - (nu21 + nu03) ** 2
            ) + 4.0 * nu11 * (nu30 + nu12) * (nu21 + nu03)
            moments_hu[index, 6] = (3.0 * nu21 - nu03) * (nu30 + nu12) * (
                (nu30 + nu12) ** 2 - 3.0 * (nu21 + nu03) ** 2
            ) - (nu30 - 3.0 * nu12) * (nu21 + nu03) * (
                3.0 * (nu30 + nu12) ** 2 - (nu21 + nu03) ** 2
            )

        mu20 = moments_central[index, 2, 0] / m00
        mu02 = moments_central[index, 0, 2] / m00
        mu11 = moments_central[index, 1, 1] / m00
        inertia_diagonal_sum = mu20 + mu02
        inertia_tensor[index, 0, 0] = inertia_diagonal_sum - mu20
        inertia_tensor[index, 0, 1] = -mu11
        inertia_tensor[index, 1, 0] = -mu11
        inertia_tensor[index, 1, 1] = inertia_diagonal_sum - mu02
        trace_half = 0.5 * (inertia_tensor[index, 0, 0] + inertia_tensor[index, 1, 1])
        diagonal_delta = inertia_tensor[index, 1, 1] - inertia_tensor[index, 0, 0]
        delta = np.sqrt(0.25 * diagonal_delta**2 + mu11**2)
        eig0 = trace_half + delta
        eig1 = trace_half - delta
        if eig0 < eig1:
            tmp = eig0
            eig0 = eig1
            eig1 = tmp
        inertia_tensor_eigvals[index, 0] = eig0
        inertia_tensor_eigvals[index, 1] = eig1
        major_axis_length[index] = 4.0 * np.sqrt(max(eig0, 0.0))
        minor_axis_length[index] = 4.0 * np.sqrt(max(eig1, 0.0))
        eccentricity[index] = (
            np.sqrt(max(0.0, 1.0 - eig1 / eig0)) if eig0 > 0.0 else 0.0
        )
        orientation[index] = _orientation_from_second_central_moments_2d(
            orientation_mu20,
            orientation_mu02,
            orientation_mu11,
            m00,
        )
        perimeter[index] = _label_perimeter_from_border_pixels_2d(
            border_labels,
            label[index],
            bbox_min_y[index],
            bbox_min_x[index],
            bbox_max_y[index],
            bbox_max_x[index],
        )
        euler_number[index] = _label_euler_number_2d(
            labels,
            label[index],
            bbox_min_y[index],
            bbox_min_x[index],
            bbox_max_y[index],
            bbox_max_x[index],
        )

    return (
        label,
        area,
        perimeter,
        bbox_min_y,
        bbox_min_x,
        bbox_max_y,
        bbox_max_x,
        bbox_area,
        centroid_y,
        centroid_x,
        equivalent_diameter,
        extent,
        major_axis_length,
        minor_axis_length,
        eccentricity,
        orientation,
        euler_number,
        moments,
        moments_central,
        moments_normalized,
        moments_hu,
        inertia_tensor,
        inertia_tensor_eigvals,
    )

def _label_orientations_2d(
    labels: np.ndarray,
    label_ids: np.ndarray,
    bbox_min_y: np.ndarray,
    bbox_min_x: np.ndarray,
    bbox_max_y: np.ndarray,
    bbox_max_x: np.ndarray,
    areas: np.ndarray,
) -> np.ndarray:
    """Return canonical orientations for an exact dense-label domain."""
    orientations = np.empty(len(label_ids), dtype=np.float64)
    for index in range(len(label_ids)):
        m00 = float(areas[index])
        mu20, mu02, mu11 = _label_second_central_moments_2d(
            labels,
            int(label_ids[index]),
            int(bbox_min_y[index]),
            int(bbox_min_x[index]),
            int(bbox_max_y[index]),
            int(bbox_max_x[index]),
            m00,
        )
        orientations[index] = _orientation_from_second_central_moments_2d(
            mu20,
            mu02,
            mu11,
            m00,
        )
    return orientations

def _label_area_rounded_perimeter_2d_numba(
    labels: np.ndarray,
) -> tuple[float, float]:
    height, width = labels.shape
    max_label = 0
    for row in range(height):
        for col in range(width):
            label_id = int(labels[row, col])
            if label_id > max_label:
                max_label = label_id
    if max_label <= 0:
        return 0.0, 0.0

    area_dense = np.zeros(max_label + 1, dtype=np.float64)
    min_y = np.full(max_label + 1, height, dtype=np.int64)
    min_x = np.full(max_label + 1, width, dtype=np.int64)
    max_y = np.zeros(max_label + 1, dtype=np.int64)
    max_x = np.zeros(max_label + 1, dtype=np.int64)
    for row in range(height):
        for col in range(width):
            label_id = int(labels[row, col])
            if label_id <= 0:
                continue
            area_dense[label_id] += 1.0
            if row < min_y[label_id]:
                min_y[label_id] = row
            if col < min_x[label_id]:
                min_x[label_id] = col
            if row + 1 > max_y[label_id]:
                max_y[label_id] = row + 1
            if col + 1 > max_x[label_id]:
                max_x[label_id] = col + 1

    area = 0.0
    perimeter = 0.0
    border_labels = _label_border_pixels_4(labels)
    for label_id in range(1, max_label + 1):
        if area_dense[label_id] <= 0.0:
            continue
        area += area_dense[label_id]
        perimeter += np.round(
            _label_perimeter_from_border_pixels_2d(
                border_labels,
                label_id,
                int(min_y[label_id]),
                int(min_x[label_id]),
                int(max_y[label_id]),
                int(max_x[label_id]),
            )
        )
    return area, perimeter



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
