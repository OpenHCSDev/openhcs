from __future__ import annotations

import logging
import time
from abc import abstractmethod
from collections.abc import Sequence

import numpy as np
import scipy.sparse
from arraybridge.types import MemoryType
from arraypipe.payload.runtime_profile import RuntimeProfiler
from arraypipe.payload.numba_runtime import NUMBA_FLOAT_DTYPES
from metaclass_registry import AutoRegisterMeta

from openhcs.processing.backends.cellprofiler.intensity_family.intensity_distribution_module import RadialDistributionArrays
from metaclass_registry.caches import ProcessLocalBoundedCache
from openhcs.processing.backends.cellprofiler.intensity_family.intensity_distribution_module import BinCountWantsScaledMixin
from openhcs.processing.backends.cellprofiler.segmentation.secondary_backends import SecondaryPropagationBackendStrategy
from openhcs.processing.backends.cellprofiler.shared._backend import ArrayContentIdentity
from openhcs.processing.backends.cellprofiler.shared.field_mixins import ImageLabelsFieldsMixin
from openhcs.processing.backends.cellprofiler.measurements.shape_backend import (
    ShapeMeasurementBackendStrategy,
    shape_measurement_backend,
)
from openhcs.processing.backends.cellprofiler.segmentation.secondary_backends import (
    secondary_propagation_backend,
)
from openhcs.processing.backends.cellprofiler.shared._backend import (
    DEFAULT_CELLPROFILER_BACKEND_SELECTION,
    BackendProviderInput,
    CellProfilerBackendProvider,
    CellProfilerBackendStrategyMixin,
    NativeNumpyBackend,
    NumbaNumpyDefaultBackend,
)
from dataclasses import dataclass
from arraypipe.payload.numba_runtime import njit


@dataclass(frozen=True)
class RadialDistributionGeometryIndex:
    """Per-label radial bin/wedge index reusable across intensity images."""

    pixel_rows: np.ndarray
    pixel_cols: np.ndarray
    object_indices: np.ndarray
    bin_indices: np.ndarray
    radial_indices: np.ndarray
    number_at_distance: np.ndarray
    radial_counts: np.ndarray
    object_count: int
    bin_count: int
    n_bins: int

@njit(cache=True)
def _numpy_divide_scalar(numerator: float, denominator: float) -> float:
    if denominator != 0.0:
        return numerator / denominator
    if numerator == 0.0:
        return np.nan
    if numerator > 0.0:
        return np.inf
    return -np.inf

@njit(cache=True)
def _radial_distribution_geometry_index_numba(
    labels: np.ndarray,
    d_to_edge: np.ndarray,
    d_from_center: np.ndarray,
    center_labels: np.ndarray,
    centers_i: np.ndarray,
    centers_j: np.ndarray,
    bin_count: int,
    wants_scaled: bool,
    maximum_radius: int,
    object_count: int,
) -> tuple[
    np.ndarray,
    np.ndarray,
    np.ndarray,
    np.ndarray,
    np.ndarray,
    np.ndarray,
    np.ndarray,
    int,
    int,
    int,
]:
    height, width = labels.shape
    n_bins = bin_count if wants_scaled else bin_count + 1
    valid_count = 0
    number_at_distance = np.zeros((object_count, bin_count + 1), dtype=np.float64)
    radial_counts = np.zeros((n_bins, object_count, 8), dtype=np.float64)
    for y in range(height):
        for x in range(width):
            label_id = labels[y, x]
            if label_id <= 0 or label_id > object_count or center_labels[y, x] <= 0:
                continue
            if wants_scaled:
                denominator = d_from_center[y, x] + d_to_edge[y, x] + 0.001
                normalized_distance = d_from_center[y, x] / denominator
            else:
                normalized_distance = d_from_center[y, x] / maximum_radius
            bin_index = int(normalized_distance * bin_count)
            if bin_index > bin_count:
                bin_index = bin_count
            if bin_index < 0:
                bin_index = 0
            object_index = label_id - 1
            number_at_distance[object_index, bin_index] += 1.0
            if bin_index < n_bins:
                center_index = center_labels[y, x] - 1
                center_i = centers_i[center_index]
                center_j = centers_j[center_index]
                imask = 1 if y > center_i else 0
                jmask = 1 if x > center_j else 0
                absmask = 1 if abs(y - center_i) > abs(x - center_j) else 0
                radial_index = imask + jmask * 2 + absmask * 4
                radial_counts[bin_index, object_index, radial_index] += 1.0
            valid_count += 1
    pixel_rows = np.empty(valid_count, dtype=np.int64)
    pixel_cols = np.empty(valid_count, dtype=np.int64)
    object_indices = np.empty(valid_count, dtype=np.int64)
    bin_indices = np.empty(valid_count, dtype=np.int64)
    radial_indices = np.empty(valid_count, dtype=np.int64)
    out_index = 0
    for y in range(height):
        for x in range(width):
            label_id = labels[y, x]
            if label_id <= 0 or label_id > object_count or center_labels[y, x] <= 0:
                continue
            if wants_scaled:
                denominator = d_from_center[y, x] + d_to_edge[y, x] + 0.001
                normalized_distance = d_from_center[y, x] / denominator
            else:
                normalized_distance = d_from_center[y, x] / maximum_radius
            bin_index = int(normalized_distance * bin_count)
            if bin_index > bin_count:
                bin_index = bin_count
            if bin_index < 0:
                bin_index = 0
            radial_index = -1
            if bin_index < n_bins:
                center_index = center_labels[y, x] - 1
                center_i = centers_i[center_index]
                center_j = centers_j[center_index]
                imask = 1 if y > center_i else 0
                jmask = 1 if x > center_j else 0
                absmask = 1 if abs(y - center_i) > abs(x - center_j) else 0
                radial_index = imask + jmask * 2 + absmask * 4
            pixel_rows[out_index] = y
            pixel_cols[out_index] = x
            object_indices[out_index] = label_id - 1
            bin_indices[out_index] = bin_index
            radial_indices[out_index] = radial_index
            out_index += 1
    return (
        pixel_rows,
        pixel_cols,
        object_indices,
        bin_indices,
        radial_indices,
        number_at_distance,
        radial_counts,
        object_count,
        bin_count,
        n_bins,
    )

@njit(cache=True)
def _accumulate_radial_distribution_from_geometry_index_numba(
    image: np.ndarray,
    pixel_rows: np.ndarray,
    pixel_cols: np.ndarray,
    object_indices: np.ndarray,
    bin_indices: np.ndarray,
    radial_indices: np.ndarray,
    number_at_distance: np.ndarray,
    radial_counts: np.ndarray,
    object_count: int,
    bin_count: int,
    n_bins: int,
) -> tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
    histogram = np.zeros((object_count, bin_count + 1), dtype=image.dtype)
    radial_values = np.zeros((n_bins, object_count, 8), dtype=image.dtype)
    for pixel_index in range(pixel_rows.size):
        object_index = object_indices[pixel_index]
        bin_index = bin_indices[pixel_index]
        pixel_value = image[pixel_rows[pixel_index], pixel_cols[pixel_index]]
        histogram[object_index, bin_index] += pixel_value
        radial_index = radial_indices[pixel_index]
        if radial_index >= 0:
            radial_values[bin_index, object_index, radial_index] += pixel_value
    return histogram, number_at_distance, radial_values, radial_counts

@njit(cache=True)
def _accumulate_radial_distribution_numba(
    image: np.ndarray,
    labels: np.ndarray,
    d_to_edge: np.ndarray,
    d_from_center: np.ndarray,
    center_labels: np.ndarray,
    centers_i: np.ndarray,
    centers_j: np.ndarray,
    bin_count: int,
    wants_scaled: bool,
    maximum_radius: int,
    object_count: int,
) -> tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
    height, width = labels.shape
    histogram = np.zeros((object_count, bin_count + 1), dtype=image.dtype)
    number_at_distance = np.zeros((object_count, bin_count + 1), dtype=np.float64)
    n_bins = bin_count if wants_scaled else bin_count + 1
    radial_values = np.zeros((n_bins, object_count, 8), dtype=image.dtype)
    radial_counts = np.zeros((n_bins, object_count, 8), dtype=np.float64)
    for y in range(height):
        for x in range(width):
            label_id = labels[y, x]
            if label_id <= 0 or label_id > object_count or center_labels[y, x] <= 0:
                continue
            object_index = label_id - 1
            if wants_scaled:
                denominator = d_from_center[y, x] + d_to_edge[y, x] + 0.001
                normalized_distance = d_from_center[y, x] / denominator
            else:
                normalized_distance = d_from_center[y, x] / maximum_radius
            bin_index = int(normalized_distance * bin_count)
            if bin_index > bin_count:
                bin_index = bin_count
            if bin_index < 0:
                bin_index = 0
            pixel_value = image[y, x]
            histogram[object_index, bin_index] += pixel_value
            number_at_distance[object_index, bin_index] += 1.0
            if bin_index < n_bins:
                center_index = center_labels[y, x] - 1
                center_i = centers_i[center_index]
                center_j = centers_j[center_index]
                imask = 1 if y > center_i else 0
                jmask = 1 if x > center_j else 0
                absmask = 1 if abs(y - center_i) > abs(x - center_j) else 0
                radial_index = imask + jmask * 2 + absmask * 4
                radial_values[bin_index, object_index, radial_index] += pixel_value
                radial_counts[bin_index, object_index, radial_index] += 1.0
    return histogram, number_at_distance, radial_values, radial_counts

@njit(cache=True)
def _radial_distribution_arrays_from_bin_totals_numba(
    histogram: np.ndarray,
    number_at_distance: np.ndarray,
    radial_values: np.ndarray,
    radial_counts: np.ndarray,
) -> tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
    object_count, distance_bins = histogram.shape
    n_bins = radial_values.shape[0]
    # Fractions are real-valued measurements even for integer input images.
    fraction_at_distance = np.zeros(histogram.shape, dtype=np.float64)
    mean_pixel_fraction = np.zeros(histogram.shape, dtype=np.float64)
    object_has_pixels = np.zeros(object_count, dtype=np.bool_)
    intensity_sums = np.sum(histogram, axis=1)
    eps = np.finfo(np.float64).eps
    for object_index in range(object_count):
        pixel_count = 0.0
        for bin_index in range(distance_bins):
            pixel_count += number_at_distance[object_index, bin_index]
        object_has_pixels[object_index] = pixel_count > 0.0
        for bin_index in range(distance_bins):
            fraction = _numpy_divide_scalar(
                histogram[object_index, bin_index], intensity_sums[object_index]
            )
            fraction_at_distance[object_index, bin_index] = fraction
            pixel_fraction = _numpy_divide_scalar(
                number_at_distance[object_index, bin_index], pixel_count
            )
            mean_pixel_fraction[object_index, bin_index] = fraction / (
                pixel_fraction + eps
            )
    radial_cv_by_bin = np.zeros((n_bins, object_count), dtype=np.float64)
    for bin_index in range(n_bins):
        for object_index in range(object_count):
            populated_wedges = 0
            wedge_sum = 0.0
            for radial_index in range(8):
                count = radial_counts[bin_index, object_index, radial_index]
                if count > 0.0:
                    populated_wedges += 1
                    wedge_sum += (
                        radial_values[bin_index, object_index, radial_index] / count
                    )
            if populated_wedges == 0:
                continue
            mean = wedge_sum / populated_wedges
            squared_deviations = 0.0
            for radial_index in range(8):
                count = radial_counts[bin_index, object_index, radial_index]
                if count > 0.0:
                    deviation = (
                        radial_values[bin_index, object_index, radial_index] / count
                        - mean
                    )
                    squared_deviations += deviation * deviation
            cv = _numpy_divide_scalar(
                np.sqrt(squared_deviations / populated_wedges), mean
            )
            # Native masked-array division fills undefined coefficients with zero.
            if np.isfinite(cv):
                radial_cv_by_bin[bin_index, object_index] = cv
    return (
        fraction_at_distance,
        mean_pixel_fraction,
        radial_cv_by_bin,
        object_has_pixels,
    )



@dataclass
class RadialLabelGeometryCache(
    ProcessLocalBoundedCache[
        "RadialLabelGeometryCacheKey", "RadialLabelGeometry"
    ]
):
    """Process-local numerical geometry with shared bounded storage."""

    max_entries: int = 16

@dataclass(frozen=True, kw_only=True)
class CenterLabelsCentersIMixin:
    """Shared center_labels, centers_i, centers_j declarations."""

    center_labels: np.ndarray
    centers_i: np.ndarray
    centers_j: np.ndarray

@dataclass(frozen=True, kw_only=True)
class RadialCenterDistanceFields(CenterLabelsCentersIMixin):
    """CellProfiler center-propagation fields for radial measurements."""

    d_from_center: np.ndarray

def propagate_radial_center_fields(
    object_labels: np.ndarray,
    *,
    center_labels: np.ndarray,
    centers_i: np.ndarray,
    centers_j: np.ndarray,
    propagation_backend: SecondaryPropagationBackendStrategy,
) -> tuple[np.ndarray, np.ndarray]:
    """Use exact octile paths where unobstructed; propagate obstructed labels."""
    labels = np.ascontiguousarray(object_labels, dtype=np.int32)
    (
        d_from_center,
        propagated_center_labels,
        obstructed,
        min_rows,
        min_columns,
        max_rows,
        max_columns,
    ) = _radial_unobstructed_center_fields(
        labels,
        np.asarray(centers_i, dtype=np.float64),
        np.asarray(centers_j, dtype=np.float64),
    )
    seed_labels = np.asarray(center_labels, dtype=np.int32)
    for label in np.flatnonzero(obstructed):
        if min_rows[label] > max_rows[label]:
            continue
        row_start, row_stop = int(min_rows[label]), int(max_rows[label]) + 1
        column_start, column_stop = (
            int(min_columns[label]),
            int(max_columns[label]) + 1,
        )
        local_labels = labels[row_start:row_stop, column_start:column_stop]
        mask = np.ascontiguousarray(local_labels == label)
        local_seeds = np.where(
            mask,
            seed_labels[row_start:row_stop, column_start:column_stop],
            0,
        ).astype(np.int32, copy=False)
        propagated_labels, propagated_distances = (
            propagation_backend.propagate_zero_image_result(local_seeds, mask, 1)
        )
        local_distances = d_from_center[
            row_start:row_stop, column_start:column_stop
        ]
        local_propagated = propagated_center_labels[
            row_start:row_stop, column_start:column_stop
        ]
        local_distances[mask] = propagated_distances[mask]
        local_propagated[mask] = propagated_labels[mask]
    return (d_from_center, propagated_center_labels)

@njit(cache=True)
def _radial_unobstructed_center_fields(
    labels: np.ndarray,
    centers_i: np.ndarray,
    centers_j: np.ndarray,
) -> tuple[
    np.ndarray,
    np.ndarray,
    np.ndarray,
    np.ndarray,
    np.ndarray,
    np.ndarray,
    np.ndarray,
]:
    """Find labels with an octile shortest path from every pixel to its seed."""
    height, width = labels.shape
    object_count = centers_i.size
    distances = np.zeros((height, width), dtype=np.float64)
    propagated = np.zeros((height, width), dtype=np.int32)
    obstructed = np.zeros(object_count + 1, dtype=np.bool_)
    min_rows = np.full(object_count + 1, height, dtype=np.int32)
    min_columns = np.full(object_count + 1, width, dtype=np.int32)
    max_rows = np.zeros(object_count + 1, dtype=np.int32)
    max_columns = np.zeros(object_count + 1, dtype=np.int32)
    diagonal_extra = np.sqrt(2.0) - 1.0
    for row in range(height):
        for column in range(width):
            label = labels[row, column]
            if label <= 0 or label > object_count:
                continue
            if row < min_rows[label]:
                min_rows[label] = row
            if column < min_columns[label]:
                min_columns[label] = column
            if row > max_rows[label]:
                max_rows[label] = row
            if column > max_columns[label]:
                max_columns[label] = column
            if not np.isfinite(centers_i[label - 1]) or not np.isfinite(
                centers_j[label - 1]
            ):
                obstructed[label] = True
                continue
            center_row = int(centers_i[label - 1])
            center_column = int(centers_j[label - 1])
            if (
                not (0 <= center_row < height)
                or not (0 <= center_column < width)
                or labels[center_row, center_column] != label
            ):
                obstructed[label] = True
                continue
            row_delta = center_row - row
            column_delta = center_column - column
            row_distance = abs(row_delta)
            column_distance = abs(column_delta)
            row_step = 1 if row_delta > 0 else -1 if row_delta < 0 else 0
            column_step = 1 if column_delta > 0 else -1 if column_delta < 0 else 0
            has_predecessor = row_distance == 0 and column_distance == 0
            if (
                row_distance > 0
                and column_distance > 0
                and labels[row + row_step, column + column_step] == label
            ):
                has_predecessor = True
            if (
                row_distance > column_distance
                and labels[row + row_step, column] == label
            ):
                has_predecessor = True
            if (
                column_distance > row_distance
                and labels[row, column + column_step] == label
            ):
                has_predecessor = True
            if not has_predecessor:
                obstructed[label] = True
            if row_distance > column_distance:
                distances[row, column] = row_distance + diagonal_extra * column_distance
            else:
                distances[row, column] = column_distance + diagonal_extra * row_distance
            propagated[row, column] = label
    return (
        distances,
        propagated,
        obstructed,
        min_rows,
        min_columns,
        max_rows,
        max_columns,
    )

@dataclass(frozen=True)
class RadialLabelGeometryCacheKey(ArrayContentIdentity):
    """Content identity for radial geometry derived only from object labels."""

@dataclass(frozen=True)
class RadialLabelGeometry:
    """Label-only radial geometry shared by all intensity images for a label plane."""

    d_to_edge: np.ndarray
    center_fields: RadialCenterDistanceFields

@dataclass(frozen=True, kw_only=True)
class RadialDistributionMeasureRequest(
    ImageLabelsFieldsMixin,
    BinCountWantsScaledMixin,
    CenterLabelsCentersIMixin,
):
    """Complete per-plane radial-distribution measurement request."""

    d_to_edge: np.ndarray
    d_from_center: np.ndarray

    @classmethod
    def from_geometry(
        cls,
        image: np.ndarray,
        labels: np.ndarray,
        geometry: RadialLabelGeometry,
        *,
        bin_count: int,
        wants_scaled: bool,
        maximum_radius: int,
    ) -> RadialDistributionMeasureRequest:
        """Project a measurement request from the shared label geometry."""
        return cls(
            image=image,
            labels=labels,
            d_to_edge=geometry.d_to_edge,
            d_from_center=geometry.center_fields.d_from_center,
            center_labels=geometry.center_fields.center_labels,
            centers_i=geometry.center_fields.centers_i,
            centers_j=geometry.center_fields.centers_j,
            bin_count=bin_count,
            wants_scaled=wants_scaled,
            maximum_radius=maximum_radius,
        )

    def arrays(
        self,
    ) -> tuple[
        np.ndarray,
        np.ndarray,
        np.ndarray,
        np.ndarray,
        np.ndarray,
        np.ndarray,
        np.ndarray,
    ]:
        """Return validated dense arrays for radial backend execution."""
        image_array = np.ascontiguousarray(self.image)
        labels_array = np.ascontiguousarray(self.labels, dtype=np.int32)
        d_to_edge_array = np.ascontiguousarray(self.d_to_edge, dtype=np.float64)
        d_from_center_array = np.ascontiguousarray(self.d_from_center, dtype=np.float64)
        center_labels_array = np.ascontiguousarray(self.center_labels, dtype=np.int32)
        centers_i_array = np.ascontiguousarray(self.centers_i, dtype=np.float64)
        centers_j_array = np.ascontiguousarray(self.centers_j, dtype=np.float64)
        if image_array.ndim != 2 or labels_array.ndim != 2:
            raise NotImplementedError(
                f"CellProfiler radial intensity distribution currently supports 2-D NumPy planes, got image {image_array.shape!r} and labels {labels_array.shape!r}."
            )
        if labels_array.shape != image_array.shape:
            raise ValueError(
                f"Radial distribution labels must match the image shape; got labels {labels_array.shape!r} for image {image_array.shape!r}."
            )
        if any(
            array.shape != image_array.shape
            for array in (d_to_edge_array, d_from_center_array, center_labels_array)
        ):
            raise ValueError("Radial distribution geometry must match the image shape.")
        if centers_i_array.ndim != 1 or centers_i_array.shape != centers_j_array.shape:
            raise ValueError(
                "Radial distribution center coordinates must be equal-length vectors."
            )
        if int(center_labels_array.max(initial=0)) > centers_i_array.size:
            raise ValueError(
                "Radial distribution center labels exceed the declared center coordinates."
            )
        if self.bin_count <= 0:
            raise ValueError(f"bin_count must be positive, got {self.bin_count!r}.")
        return (
            image_array,
            labels_array,
            d_to_edge_array,
            d_from_center_array,
            center_labels_array,
            centers_i_array,
            centers_j_array,
        )


logger = logging.getLogger(__name__)


runtime_profiler = RuntimeProfiler(logger)


class RadialDistributionBackendStrategy(
    CellProfilerBackendStrategyMixin,
    metaclass=AutoRegisterMeta,
):
    """Radial-distribution operations keyed by OpenHCS memory type/provider."""

    center_propagation_backend_provider = CellProfilerBackendProvider.NUMBA
    shape_geometry_backend_provider: BackendProviderInput = (
        DEFAULT_CELLPROFILER_BACKEND_SELECTION
    )

    def center_propagation_backend(self) -> SecondaryPropagationBackendStrategy:
        """Return the propagation backend used for center-distance geometry."""
        return secondary_propagation_backend(
            backend_provider=self.center_propagation_backend_provider
        )

    def shape_geometry_backend(self) -> ShapeMeasurementBackendStrategy:
        """Return the shape backend used for label-only radial geometry."""
        return shape_measurement_backend(
            backend_provider=self.shape_geometry_backend_provider
        )

    @abstractmethod
    def measure(
        self, request: RadialDistributionMeasureRequest
    ) -> RadialDistributionArrays:
        """Return radial-distribution arrays for a normalized request."""

    def measure_self_centered(
        self,
        image: np.ndarray,
        labels: np.ndarray,
        *,
        bin_count: int,
        wants_scaled: bool,
        maximum_radius: int,
    ) -> RadialDistributionArrays:
        """Return radial-distribution arrays using each object's own center."""
        labels_array = np.asarray(labels, dtype=np.int32)
        if not labels_array.size or int(labels_array.max()) <= 0:
            return RadialDistributionArrays.empty(
                bin_count=bin_count, wants_scaled=wants_scaled
            )
        return self.measure_self_centered_with_geometry(
            image,
            labels_array,
            self.label_geometry(labels_array),
            bin_count=bin_count,
            wants_scaled=wants_scaled,
            maximum_radius=maximum_radius,
        )

    def measure_self_centered_with_geometry(
        self,
        image: np.ndarray,
        labels: np.ndarray,
        geometry: RadialLabelGeometry,
        *,
        bin_count: int,
        wants_scaled: bool,
        maximum_radius: int,
    ) -> RadialDistributionArrays:
        """Return radial-distribution arrays using precomputed label geometry."""
        labels_array = np.asarray(labels, dtype=np.int32)
        if not labels_array.size or int(labels_array.max()) <= 0:
            return RadialDistributionArrays.empty(
                bin_count=bin_count, wants_scaled=wants_scaled
            )
        return self.measure(
            RadialDistributionMeasureRequest.from_geometry(
                image,
                labels_array,
                geometry,
                bin_count=bin_count,
                wants_scaled=wants_scaled,
                maximum_radius=maximum_radius,
            )
        )

    def measure_batch_self_centered_with_geometry(
        self,
        images: Sequence[np.ndarray],
        labels: np.ndarray,
        geometry: RadialLabelGeometry,
        *,
        bin_count: int,
        wants_scaled: bool,
        maximum_radius: int,
    ) -> tuple[RadialDistributionArrays, ...]:
        """Return radial arrays for same-label images using shared geometry."""
        return tuple(
            self.measure_self_centered_with_geometry(
                image,
                labels,
                geometry,
                bin_count=bin_count,
                wants_scaled=wants_scaled,
                maximum_radius=maximum_radius,
            )
            for image in images
        )

    def center_distance_fields(
        self, labels: np.ndarray, centers_i: np.ndarray, centers_j: np.ndarray
    ) -> RadialCenterDistanceFields:
        """Return CP-compatible propagated center labels and distances."""
        labels_array = np.asarray(labels, dtype=np.int32)
        object_count = int(labels_array.max()) if labels_array.size else 0
        object_labels = np.arange(1, object_count + 1, dtype=np.int32)
        center_labels = np.zeros(labels_array.shape, dtype=int)
        centers_i_int = np.asarray(centers_i, dtype=int)
        centers_j_int = np.asarray(centers_j, dtype=int)
        valid_center_bounds = (
            (centers_i_int >= 0)
            & (centers_i_int < labels_array.shape[0])
            & (centers_j_int >= 0)
            & (centers_j_int < labels_array.shape[1])
        )
        sampled_center_labels = np.zeros(object_count, dtype=np.int32)
        sampled_center_labels[valid_center_bounds] = labels_array[
            centers_i_int[valid_center_bounds], centers_j_int[valid_center_bounds]
        ]
        valid_centers = valid_center_bounds & (sampled_center_labels == object_labels)
        if np.any(valid_centers):
            center_labels[
                centers_i_int[valid_centers], centers_j_int[valid_centers]
            ] = labels_array[centers_i_int[valid_centers], centers_j_int[valid_centers]]
        phase_started_at = time.perf_counter()
        d_from_center, propagated_center_labels = propagate_radial_center_fields(
            labels_array,
            center_labels=center_labels,
            centers_i=centers_i,
            centers_j=centers_j,
            propagation_backend=self.center_propagation_backend(),
        )
        runtime_profiler.log(
            "idist_center_propagate",
            time.perf_counter() - phase_started_at,
            objects=object_count,
        )
        return RadialCenterDistanceFields(
            d_from_center=d_from_center,
            center_labels=propagated_center_labels,
            centers_i=np.asarray(centers_i, dtype=np.float64),
            centers_j=np.asarray(centers_j, dtype=np.float64),
        )

    def label_geometry(self, labels: np.ndarray) -> RadialLabelGeometry:
        """Return CP-compatible radial geometry derived only from object labels."""
        labels_array = np.ascontiguousarray(labels, dtype=np.int32)
        cache_key = RadialLabelGeometryCacheKey.from_array(labels_array, dtype=np.int32)
        cached = RadialLabelGeometryCache.process_cache().cached_value(cache_key)
        if cached is not None:
            runtime_profiler.log(
                "idist_label_geometry_cache_hit",
                0.0,
                objects=int(labels_array.max()) if labels_array.size else 0,
            )
            return cached
        object_count = int(labels_array.max()) if labels_array.size else 0
        shape_backend = self.shape_geometry_backend()
        phase_started_at = time.perf_counter()
        d_to_edge = shape_backend.distance_to_edge(labels_array)
        runtime_profiler.log(
            "idist_distance_to_edge",
            time.perf_counter() - phase_started_at,
            objects=object_count,
        )
        phase_started_at = time.perf_counter()
        centers_i, centers_j = shape_backend.maximum_position_of_labels(
            d_to_edge, labels_array, np.arange(1, object_count + 1, dtype=np.int32)
        )
        runtime_profiler.log(
            "idist_maximum_position",
            time.perf_counter() - phase_started_at,
            objects=object_count,
        )
        geometry = RadialLabelGeometry(
            d_to_edge=d_to_edge,
            center_fields=self.center_distance_fields(
                labels_array, centers_i, centers_j
            ),
        )
        RadialLabelGeometryCache.process_cache().store_value(cache_key, geometry)
        return geometry


class NativeNumpyRadialDistributionBackendStrategy(NativeNumpyBackend, RadialDistributionBackendStrategy):
    """CellProfiler-native NumPy radial-distribution backend."""
    def measure(
        self, request: RadialDistributionMeasureRequest
    ) -> RadialDistributionArrays:
        (
            image_array,
            labels_array,
            d_to_edge_array,
            d_from_center_array,
            center_labels_array,
            centers_i_array,
            centers_j_array,
        ) = request.arrays()
        object_count = int(labels_array.max()) if labels_array.size else 0
        n_bins = (
            int(request.bin_count)
            if request.wants_scaled
            else int(request.bin_count) + 1
        )
        if object_count <= 0:
            return RadialDistributionArrays.empty(
                bin_count=request.bin_count, wants_scaled=request.wants_scaled
            )
        good_mask = center_labels_array > 0
        normalized_distance = np.zeros(labels_array.shape, dtype=float)
        if request.wants_scaled:
            total_distance = d_from_center_array + d_to_edge_array
            normalized_distance[good_mask] = d_from_center_array[good_mask] / (
                total_distance[good_mask] + 0.001
            )
        else:
            normalized_distance[good_mask] = (
                d_from_center_array[good_mask] / request.maximum_radius
            )
        good_labels = labels_array[good_mask]
        bin_indexes = (normalized_distance * int(request.bin_count)).astype(int)
        bin_indexes[bin_indexes > int(request.bin_count)] = int(request.bin_count)
        labels_and_bins = (good_labels - 1, bin_indexes[good_mask])
        histogram = scipy.sparse.coo_matrix(
            (image_array[good_mask], labels_and_bins),
            (object_count, int(request.bin_count) + 1),
        ).toarray()
        sum_by_object = np.sum(histogram, 1)
        fraction_at_distance = (
            histogram / np.dstack([sum_by_object] * (int(request.bin_count) + 1))[0]
        )
        ngood_pixels = int(np.sum(good_mask))
        number_at_distance = scipy.sparse.coo_matrix(
            (np.ones(ngood_pixels), labels_and_bins),
            (object_count, int(request.bin_count) + 1),
        ).toarray()
        sum_by_object = np.sum(number_at_distance, 1)
        fraction_at_bin = (
            number_at_distance
            / np.dstack([sum_by_object] * (int(request.bin_count) + 1))[0]
        )
        mean_pixel_fraction = fraction_at_distance / (
            fraction_at_bin + np.finfo(float).eps
        )
        object_has_pixels = sum_by_object > 0
        radial_cv_by_bin = np.zeros((n_bins, object_count), dtype=float)
        row_index, column_index = np.mgrid[
            0 : labels_array.shape[0], 0 : labels_array.shape[1]
        ]
        i_center = np.zeros(labels_array.shape, dtype=float)
        j_center = np.zeros(labels_array.shape, dtype=float)
        i_center[good_mask] = centers_i_array[center_labels_array[good_mask] - 1]
        j_center[good_mask] = centers_j_array[center_labels_array[good_mask] - 1]
        imask = row_index[good_mask] > i_center[good_mask]
        jmask = column_index[good_mask] > j_center[good_mask]
        absmask = np.abs(row_index[good_mask] - i_center[good_mask]) > np.abs(
            column_index[good_mask] - j_center[good_mask]
        )
        radial_index = (
            imask.astype(int) + jmask.astype(int) * 2 + absmask.astype(int) * 4
        )
        for bin_index in range(n_bins):
            bin_mask = good_mask & (bin_indexes == bin_index)
            bin_pixels = int(np.sum(bin_mask))
            bin_labels = labels_array[bin_mask]
            bin_radial_index = radial_index[bin_indexes[good_mask] == bin_index]
            labels_and_radii = (bin_labels - 1, bin_radial_index)
            radial_values = scipy.sparse.coo_matrix(
                (image_array[bin_mask], labels_and_radii), (object_count, 8)
            ).toarray()
            pixel_count = scipy.sparse.coo_matrix(
                (np.ones(bin_pixels), labels_and_radii), (object_count, 8)
            ).toarray()
            mask = pixel_count == 0
            radial_means = np.ma.masked_array(radial_values / pixel_count, mask)
            radial_cv = np.std(radial_means, 1) / np.mean(radial_means, 1)
            radial_cv[np.sum(~mask, 1) == 0] = 0
            radial_cv_by_bin[bin_index] = np.asarray(radial_cv.filled(0), dtype=float)
        return RadialDistributionArrays(
            fraction_at_distance=fraction_at_distance,
            mean_pixel_fraction=mean_pixel_fraction,
            radial_cv_by_bin=radial_cv_by_bin,
            object_has_pixels=object_has_pixels,
            n_bins=n_bins,
        )


class NumbaNumpyRadialDistributionBackendStrategy(NumbaNumpyDefaultBackend, RadialDistributionBackendStrategy):
    """Numba-accelerated NumPy radial-distribution backend."""
    def prepare_backend(self) -> None:
        labels = np.zeros((8, 8), dtype=np.int32)
        labels[2:6, 2:6] = 1
        geometry = self.label_geometry(labels)
        for dtype in NUMBA_FLOAT_DTYPES:
            image = np.zeros(labels.shape, dtype=dtype)
            self.measure_self_centered_with_geometry(
                image,
                labels,
                geometry,
                bin_count=4,
                wants_scaled=True,
                maximum_radius=100,
            )
            self.measure_batch_self_centered_with_geometry(
                (image, image),
                labels,
                geometry,
                bin_count=4,
                wants_scaled=True,
                maximum_radius=100,
            )

    def arrays_from_bin_totals(
        self,
        histogram: np.ndarray,
        number_at_distance: np.ndarray,
        radial_values: np.ndarray,
        radial_counts: np.ndarray,
    ) -> RadialDistributionArrays:
        """Normalize scalar and batched accumulations through one kernel."""
        (
            fraction_at_distance,
            mean_pixel_fraction,
            radial_cv_by_bin,
            object_has_pixels,
        ) = _radial_distribution_arrays_from_bin_totals_numba(
            histogram, number_at_distance, radial_values, radial_counts
        )
        return RadialDistributionArrays(
            fraction_at_distance=fraction_at_distance,
            mean_pixel_fraction=mean_pixel_fraction,
            radial_cv_by_bin=radial_cv_by_bin,
            object_has_pixels=object_has_pixels,
            n_bins=radial_values.shape[0],
        )

    def measure(
        self, request: RadialDistributionMeasureRequest
    ) -> RadialDistributionArrays:
        (
            image_array,
            labels_array,
            d_to_edge_array,
            d_from_center_array,
            center_labels_array,
            centers_i_array,
            centers_j_array,
        ) = request.arrays()
        object_count = int(labels_array.max()) if labels_array.size else 0
        if object_count <= 0:
            return RadialDistributionArrays.empty(
                bin_count=request.bin_count, wants_scaled=request.wants_scaled
            )
        return self.arrays_from_bin_totals(
            *_accumulate_radial_distribution_numba(
                image_array,
                labels_array,
                d_to_edge_array,
                d_from_center_array,
                center_labels_array,
                centers_i_array,
                centers_j_array,
                int(request.bin_count),
                bool(request.wants_scaled),
                int(request.maximum_radius),
                object_count,
            )
        )

    def measure_batch_self_centered_with_geometry(
        self,
        images: Sequence[np.ndarray],
        labels: np.ndarray,
        geometry: RadialLabelGeometry,
        *,
        bin_count: int,
        wants_scaled: bool,
        maximum_radius: int,
    ) -> tuple[RadialDistributionArrays, ...]:
        """Reuse radial bin/wedge geometry across same-label image planes."""
        labels_array = np.ascontiguousarray(labels, dtype=np.int32)
        object_count = int(labels_array.max()) if labels_array.size else 0
        if object_count <= 0:
            empty = RadialDistributionArrays.empty(
                bin_count=bin_count, wants_scaled=wants_scaled
            )
            return tuple((empty for _image in images))
        components = tuple(
            RadialDistributionMeasureRequest.from_geometry(
                image,
                labels_array,
                geometry,
                bin_count=bin_count,
                wants_scaled=wants_scaled,
                maximum_radius=maximum_radius,
            ).arrays()
            for image in images
        )
        if not components:
            return ()
        (
            _image,
            labels_array,
            d_to_edge,
            d_from_center,
            center_labels,
            centers_i,
            centers_j,
        ) = components[0]
        index = RadialDistributionGeometryIndex(
            *_radial_distribution_geometry_index_numba(
                labels_array,
                d_to_edge,
                d_from_center,
                center_labels,
                centers_i,
                centers_j,
                int(bin_count),
                bool(wants_scaled),
                int(maximum_radius),
                object_count,
            )
        )
        return tuple(
            self.arrays_from_bin_totals(
                *_accumulate_radial_distribution_from_geometry_index_numba(
                    image,
                    index.pixel_rows,
                    index.pixel_cols,
                    index.object_indices,
                    index.bin_indices,
                    index.radial_indices,
                    index.number_at_distance,
                    index.radial_counts,
                    index.object_count,
                    index.bin_count,
                    index.n_bins,
                )
            )
            for image, *_geometry_arrays in components
        )


def radial_distribution_backend(
    *, backend_provider: BackendProviderInput = DEFAULT_CELLPROFILER_BACKEND_SELECTION
) -> RadialDistributionBackendStrategy:
    """Return the selected radial-distribution backend."""
    return RadialDistributionBackendStrategy.for_memory_type(
        MemoryType.NUMPY, backend_provider=backend_provider
    )
