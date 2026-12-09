from __future__ import annotations

import logging
import time
from abc import abstractmethod
from collections.abc import Sequence

import numpy as np
import scipy.sparse
from arraybridge.types import MemoryType
from metaclass_registry import AutoRegisterMeta

from openhcs.core.payload.runtime_profile import RuntimeProfiler
from openhcs.core.util.numba_runtime import NUMBA_FLOAT_DTYPES
from openhcs.processing.backends.cellprofiler.intensity_family.intensity_distribution_module import RadialDistributionArrays
from openhcs.processing.backends.cellprofiler.intensity_family.intensity_distribution_requests import (
    RadialCenterDistanceFields,
    RadialCenterPropagationRequest,
    RadialDistributionMeasureRequest,
    RadialLabelGeometry,
    RadialLabelGeometryCache,
    RadialLabelGeometryCacheKey,
)
from openhcs.processing.backends.cellprofiler.intensity_family.radial_distribution_numba import (
    RadialDistributionGeometryIndex,
    _accumulate_radial_distribution_from_geometry_index_numba,
    _accumulate_radial_distribution_numba,
    _radial_distribution_arrays_from_bin_totals_numba,
    _radial_distribution_geometry_index_numba,
)
from openhcs.processing.backends.cellprofiler.measurements.shape_backend import (
    ShapeMeasurementBackendStrategy,
    shape_measurement_backend,
)
from openhcs.processing.backends.cellprofiler.segmentation.secondary_backends import (
    SecondaryPropagationBackendStrategy,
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

    def measure_from_centers(
        self,
        image: np.ndarray,
        labels: np.ndarray,
        d_to_edge: np.ndarray,
        centers_i: np.ndarray,
        centers_j: np.ndarray,
        *,
        bin_count: int,
        wants_scaled: bool,
        maximum_radius: int,
    ) -> RadialDistributionArrays:
        """Return radial-distribution arrays while computing center distances."""
        labels_array = np.asarray(labels, dtype=np.int32)
        d_to_edge_array = np.asarray(d_to_edge, dtype=np.float64)
        object_count = int(labels_array.max()) if labels_array.size else 0
        if object_count <= 0:
            return RadialDistributionArrays.empty(
                bin_count=bin_count, wants_scaled=wants_scaled
            )
        center_fields = self.center_distance_fields(labels_array, centers_i, centers_j)
        return self.measure(
            RadialDistributionMeasureRequest(
                image=image,
                labels=labels_array,
                d_to_edge=d_to_edge_array,
                d_from_center=center_fields.d_from_center,
                center_labels=center_fields.center_labels,
                centers_i=center_fields.centers_i,
                centers_j=center_fields.centers_j,
                bin_count=bin_count,
                wants_scaled=wants_scaled,
                maximum_radius=maximum_radius,
            )
        )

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
        object_count = int(labels_array.max()) if labels_array.size else 0
        if object_count <= 0:
            return RadialDistributionArrays.empty(
                bin_count=bin_count, wants_scaled=wants_scaled
            )
        geometry = self.label_geometry(labels_array)
        return self.measure_self_centered_with_geometry(
            image,
            labels_array,
            geometry,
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
        object_count = int(labels_array.max()) if labels_array.size else 0
        if object_count <= 0:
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
            (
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
        d_from_center, propagated_center_labels = RadialCenterPropagationRequest(
            object_labels=labels_array,
            center_labels=center_labels,
            centers_i=centers_i,
            centers_j=centers_j,
            propagation_backend=self.center_propagation_backend(),
        ).fields()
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
        cache_key = RadialLabelGeometryCacheKey.from_labels(labels_array)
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
        return RadialDistributionArrays.from_components(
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
        return RadialDistributionArrays.from_components(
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
