"""Intensity-distribution backends for CellProfiler-compatible processing."""

from __future__ import annotations
from openhcs.core.callable.object_label_execution_modes import SliceAlignedLabels
from openhcs.processing.backends.cellprofiler.intensity_family.intensity_distribution_module import (
    BinCountWantsScaledMixin,
    CenterChoice,
    IntensityDistributionHeatmapGroup,
    IntensityDistributionHeatmapRuntimeOutput,
    MeasureObjectIntensityDistributionModule,
    ObjectIntensityDistributionMeasurementColumnarRows,
    RadialDistributionArrays,
    ZernikeMode,
    _IntensityDistributionHeatmapOutputsRuntimeParameter,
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
from openhcs.utils.numba_runtime import NUMBA_FLOAT_DTYPES
from openhcs.core.payload.field_spec import FieldSpec

from metaclass_registry.caches import ProcessLocalBoundedCache

from abc import abstractmethod
from collections.abc import Sequence
from dataclasses import dataclass
import logging
import time
from types import MappingProxyType

from metaclass_registry import AutoRegisterMeta
from openhcs.processing.backends.cellprofiler.measurements.zernike import IntensityZernikeMeasurementRowsRequest
from openhcs.processing.backends.cellprofiler.segmentation.secondary import (
    SecondaryPropagationBackendStrategy,
    secondary_propagation_backend,
)
from openhcs.processing.backends.cellprofiler.shared._backend import (
    DEFAULT_CELLPROFILER_BACKEND_SELECTION,
    ArrayContentIdentity,
    BackendProviderInput,
    CellProfilerBackendProvider,
    CellProfilerBackendStrategyMixin,
    NativeNumpyBackend,
    NumbaNumpyDefaultBackend,
)
from openhcs.utils.numba_runtime import njit
import numpy as np
import scipy.sparse

from arraybridge.types import MemoryType
from openhcs.core.payload.aligned_image_payload import (
    AlignedImageStack,
    pack_aligned_image_outputs,
)
from openhcs.core.measurements.measurement_row_materialization import MeasurementProjectedColumnarRows
from openhcs.core.memory.decorators import numpy
from openhcs.core.pipeline.function_contracts import (object_label_input_execution_mode, runtime_bound_parameters, special_inputs)
from openhcs.core.payload.runtime_array_values import RuntimeArrayData
from openhcs.core.callable.runtime_batch_contracts import SliceIndexRuntimeParameter
from openhcs.core.payload.runtime_image_values import (
    ImagePayloadMetadata,
    project_image_mask_to_data_domain,
)
from openhcs.core.object_labels.runtime_object_labels import (
    ObjectLabelPayload,
    ObjectLabelValue,
    ObjectLabelVariantData,
    object_label_dense_array,
)
from openhcs.core.payload.runtime_tabular_values import MeasurementObjectRowIdentity
from openhcs.core.object_labels.runtime_object_label_domains import (
    ObjectLabelDomain,
    dense_object_label_id_domain,
)
from openhcs.core.payload.runtime_tabular_values import ColumnarRows
from openhcs.core.callable.processing_contracts import (
    Pure2DContract,
)
from openhcs.core.payload.runtime_profile import RuntimeProfiler
from openhcs.core.axes.axis_declarations import ColourAxis
from openhcs.core.payload.payload_axes import ColourSampleAxisSpec
from openhcs.core.payload.runtime_image_values import ImagePayload


logger = logging.getLogger(__name__)
runtime_profiler = RuntimeProfiler(logger)


@dataclass
class RadialLabelGeometryCache(
    ProcessLocalBoundedCache[
        "RadialLabelGeometryCacheKey", "RadialLabelGeometry"
    ]
):
    """Process-local numerical geometry with shared bounded storage."""

    max_entries: int = 16


@dataclass(frozen=True)
class IntensityDistributionProfiler:
    """Bound profiler for object intensity-distribution measurement phases."""

    function_name: str

    def record(self, label: str, started_at: float, **fields: object) -> None:
        runtime_profiler.log(
            label,
            time.perf_counter() - started_at,
            function=self.function_name,
            **fields,
        )

    def record_rows(self, label: str, started_at: float, row_count: int) -> None:
        self.record(label, started_at, rows=row_count)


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


@dataclass(frozen=True, kw_only=True)
class RadialCenterPropagationRequest(CenterLabelsCentersIMixin):
    """Nearest-center propagation for radial intensity-distribution geometry."""

    object_labels: np.ndarray
    propagation_backend: SecondaryPropagationBackendStrategy

    def fields(self) -> tuple[np.ndarray, np.ndarray]:
        """Use exact octile paths where unobstructed; propagate obstructed labels."""
        labels = np.ascontiguousarray(self.object_labels, dtype=np.int32)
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
            np.asarray(self.centers_i, dtype=np.float64),
            np.asarray(self.centers_j, dtype=np.float64),
        )
        seed_labels = np.asarray(self.center_labels, dtype=np.int32)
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
            propagation = self.propagation_backend.propagate_zero_image_result(
                local_seeds, mask, 1
            )
            local_distances = d_from_center[
                row_start:row_stop, column_start:column_stop
            ]
            local_propagated = propagated_center_labels[
                row_start:row_stop, column_start:column_stop
            ]
            local_distances[mask] = propagation.distances[mask]
            local_propagated[mask] = propagation.labels[mask]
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

    @classmethod
    def from_labels(cls, labels: np.ndarray) -> RadialLabelGeometryCacheKey:
        return cls.from_array(labels, dtype=np.int32)


@dataclass(frozen=True)
class RadialLabelGeometry:
    """Label-only radial geometry shared by all intensity images for a label plane."""

    d_to_edge: np.ndarray
    center_fields: RadialCenterDistanceFields


@dataclass(frozen=True, kw_only=True)
class ImageLabelsMixin:
    """Shared image, labels, slice_index declarations."""

    __slots__ = ()

    image: np.ndarray
    labels: np.ndarray
    slice_index: int


@dataclass(frozen=True, kw_only=True)
class IntensityDistributionSliceInput(ImageLabelsMixin):
    """One aligned 2D image/label slice."""

    image_mask: np.ndarray | None
    object_domain: tuple[int, ...]

    @classmethod
    def from_aligned_arrays(
        cls,
        *,
        image: np.ndarray,
        image_mask: np.ndarray | None = None,
        labels: ObjectLabelValue,
        slice_index: int,
        object_domain: tuple[int, ...] | None = None,
    ) -> IntensityDistributionSliceInput:
        image_array = np.asarray(image)
        label_array = np.asarray(object_label_dense_array(labels, dtype=np.int32))
        if image_array.ndim != 2 or label_array.ndim != 2:
            raise ValueError(
                "MeasureObjectIntensityDistribution requires image and labels "
                "already projected to one 2-D plane; got image "
                f"{image_array.shape!r} and labels {label_array.shape!r}."
            )
        if image_array.shape != label_array.shape:
            raise ValueError(
                "MeasureObjectIntensityDistribution image and projected labels "
                f"must share a shape; got image {image_array.shape!r} and labels "
                f"{label_array.shape!r}."
            )
        return cls(
            image=image_array,
            image_mask=image_mask,
            labels=label_array,
            slice_index=slice_index,
            object_domain=(
                intensity_distribution_object_domain(labels)
                if object_domain is None
                else object_domain
            ),
        )

    @property
    def radial_labels(self) -> np.ndarray:
        if self.image_mask is None:
            return self.labels
        mask = project_image_mask_to_data_domain(self.image_mask, self.labels)
        if mask is None:
            raise ValueError(
                "MeasureObjectIntensityDistribution image mask cannot be "
                f"projected into label domain; got mask {np.shape(self.image_mask)!r} "
                f"for labels {self.labels.shape!r}."
            )
        return np.where(np.asarray(mask, dtype=bool), self.labels, 0).astype(
            np.int32,
            copy=False,
        )


@dataclass(frozen=True, kw_only=True)
class RadialDistributionMeasureRequest(
    BinCountWantsScaledMixin,
    CenterLabelsCentersIMixin,
):
    """Complete per-plane radial-distribution measurement request."""

    image: np.ndarray
    labels: np.ndarray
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


@dataclass(frozen=True, kw_only=True)
class IntensityDistributionMeasurementRequest(BinCountWantsScaledMixin):
    """Executable intensity-distribution request for one aligned slice."""

    slice_input: IntensityDistributionSliceInput
    source_image_name: str
    wants_zernikes: ZernikeMode
    zernike_degree: int
    radial_backend: RadialDistributionBackendStrategy
    zernike_backend_provider: BackendProviderInput
    profiler: IntensityDistributionProfiler

    def rows(self) -> ColumnarRows:
        labels_2d = self.slice_input.radial_labels
        object_ids = self.slice_input.object_domain
        if not object_ids:
            return ObjectIntensityDistributionMeasurementColumnarRows.empty(
                source_image_name=self.source_image_name,
                slice_index=self.slice_input.slice_index,
            )
        phase_started_at = time.perf_counter()
        radial_arrays = self.radial_backend.measure_self_centered(
            self.slice_input.image,
            labels_2d,
            bin_count=self.bin_count,
            wants_scaled=self.wants_scaled,
            maximum_radius=self.maximum_radius,
        )
        self.profiler.record(
            "idist_radial_backend",
            phase_started_at,
            nobjects=len(object_ids),
            bins=radial_arrays.n_bins,
        )
        phase_started_at = time.perf_counter()
        measurements = ObjectIntensityDistributionMeasurementColumnarRows(
            radial_arrays=radial_arrays,
            object_ids=object_ids,
            source_image_name=self.source_image_name,
            bin_count=self.bin_count,
            slice_index=self.slice_input.slice_index,
        )
        self.profiler.record_rows(
            "idist_radial_rows", phase_started_at, len(measurements)
        )
        if self.wants_zernikes != ZernikeMode.NONE:
            phase_started_at = time.perf_counter()
            zernike_measurements = IntensityZernikeMeasurementRowsRequest(
                image=self.slice_input.image,
                labels=self.slice_input.labels,
                image_mask=self.slice_input.image_mask,
                max_order=self.zernike_degree,
                object_ids=object_ids,
                source_image_name=self.source_image_name,
                include_phase=self.wants_zernikes == ZernikeMode.MAGNITUDES_AND_PHASE,
                slice_index=self.slice_input.slice_index,
                row_identity=MeasurementObjectRowIdentity.LABEL_ID,
                backend_provider=self.zernike_backend_provider,
            ).rows()
            measurements = MeasurementProjectedColumnarRows(
                MappingProxyType(
                    {**measurements.columns, **zernike_measurements.columns}
                ),
                fields=FieldSpec.merge_exact(
                    (measurements.fields, zernike_measurements.fields)
                ),
                declared_object_measurement_domain_covered=True,
                object_row_identity=MeasurementObjectRowIdentity.LABEL_ID,
            )
            self.profiler.record_rows(
                "idist_zernike_rows", phase_started_at, len(measurements)
            )
        return measurements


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


@numpy(contract=Pure2DContract)
@special_inputs("labels")
@object_label_input_execution_mode(SliceAlignedLabels)
@runtime_bound_parameters(
    SliceIndexRuntimeParameter,
    _IntensityDistributionHeatmapOutputsRuntimeParameter,
)
def measure_object_intensity_distribution(
    image: ImagePayload,
    labels: ObjectLabelValue,
    bin_count: int = 4,
    wants_scaled: bool = True,
    maximum_radius: int = 100,
    wants_zernikes: ZernikeMode = ZernikeMode.NONE,
    zernike_degree: int = 9,
    center_choice: CenterChoice = CenterChoice.SELF,
    radial_distribution_backend_provider: BackendProviderInput = DEFAULT_CELLPROFILER_BACKEND_SELECTION,
    zernike_backend_provider: BackendProviderInput = (
        MeasureObjectIntensityDistributionModule.zernike_backend_provider
    ),
    slice_index: int | None = None,
    heatmap_groups: tuple[IntensityDistributionHeatmapGroup, ...] = (),
    heatmap_outputs: tuple[IntensityDistributionHeatmapRuntimeOutput, ...] = (),
) -> tuple[np.ndarray | AlignedImageStack, ColumnarRows]:
    """Measure CellProfiler-compatible object intensity distribution rows.

    Args:
        labels: Object-label plane defining the regions for radial-distribution
            and Zernike measurements.
        heatmap_groups: Ordered heatmap declarations selecting the source image,
            object set, radial bin or measurement, colormap, and output name for
            each retained heatmap.
    """
    total_started_at = time.perf_counter()
    profiler = IntensityDistributionProfiler(
        function_name="measure_object_intensity_distribution"
    )
    del center_choice
    source_image_names = image.metadata.source_image_names
    if len(source_image_names) != 1:
        raise ValueError(
            "MeasureObjectIntensityDistribution requires exactly one declared "
            f"source image name, got {source_image_names!r}."
        )
    source_image_name = source_image_names[0]
    radial_backend = radial_distribution_backend(
        backend_provider=radial_distribution_backend_provider
    )
    image_array = np.asarray(image.data)
    image_mask = image.mask
    projected_mask = image.mask_for_data(image_array)
    if image_mask is not None and projected_mask is None:
        raise ValueError(
            "MeasureObjectIntensityDistribution image mask must already match "
            f"the projected image domain; got mask {np.shape(image_mask)!r} for "
            f"image {image_array.shape!r}."
        )
    slice_input = IntensityDistributionSliceInput.from_aligned_arrays(
        image=image_array,
        image_mask=(
            None if projected_mask is None else np.asarray(projected_mask, dtype=bool)
        ),
        labels=labels,
        slice_index=0 if slice_index is None else int(slice_index),
    )
    measurements = IntensityDistributionMeasurementRequest(
        slice_input=slice_input,
        source_image_name=source_image_name,
        bin_count=bin_count,
        wants_scaled=wants_scaled,
        maximum_radius=maximum_radius,
        wants_zernikes=wants_zernikes,
        zernike_degree=zernike_degree,
        radial_backend=radial_backend,
        zernike_backend_provider=zernike_backend_provider,
        profiler=profiler,
    ).rows()
    profiler.record_rows("idist_total", total_started_at, len(measurements))
    active_heatmap_groups = tuple(
        group for group in heatmap_groups if group.save_display
    )
    runtime_heatmap_groups = tuple(output.group for output in heatmap_outputs)
    if active_heatmap_groups != runtime_heatmap_groups:
        raise ValueError(
            "MeasureObjectIntensityDistribution runtime heatmaps do not match "
            "the public saved-heatmap groups: "
            f"{runtime_heatmap_groups!r} != {active_heatmap_groups!r}."
        )
    output = (
        pack_aligned_image_outputs(
            tuple(
                _intensity_distribution_heatmap(
                    image,
                    request,
                    radial_backend=radial_backend,
                )
                for request in heatmap_outputs
            )
        )
        if heatmap_outputs
        else image
    )
    return (output, measurements)


def _intensity_distribution_heatmap(
    image: RuntimeArrayData,
    request: IntensityDistributionHeatmapRuntimeOutput,
    *,
    radial_backend: RadialDistributionBackendStrategy,
) -> RuntimeArrayData:
    """Render one CellProfiler radial-distribution heatmap."""

    group = request.group
    source_names = image.metadata.source_image_names
    if source_names != (group.source_image_name,):
        raise ValueError(
            "MeasureObjectIntensityDistribution heatmap source does not match "
            f"the active image payload: {group.source_image_name!r} not in "
            f"{source_names!r}."
        )
    image_array = np.asarray(image.data)
    image_mask = image.mask
    projected_mask = image.mask_for_data(image_array)
    if image_mask is not None and projected_mask is None:
        raise ValueError(
            "MeasureObjectIntensityDistribution heatmap image mask must match "
            f"the source image domain: {np.shape(image_mask)!r} for "
            f"{image_array.shape!r}."
        )
    slice_input = IntensityDistributionSliceInput.from_aligned_arrays(
        image=image_array,
        image_mask=(
            None if projected_mask is None else np.asarray(projected_mask, dtype=bool)
        ),
        labels=request.object_labels,
        slice_index=0,
    )
    labels = slice_input.radial_labels
    radial_arrays = radial_backend.measure_self_centered(
        slice_input.image,
        labels,
        bin_count=group.intensity_distribution_bin_group.bin_count,
        wants_scaled=group.intensity_distribution_bin_group.wants_scaled,
        maximum_radius=group.intensity_distribution_bin_group.maximum_radius,
    )
    heatmap = np.zeros(labels.shape, dtype=float)
    if labels.size and int(labels.max()) > 0:
        geometry = radial_backend.label_geometry(labels)
        center_fields = geometry.center_fields
        valid = (labels > 0) & (center_fields.center_labels > 0)
        normalized_distance = np.zeros(labels.shape, dtype=float)
        if group.intensity_distribution_bin_group.wants_scaled:
            total_distance = center_fields.d_from_center + geometry.d_to_edge
            normalized_distance[valid] = center_fields.d_from_center[valid] / (
                total_distance[valid] + 0.001
            )
        else:
            normalized_distance[valid] = (
                center_fields.d_from_center[valid] / group.intensity_distribution_bin_group.maximum_radius
            )
        bin_indices = (normalized_distance * group.intensity_distribution_bin_group.bin_count).astype(int)
        bin_indices[bin_indices > group.intensity_distribution_bin_group.bin_count] = group.intensity_distribution_bin_group.bin_count
        object_indices = labels - 1
        renderable = (
            valid
            & (object_indices >= 0)
            & (object_indices < radial_arrays.object_has_pixels.size)
            & (bin_indices >= 0)
            & (bin_indices < radial_arrays.n_bins)
        )
        rows, columns = np.nonzero(renderable)
        object_values = object_indices[rows, columns]
        bin_values = bin_indices[rows, columns]
        values = group.measurement.extract_values(
            radial_arrays, object_values, bin_values
        )
        heatmap[rows, columns] = values
    colormap_name = group.colormap
    if colormap_name == "gray":
        return image.with_pixels(heatmap,
            metadata=image.metadata.without_axis(ColourAxis),)
    if colormap_name == "Default":
        colormap_name = "viridis"
    import matplotlib
    from matplotlib.cm import ScalarMappable

    rgb = ScalarMappable(cmap=matplotlib.colormaps[colormap_name]).to_rgba(heatmap)[
        :, :, :3
    ]
    rgb[labels == 0] = 0
    return image.with_pixels(rgb,
        metadata=image.metadata.with_axis(ColourSampleAxisSpec(), -1),)


def intensity_distribution_object_domain(labels: object) -> tuple[int, ...]:
    """Return the object domain for CP intensity-distribution rows."""
    return dense_object_label_id_domain(labels)


def _prepare_measure_object_intensity_distribution() -> None:
    """Compile radial-distribution and intensity-Zernike kernels before execution."""
    image = np.linspace(0.0, 1.0, 64 * 64, dtype=np.float32).reshape((64, 64))
    labels = np.zeros((64, 64), dtype=np.int32)
    labels[8:24, 8:24] = 1
    labels[32:56, 32:56] = 2
    measure_object_intensity_distribution.__wrapped__(
        ImagePayloadMetadata(source_image_names=("prepare_image",)).attach_to(image),
        ObjectLabelPayload(
            variant_data=ObjectLabelVariantData(labels=labels),
            domain=ObjectLabelDomain(declared_object_ids=(1, 2)),
        ),
        bin_count=4,
        wants_scaled=True,
        maximum_radius=100,
        wants_zernikes=ZernikeMode.MAGNITUDES_AND_PHASE,
        zernike_degree=9,
    )


measure_object_intensity_distribution.__openhcs_prepare__ = (
    _prepare_measure_object_intensity_distribution
)
