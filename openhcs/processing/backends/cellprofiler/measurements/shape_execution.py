from __future__ import annotations

import logging
import time
from collections.abc import Mapping
from dataclasses import dataclass
from types import MappingProxyType

import numpy as np
from arraypipe.callable.object_label_execution_modes import FullStackLabels
from arraypipe.callable.processing_contracts import FlexibleContract
from arraypipe.measurements.measurement_row_materialization import ObjectMeasurementColumnarRows
from arraypipe.measurements.runtime_measurements import MeasurementRowAxisField
from arraypipe.memory import numpy as numpy_decorator
from arraypipe.object_labels.object_label_storage import (
    object_label_dense_array,
    object_label_sparse_ijv_rows,
)
from arraypipe.object_labels.runtime_object_label_domains import (
    ObjectLabelDomain,
    dense_object_label_measurement_row_domain,
)
from arraypipe.object_labels.runtime_object_labels import (
    ObjectLabelPayload,
    ObjectLabelValue,
    ObjectLabelVariantData,
)
from arraypipe.object_labels.runtime_sparse_labels import SparseIJVLabelRows
from arraypipe.payload.field_spec import FieldSpec
from arraypipe.payload.runtime_image_values import ImagePayload
from arraypipe.payload.runtime_tabular_values import (
    FieldsStoredColumnsRows,
    MeasurementObjectRowIdentity,
)
from arraypipe.pipeline.function_contracts import (
    object_label_input_execution_mode,
    special_inputs,
)
from arraypipe.source.source_voxel_spacing import SourceVoxelSpacing
from metaclass_registry import AutoRegisterMeta

from openhcs.processing.backends.cellprofiler.measurements.shape import MeasureObjectSizeShapeModule
from openhcs.processing.backends.cellprofiler.measurements.shape_backend import ShapeFeatureArrays
from openhcs.processing.backends.cellprofiler.measurements.shape_feature_measurements import (
    ObjectSizeShapeFeatureArrayOwner,
    ObjectSizeShapeFeatureMeasurement,
    RegionpropsBackendProviderInput,
    ShapeCoordinateFeatureFields,
    ShapeObjectFeatureValueTable,
    runtime_profiler,
)
from openhcs.processing.backends.cellprofiler.shared._backend import (
    DEFAULT_CELLPROFILER_BACKEND_SELECTION,
    BackendProviderInput,
)
from openhcs.processing.backends.cellprofiler.shared._preparation import CellProfilerCallableKernelPreparation
from openhcs.processing.backends.cellprofiler.shared.label_geometry import prepare_arccos_kernels

logger = logging.getLogger(__name__)


class ShapeObjectMeasurementRows(
    FieldsStoredColumnsRows,
    ObjectMeasurementColumnarRows,
):
    """Dense AreaShape rows that already span their declared object domain."""

    object_row_identity = MeasurementObjectRowIdentity.LABEL_ID
    __slots__ = ("_columns", "_fields", "_rows")

    def __init__(
        self,
        columns: Mapping[str, tuple[object, ...]],
        fields: tuple[FieldSpec, ...],
        rows: tuple[Mapping[str, object], ...],
    ) -> None:
        self._columns = columns
        self._fields = fields
        self._rows = rows
        self.validate_fields()

    @classmethod
    def from_rows(
        cls,
        rows: list[dict[str, object]],
        *,
        declared_field_names: tuple[str, ...],
    ) -> ShapeObjectMeasurementRows:
        row_tuple = tuple((MappingProxyType(dict(row)) for row in rows))
        declared_fields = frozenset(declared_field_names)
        if row_tuple and any(frozenset(row) != declared_fields for row in row_tuple):
            raise ValueError(
                "AreaShape columnar rows must contain exactly the declared fields."
            )
        declared_features = frozenset(
            MeasureObjectSizeShapeModule.measurement_all_field_names()
        )
        integer_axes = frozenset(
            (
                MeasurementRowAxisField.SLICE_INDEX.value,
                MeasurementRowAxisField.OBJECT_LABEL.value,
            )
        )
        unknown_fields = tuple(
            field_name
            for field_name in declared_field_names
            if field_name not in integer_axes and field_name not in declared_features
        )
        if unknown_fields:
            raise ValueError(
                f"AreaShape columnar rows contain undeclared fields {unknown_fields!r}."
            )
        fields = tuple(
            FieldSpec(
                field_name,
                int if field_name in integer_axes else float,
            )
            for field_name in declared_field_names
        )
        columns = {
            field_name: tuple((row[field_name] for row in row_tuple))
            for field_name in declared_field_names
        }
        return cls(MappingProxyType(columns), fields, row_tuple)

    def __len__(self) -> int:
        return len(self._rows)

    def __iter__(self):
        return iter(self._rows)

    def __getitem__(self, index: int) -> Mapping[str, object]:
        return self._rows[index]

    def row_mappings(self) -> tuple[Mapping[str, object], ...]:
        return self._rows


def measure_object_size_shape_feature_arrays(
    labels: np.ndarray,
    *,
    calculate_advanced: bool,
    calculate_zernikes: bool,
    shape_backend_provider: BackendProviderInput = DEFAULT_CELLPROFILER_BACKEND_SELECTION,
    zernike_backend_provider: BackendProviderInput = (
        MeasureObjectSizeShapeModule.zernike_backend_provider
    ),
    regionprops_backend_provider: RegionpropsBackendProviderInput = (
        MeasureObjectSizeShapeModule.regionprops_backend_provider
    ),
    source_voxel_spacing: SourceVoxelSpacing = SourceVoxelSpacing(),
) -> ShapeFeatureArrays:
    """Return CellProfiler AreaShape feature arrays for dense labels."""
    return ObjectSizeShapeFeatureMeasurement(
        labels=np.asarray(labels, dtype=np.int32),
        object_domain=None,
        calculate_advanced=calculate_advanced,
        calculate_zernikes=calculate_zernikes,
        shape_backend_provider=shape_backend_provider,
        zernike_backend_provider=zernike_backend_provider,
        regionprops_backend_provider=regionprops_backend_provider,
        feature_source_voxel_spacing=source_voxel_spacing,
    ).feature_arrays()


@dataclass(frozen=True)
class ObjectSizeShapeMeasurementRowsRequest(
    ObjectSizeShapeFeatureArrayOwner,
):
    """Backend-owned AreaShape row request for dense and sparse label payloads."""

    owner_key = "object_size_shape_rows"
    labels: ObjectLabelValue

    def measurement_rows(self) -> ShapeObjectMeasurementRows:
        if self.labels.representation.is_sparse_ijv:
            rows = SparseIJVObjectSizeShapeMeasurement(
                labels=self.labels,
                calculate_advanced=self.calculate_advanced,
                calculate_zernikes=self.calculate_zernikes,
                shape_backend_provider=self.shape_backend_provider,
                zernike_backend_provider=self.zernike_backend_provider,
                regionprops_backend_provider=self.regionprops_backend_provider,
                feature_source_voxel_spacing=self.feature_source_voxel_spacing,
            ).rows()
            measurement_dimensions = 2
        else:
            measurement_planes = self.labels.measurement_planes()
            rows = DenseObjectSizeShapeMeasurement(
                measurement_planes=measurement_planes,
                calculate_advanced=self.calculate_advanced,
                calculate_zernikes=self.calculate_zernikes,
                shape_backend_provider=self.shape_backend_provider,
                zernike_backend_provider=self.zernike_backend_provider,
                regionprops_backend_provider=self.regionprops_backend_provider,
                feature_source_voxel_spacing=self.feature_source_voxel_spacing,
            ).rows()
            dimensions = tuple(
                dict.fromkeys(
                    object_label_dense_array(plane).ndim for plane in measurement_planes
                )
            )
            if len(dimensions) != 1:
                raise ValueError(
                    "AreaShape measurement planes require one common dimensionality, "
                    f"got {dimensions!r}."
                )
            measurement_dimensions = dimensions[0]
        return ShapeObjectMeasurementRows.from_rows(
            rows,
            declared_field_names=MeasureObjectSizeShapeModule.measurement_field_names(
                dimensions=measurement_dimensions,
                calculate_advanced=self.calculate_advanced,
                calculate_zernikes=self.calculate_zernikes,
            ),
        )


@numpy_decorator(contract=FlexibleContract)
@object_label_input_execution_mode(FullStackLabels)
@special_inputs(MeasureObjectSizeShapeModule.label_kwarg)
def measure_object_size_shape(
    image: np.ndarray,
    labels: ObjectLabelValue,
    calculate_advanced: bool = True,
    calculate_zernikes: bool = True,
    shape_backend_provider: BackendProviderInput = DEFAULT_CELLPROFILER_BACKEND_SELECTION,
    zernike_backend_provider: BackendProviderInput = (
        MeasureObjectSizeShapeModule.zernike_backend_provider
    ),
    regionprops_backend_provider: RegionpropsBackendProviderInput = (
        MeasureObjectSizeShapeModule.regionprops_backend_provider
    ),
    slice_index: int | None = None,
) -> tuple[np.ndarray, ShapeObjectMeasurementRows]:
    """Measure CellProfiler AreaShape rows for labeled objects.

    Args:
        labels: Object regions whose area, perimeter, geometry, and optional
            Zernike features are measured.
        slice_index: Optional zero-based source-plane index recorded on 2-D
            measurement rows.
    """
    total_started_at = time.perf_counter()
    del slice_index
    measurement_rows = ObjectSizeShapeMeasurementRowsRequest(
        labels=labels,
        calculate_advanced=calculate_advanced,
        calculate_zernikes=calculate_zernikes,
        shape_backend_provider=shape_backend_provider,
        zernike_backend_provider=zernike_backend_provider,
        regionprops_backend_provider=regionprops_backend_provider,
        feature_source_voxel_spacing=(
            ImagePayload.of(labels).object_label_parent_voxel_spacing()
        ),
    ).measurement_rows()
    runtime_profiler.log(
        "moss_total",
        time.perf_counter() - total_started_at,
        function="measure_object_size_shape",
        objects=len(measurement_rows),
    )
    return (image, measurement_rows)


class ObjectSizeShapeKernelPreparation(
    CellProfilerCallableKernelPreparation, metaclass=AutoRegisterMeta
):
    """Own the persistent kernel cache work for measure_object_size_shape."""

    def execute(self) -> None:
        """Compile AreaShape paths before benchmark execution."""
        prepare_arccos_kernels()
        image = np.linspace(0.0, 1.0, 32 * 32, dtype=np.float32).reshape((32, 32))
        labels = np.zeros((32, 32), dtype=np.int32)
        labels[8:24, 8:24] = 1
        measure_object_size_shape.__wrapped__(
            image,
            ObjectLabelPayload(
                variant_data=ObjectLabelVariantData(labels=labels),
                domain=ObjectLabelDomain(declared_object_ids=(1,)),
            ),
        )
        image_3d = np.linspace(0.0, 1.0, 8 * 16 * 16, dtype=np.float32).reshape(
            (8, 16, 16)
        )
        labels_3d = np.zeros(image_3d.shape, dtype=np.int32)
        labels_3d[1:4, 3:9, 3:9] = 1
        labels_3d[4:7, 7:14, 7:14] = 2
        measure_object_size_shape.__wrapped__(
            image_3d,
            ObjectLabelPayload(
                variant_data=ObjectLabelVariantData(labels=labels_3d),
                domain=ObjectLabelDomain(declared_object_ids=(1, 2)),
            ),
        )


measure_object_size_shape.__arraypipe_prepare__ = (
    ObjectSizeShapeKernelPreparation().execute
)


@dataclass(frozen=True)
class DenseObjectSizeShapeMeasurement(
    ObjectSizeShapeFeatureArrayOwner,
):
    """Size/shape measurement over nominally decomposed dense label planes."""

    owner_key = "dense_plane_stack"
    measurement_planes: tuple[ObjectLabelValue, ...]

    def rows(self) -> list[dict[str, object]]:
        rows: list[dict[str, object]] = []
        for slice_index in range(len(self.measurement_planes)):
            rows.extend(self.slice_rows(slice_index))
        return rows

    def slice_rows(self, slice_index: int) -> list[dict[str, object]]:
        labels = self.measurement_planes[slice_index]
        labels_nd = object_label_dense_array(labels, dtype=np.int32)
        if not np.any(labels_nd > 0):
            return []
        feature_values, measured_labels, object_domain = self.feature_arrays_for_labels(
            labels_nd,
            object_domain=dense_object_label_measurement_row_domain(labels, labels_nd),
        )
        rows = ShapeObjectFeatureValueTable.from_feature_arrays(
            feature_values,
            measured_labels,
            object_domain=object_domain,
        ).rows()
        for row in rows:
            row[MeasurementRowAxisField.SLICE_INDEX.value] = int(slice_index)
        return rows


@dataclass(frozen=True, slots=True)
class _SparseIJVPlaneMeasurement:
    """AreaShape measurement bound to one sparse IJV plane array."""

    measurement: SparseIJVObjectSizeShapeMeasurement
    ijv: np.ndarray

    def object_ids(self) -> np.ndarray:
        return np.unique(self.ijv[:, 2]).astype(np.int32, copy=False)

    def object_row(self, object_id: int) -> dict[str, object]:
        object_pixels = self.ijv[self.ijv[:, 2] == object_id]
        pixel_y = object_pixels[:, 0]
        pixel_x = object_pixels[:, 1]
        min_y = int(pixel_y.min())
        min_x = int(pixel_x.min())
        max_y = int(pixel_y.max()) + 1
        max_x = int(pixel_x.max()) + 1
        local = np.zeros((max_y - min_y, max_x - min_x), dtype=np.int32)
        local[pixel_y - min_y, pixel_x - min_x] = object_id
        feature_values, measured_labels, object_domain = (
            self.measurement.feature_arrays_for_labels(
                local,
                object_domain=(object_id,),
            )
        )
        ShapeCoordinateFeatureFields.apply_local_patch_offset(
            feature_values,
            local_offset_yx=(min_y, min_x),
        )
        return ShapeObjectFeatureValueTable.from_feature_arrays(
            feature_values,
            np.asarray([object_id], dtype=np.int32),
            object_domain=object_domain,
        ).rows()[0]

    def rows(self) -> list[dict[str, object]]:
        return [self.object_row(int(object_id)) for object_id in self.object_ids()]


@dataclass(frozen=True)
class SparseIJVObjectSizeShapeMeasurement(
    ObjectSizeShapeFeatureArrayOwner,
):
    """AreaShape rows for sparse IJV object-label payloads."""

    owner_key = "sparse_ijv"
    labels: ObjectLabelValue

    def rows(self) -> list[dict[str, object]]:
        sparse_rows = object_label_sparse_ijv_rows(self.labels)
        if sparse_rows.as_array().size == 0:
            return []
        if sparse_rows.has_slice_index:
            return self.slice_stack_rows(sparse_rows)
        return _SparseIJVPlaneMeasurement(
            self,
            np.asarray(sparse_rows.as_yx_label_array(), dtype=np.int32),
        ).rows()

    def slice_stack_rows(
        self, sparse_rows: SparseIJVLabelRows
    ) -> list[dict[str, object]]:
        rows: list[dict[str, object]] = []
        slice_indices = sparse_rows.slice_indices()
        for slice_index in slice_indices:
            slice_ijv = np.asarray(
                sparse_rows.slice(slice_index).as_array(), dtype=np.int32
            )
            for row in _SparseIJVPlaneMeasurement(self, slice_ijv).rows():
                row[MeasurementRowAxisField.SLICE_INDEX.value] = int(slice_index)
                rows.append(row)
        return rows
