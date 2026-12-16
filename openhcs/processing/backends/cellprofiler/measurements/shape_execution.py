from __future__ import annotations

import logging
import time
from collections.abc import Callable, Mapping
from functools import partial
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
    dense_object_label_measurement_row_domain,
)
from arraypipe.object_labels.runtime_object_labels import (
    ObjectLabelValue,
)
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
from metaclass_registry import AutoRegisterMeta

from openhcs.processing.backends.cellprofiler.measurements.shape import MeasureObjectSizeShapeModule
from openhcs.processing.backends.cellprofiler.measurements.shape_feature_measurements import (
    RegionpropsBackendProviderInput,
    ShapeFeatureRows,
    ShapeObjectFeatureValueTable,
    apply_local_patch_offset,
    compute_size_shape_feature_arrays,
    runtime_profiler,
)
from openhcs.processing.backends.cellprofiler.shared._backend import (
    DEFAULT_CELLPROFILER_BACKEND_SELECTION,
    BackendProviderInput,
)
from openhcs.processing.backends.cellprofiler.shared._preparation import (
    CellProfilerCallableKernelPreparation,
    warmup_image_and_labels,
    warmup_label_payload,
)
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


def _dense_size_shape_rows(
    feature_arrays_for_labels: Callable[..., ShapeFeatureRows],
    measurement_planes: tuple[ObjectLabelValue, ...],
) -> list[dict[str, object]]:
    rows: list[dict[str, object]] = []
    for slice_index, labels in enumerate(measurement_planes):
        labels_nd = object_label_dense_array(labels, dtype=np.int32)
        if not np.any(labels_nd > 0):
            continue
        feature_values, measured_labels, object_domain = feature_arrays_for_labels(
            labels_nd,
            object_domain=dense_object_label_measurement_row_domain(labels, labels_nd),
        )
        plane_rows = ShapeObjectFeatureValueTable.from_feature_arrays(
            feature_values,
            measured_labels,
            object_domain=object_domain,
        ).rows()
        for row in plane_rows:
            row[MeasurementRowAxisField.SLICE_INDEX.value] = int(slice_index)
        rows.extend(plane_rows)
    return rows


def _sparse_ijv_plane_rows(
    feature_arrays_for_labels: Callable[..., ShapeFeatureRows], ijv: np.ndarray
) -> list[dict[str, object]]:
    rows: list[dict[str, object]] = []
    for object_id in np.unique(ijv[:, 2]).astype(np.int32, copy=False):
        oid = int(object_id)
        object_pixels = ijv[ijv[:, 2] == oid]
        pixel_y = object_pixels[:, 0]
        pixel_x = object_pixels[:, 1]
        min_y, min_x = int(pixel_y.min()), int(pixel_x.min())
        local = np.zeros(
            (int(pixel_y.max()) + 1 - min_y, int(pixel_x.max()) + 1 - min_x),
            dtype=np.int32,
        )
        local[pixel_y - min_y, pixel_x - min_x] = oid
        feature_values, _measured_labels, object_domain = feature_arrays_for_labels(
            local, object_domain=(oid,)
        )
        apply_local_patch_offset(feature_values, local_offset_yx=(min_y, min_x))
        rows.append(
            ShapeObjectFeatureValueTable.from_feature_arrays(
                feature_values,
                np.asarray([oid], dtype=np.int32),
                object_domain=object_domain,
            ).rows()[0]
        )
    return rows


def _sparse_ijv_size_shape_rows(
    feature_arrays_for_labels: Callable[..., ShapeFeatureRows], labels: ObjectLabelValue
) -> list[dict[str, object]]:
    sparse_rows = object_label_sparse_ijv_rows(labels)
    if sparse_rows.as_array().size == 0:
        return []
    if not sparse_rows.has_slice_index:
        return _sparse_ijv_plane_rows(
            feature_arrays_for_labels,
            np.asarray(sparse_rows.as_yx_label_array(), dtype=np.int32),
        )
    rows: list[dict[str, object]] = []
    for slice_index in sparse_rows.slice_indices():
        slice_ijv = np.asarray(
            sparse_rows.slice(slice_index).as_array(), dtype=np.int32
        )
        for row in _sparse_ijv_plane_rows(feature_arrays_for_labels, slice_ijv):
            row[MeasurementRowAxisField.SLICE_INDEX.value] = int(slice_index)
            rows.append(row)
    return rows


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
    feature_arrays_for_labels = partial(
        compute_size_shape_feature_arrays,
        calculate_advanced=calculate_advanced,
        calculate_zernikes=calculate_zernikes,
        shape_backend_provider=shape_backend_provider,
        zernike_backend_provider=zernike_backend_provider,
        regionprops_backend_provider=regionprops_backend_provider,
        feature_source_voxel_spacing=(
            ImagePayload.of(labels).object_label_parent_voxel_spacing()
        ),
    )
    if labels.representation.is_sparse_ijv:
        rows = _sparse_ijv_size_shape_rows(feature_arrays_for_labels, labels)
        measurement_dimensions = 2
    else:
        measurement_planes = labels.measurement_planes()
        rows = _dense_size_shape_rows(feature_arrays_for_labels, measurement_planes)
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
    measurement_rows = ShapeObjectMeasurementRows.from_rows(
        rows,
        declared_field_names=MeasureObjectSizeShapeModule.measurement_field_names(
            dimensions=measurement_dimensions,
            calculate_advanced=calculate_advanced,
            calculate_zernikes=calculate_zernikes,
        ),
    )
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
        image, labels = warmup_image_and_labels((32, 32), ((slice(8, 24), slice(8, 24)),))
        measure_object_size_shape.__wrapped__(
            image,
            warmup_label_payload(labels, declared_object_ids=(1,)),
        )
        image_3d, labels_3d = warmup_image_and_labels(
            (8, 16, 16),
            (
                (slice(1, 4), slice(3, 9), slice(3, 9)),
                (slice(4, 7), slice(7, 14), slice(7, 14)),
            ),
        )
        measure_object_size_shape.__wrapped__(
            image_3d,
            warmup_label_payload(labels_3d, declared_object_ids=(1, 2)),
        )


measure_object_size_shape.__arraypipe_prepare__ = (
    ObjectSizeShapeKernelPreparation().execute
)
