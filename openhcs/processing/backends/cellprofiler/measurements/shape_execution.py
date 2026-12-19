from __future__ import annotations

import logging
import time
from collections.abc import Callable, Mapping
from functools import partial
from types import MappingProxyType

import numpy as np
from arraypipe.memory.decorators import attach_processing_prepare
from arraypipe.array_callable.object_label_execution_modes import FullStackLabels
from arraypipe.array_callable.processing_contracts import FlexibleContract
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
from arraypipe.util.field_spec import FieldSpec
from arraypipe.payload.runtime_image_values import ImagePayload
from arraypipe.payload.runtime_tabular_values import (
    FieldsStoredColumnsRows,
    MeasurementObjectRowIdentity,
)
from arraypipe.array_callable.object_label_execution_modes import object_label_input_execution_mode
from arraypipe.callable.function_contracts import special_inputs
from metaclass_registry import AutoRegisterMeta

from openhcs.processing.backends.cellprofiler.measurements.shape import (
    MeasureObjectSizeShapeModule,
    ZeroFilledShapeFeature,
)
from typing import Annotated, TypeAlias
from arraypipe.measurements.object_label_measurement_values import ObjectFeatureValueTable
from arraypipe.payload.runtime_profile import RuntimeProfiler
from arraypipe.dataset_sources.source_voxel_spacing import SourceVoxelSpacing
from openhcs.processing.backends.analysis.region_properties import LabelRegionPropertiesBackendStrategy
from openhcs.processing.backends.cellprofiler.measurements.shape_backend import (
    ShapeFeatureArrays,
    ShapeMeasurementBackendStrategy,
    _advanced_2d_features,
    _convex_area_and_solidity_from_labels,
    _shape_feature,
    _zernike_features,
)
from openhcs.processing.backends.cellprofiler.shared._backend import (
    BackendProviderInput,
    CellProfilerBackendProvider,
)
from openhcs.processing.backends.cellprofiler.shared.perf_fixtures import capture_array_fixture
from openhcs.processing.backends.cellprofiler.shared._backend import (
    DEFAULT_CELLPROFILER_BACKEND_SELECTION,
)
from openhcs.processing.backends.cellprofiler.shared._preparation import (
    CellProfilerCallableKernelPreparation,
    warmup_image_and_label_payload,
)
from openhcs.processing.backends.cellprofiler.shared.label_geometry import prepare_arccos_kernels


logger = logging.getLogger(__name__)

runtime_profiler = RuntimeProfiler(logger)

ShapeFeatureRows = tuple[dict[str, np.ndarray], np.ndarray, tuple[int, ...]]

RegionpropsBackendProviderInput: TypeAlias = Annotated[
    CellProfilerBackendProvider,
    "Region-properties implementation used to calculate object geometry.",
]

class ShapeObjectFeatureValueTable(ObjectFeatureValueTable):
    """Object shape feature rows with CellProfiler-compatible missing values."""

    table_label = "shape"

    def validate_feature_values(self, feature_name: str, values: np.ndarray) -> None:
        """Admit only declared AreaShape features, one value per measured object."""
        if (
            feature_name
            not in MeasureObjectSizeShapeModule.measurement_all_field_names()
        ):
            raise ValueError(
                f"{type(self).__name__} feature {feature_name!r} is not a declared "
                "AreaShape feature."
            )
        super().validate_feature_values(feature_name, values)

    def missing_value(self, feature_name: str, object_id: int) -> float:
        """Radius and Feret features are zero for empty labels below the largest
        measured label, as CellProfiler sizes those vectors by label count."""
        if object_id <= max(self.measured_object_ids, default=0) and any(
            feature.value == feature_name
            and ZeroFilledShapeFeature.matches_feature(feature)
            for feature in MeasureObjectSizeShapeModule.MeasurementFeature
        ):
            return 0.0
        return super().missing_value(feature_name, object_id)

def compute_size_shape_feature_arrays(
    labels: np.ndarray,
    *,
    calculate_advanced: bool,
    calculate_zernikes: bool,
    shape_backend_provider: BackendProviderInput,
    zernike_backend_provider: BackendProviderInput,
    regionprops_backend_provider: RegionpropsBackendProviderInput,
    feature_source_voxel_spacing: SourceVoxelSpacing = SourceVoxelSpacing(),
    object_domain: tuple[int, ...] | None = None,
) -> ShapeFeatureRows:
    """Compute backend-owned CellProfiler AreaShape feature arrays for ``labels``."""
    labels_array = np.asarray(labels, dtype=np.int32)
    object_indices = (
        np.asarray(object_domain, dtype=np.int32)
        if object_domain is not None
        else np.arange(1, int(labels_array.max(initial=0)) + 1, dtype=np.int32)
    )
    try:
        feature_values, measured_object_ids = {
            2: lambda: _feature_arrays_2d(
                labels_array,
                object_indices,
                calculate_advanced=calculate_advanced,
                calculate_zernikes=calculate_zernikes,
                shape_backend_provider=shape_backend_provider,
                zernike_backend_provider=zernike_backend_provider,
                regionprops_backend_provider=regionprops_backend_provider,
            ),
            3: lambda: _feature_arrays_3d(
                labels_array,
                calculate_advanced=calculate_advanced,
                calculate_zernikes=calculate_zernikes,
                shape_backend_provider=shape_backend_provider,
                feature_source_voxel_spacing=feature_source_voxel_spacing,
            ),
        }[labels_array.ndim]()
    except KeyError as exc:
        raise ValueError(
            f"Object labels must be 2D or 3D, got {labels_array.ndim}D."
        ) from exc
    return (
        feature_values,
        measured_object_ids,
        tuple(int(value) for value in object_indices),
    )

def _feature_arrays_2d(
    labels: np.ndarray,
    object_indices: np.ndarray,
    *,
    calculate_advanced: bool,
    calculate_zernikes: bool,
    shape_backend_provider: BackendProviderInput,
    zernike_backend_provider: BackendProviderInput,
    regionprops_backend_provider: RegionpropsBackendProviderInput,
) -> ShapeFeatureArrays:
    total_started_at = time.perf_counter()
    phase_started_at = time.perf_counter()
    shape_backend = ShapeMeasurementBackendStrategy.for_memory_type(
        backend_provider=shape_backend_provider
    )
    runtime_profiler.log(
        "moss_backend_resolution",
        time.perf_counter() - phase_started_at,
        function="measure_object_size_shape",
    )
    phase_started_at = time.perf_counter()
    region_props = LabelRegionPropertiesBackendStrategy.for_memory_type(
        backend_provider=regionprops_backend_provider
    ).measure_2d(
        labels,
        include_advanced=calculate_advanced,
    )
    runtime_profiler.log(
        "moss_region_properties",
        time.perf_counter() - phase_started_at,
        function="measure_object_size_shape",
        objects=int(region_props.label.size),
    )
    phase_started_at = time.perf_counter()
    convex_area, solidity = _convex_area_and_solidity_from_labels(
        labels, region_props
    )
    runtime_profiler.log(
        "moss_convex_area_solidity",
        time.perf_counter() - phase_started_at,
        function="measure_object_size_shape",
        objects=int(region_props.label.size),
    )
    measured_labels = np.asarray(region_props.label)
    nobjects = len(object_indices)
    if nobjects == 0:
        return ({}, measured_labels)
    perimeter = np.asarray(region_props.perimeter, dtype=float)
    area = np.asarray(region_props.area, dtype=float)
    phase_started_at = time.perf_counter()
    max_radius, mean_radius, median_radius = (
        shape_backend.radius_features_from_labels(labels, measured_labels)
    )
    runtime_profiler.log(
        "moss_radius_features",
        time.perf_counter() - phase_started_at,
        function="measure_object_size_shape",
        objects=nobjects,
    )
    with np.errstate(divide="ignore", invalid="ignore"):
        form_factor = 4.0 * np.pi * area / perimeter**2
    with np.errstate(divide="ignore", invalid="ignore"):
        compactness = 1.0 / form_factor
    phase_started_at = time.perf_counter()
    min_feret_diameter, max_feret_diameter = shape_backend.feret_diameters(
        labels, measured_labels
    )
    runtime_profiler.log(
        "moss_feret_diameters",
        time.perf_counter() - phase_started_at,
        function="measure_object_size_shape",
        objects=int(measured_labels.size),
    )
    center_x = np.asarray(region_props.centroid_x, dtype=float)
    center_y = np.asarray(region_props.centroid_y, dtype=float)
    features = {
        _shape_feature(MeasureObjectSizeShapeModule.MeasurementFeature.AREA): area,
        _shape_feature(
            MeasureObjectSizeShapeModule.MeasurementFeature.PERIMETER
        ): perimeter,
        _shape_feature(
            MeasureObjectSizeShapeModule.MeasurementFeature.MAJOR_AXIS_LENGTH
        ): region_props.major_axis_length,
        _shape_feature(
            MeasureObjectSizeShapeModule.MeasurementFeature.MINOR_AXIS_LENGTH
        ): region_props.minor_axis_length,
        _shape_feature(
            MeasureObjectSizeShapeModule.MeasurementFeature.ECCENTRICITY
        ): region_props.eccentricity,
        _shape_feature(
            MeasureObjectSizeShapeModule.MeasurementFeature.ORIENTATION
        ): np.asarray(region_props.orientation, dtype=float)
        * (180 / np.pi),
        _shape_feature(
            MeasureObjectSizeShapeModule.MeasurementFeature.CENTER_X
        ): center_x,
        _shape_feature(
            MeasureObjectSizeShapeModule.MeasurementFeature.CENTER_Y
        ): center_y,
        _shape_feature(
            MeasureObjectSizeShapeModule.MeasurementFeature.BOUNDING_BOX_AREA
        ): region_props.bbox_area,
        _shape_feature(
            MeasureObjectSizeShapeModule.MeasurementFeature.BOUNDING_BOX_MINIMUM_X
        ): region_props.bbox_min_x,
        _shape_feature(
            MeasureObjectSizeShapeModule.MeasurementFeature.BOUNDING_BOX_MAXIMUM_X
        ): region_props.bbox_max_x,
        _shape_feature(
            MeasureObjectSizeShapeModule.MeasurementFeature.BOUNDING_BOX_MINIMUM_Y
        ): region_props.bbox_min_y,
        _shape_feature(
            MeasureObjectSizeShapeModule.MeasurementFeature.BOUNDING_BOX_MAXIMUM_Y
        ): region_props.bbox_max_y,
        _shape_feature(
            MeasureObjectSizeShapeModule.MeasurementFeature.FORM_FACTOR
        ): form_factor,
        _shape_feature(
            MeasureObjectSizeShapeModule.MeasurementFeature.EXTENT
        ): region_props.extent,
        _shape_feature(
            MeasureObjectSizeShapeModule.MeasurementFeature.SOLIDITY
        ): solidity,
        _shape_feature(
            MeasureObjectSizeShapeModule.MeasurementFeature.COMPACTNESS
        ): compactness,
        _shape_feature(
            MeasureObjectSizeShapeModule.MeasurementFeature.EULER_NUMBER
        ): region_props.euler_number,
        _shape_feature(
            MeasureObjectSizeShapeModule.MeasurementFeature.MAXIMUM_RADIUS
        ): max_radius,
        _shape_feature(
            MeasureObjectSizeShapeModule.MeasurementFeature.MEAN_RADIUS
        ): mean_radius,
        _shape_feature(
            MeasureObjectSizeShapeModule.MeasurementFeature.MEDIAN_RADIUS
        ): median_radius,
        _shape_feature(
            MeasureObjectSizeShapeModule.MeasurementFeature.CONVEX_AREA
        ): convex_area,
        _shape_feature(
            MeasureObjectSizeShapeModule.MeasurementFeature.MIN_FERET_DIAMETER
        ): min_feret_diameter,
        _shape_feature(
            MeasureObjectSizeShapeModule.MeasurementFeature.MAX_FERET_DIAMETER
        ): max_feret_diameter,
        _shape_feature(
            MeasureObjectSizeShapeModule.MeasurementFeature.EQUIVALENT_DIAMETER
        ): region_props.equivalent_diameter,
    }
    if calculate_advanced:
        phase_started_at = time.perf_counter()
        features.update(_advanced_2d_features(region_props))
        runtime_profiler.log(
            "moss_advanced_features",
            time.perf_counter() - phase_started_at,
            function="measure_object_size_shape",
        )
    if calculate_zernikes:
        phase_started_at = time.perf_counter()
        features.update(
            _zernike_features(
                labels,
                measured_labels,
                backend_provider=zernike_backend_provider,
            )
        )
        runtime_profiler.log(
            "moss_zernike_features",
            time.perf_counter() - phase_started_at,
            function="measure_object_size_shape",
            objects=nobjects,
        )
    runtime_profiler.log(
        "moss_features_2d_total",
        time.perf_counter() - total_started_at,
        function="measure_object_size_shape",
        objects=nobjects,
    )
    return (features, measured_labels)

def _feature_arrays_3d(
    labels: np.ndarray,
    *,
    calculate_advanced: bool,
    calculate_zernikes: bool,
    shape_backend_provider: BackendProviderInput,
    feature_source_voxel_spacing: SourceVoxelSpacing,
) -> ShapeFeatureArrays:
    total_started_at = time.perf_counter()
    capture_array_fixture(
        "measure_object_size_shape_3d_input",
        labels=labels,
        calculate_advanced=np.asarray(calculate_advanced),
        calculate_zernikes=np.asarray(calculate_zernikes),
    )
    shape_backend = ShapeMeasurementBackendStrategy.for_memory_type(
        backend_provider=shape_backend_provider
    )
    features, measured_labels = shape_backend.feature_arrays_3d(
        labels,
        calculate_advanced=calculate_advanced,
        spacing=feature_source_voxel_spacing.spacing_for_ndim(labels.ndim),
    )
    runtime_profiler.log(
        "moss_features_3d_total",
        time.perf_counter() - total_started_at,
        function="measure_object_size_shape",
        objects=int(measured_labels.size),
    )
    return features, measured_labels

def apply_local_patch_offset(
    feature_values: dict[str, np.ndarray],
    *,
    local_offset_yx: tuple[int, int],
) -> None:
    """Restore AreaShape XY coordinates removed by sparse per-object patch extraction."""
    offset_y, offset_x = (int(value) for value in local_offset_yx)
    feat = MeasureObjectSizeShapeModule.MeasurementFeature
    coord_axes: tuple[tuple[int, tuple[str, ...]], ...] = (
        (
            offset_x,
            (
                _shape_feature(feat.CENTER_X),
                _shape_feature(feat.BOUNDING_BOX_MINIMUM_X),
                _shape_feature(feat.BOUNDING_BOX_MAXIMUM_X),
            ),
        ),
        (
            offset_y,
            (
                _shape_feature(feat.CENTER_Y),
                _shape_feature(feat.BOUNDING_BOX_MINIMUM_Y),
                _shape_feature(feat.BOUNDING_BOX_MAXIMUM_Y),
            ),
        ),
    )
    for offset, fields in coord_axes:
        if not offset:
            continue
        for field in fields:
            if field in feature_values:
                feature_values[field] = np.asarray(feature_values[field], dtype=float) + offset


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
        image, label_payload = warmup_image_and_label_payload(
            (32, 32), ((slice(8, 24), slice(8, 24)),), declared_object_ids=(1,)
        )
        measure_object_size_shape.__wrapped__(image, label_payload)
        image_3d, label_payload_3d = warmup_image_and_label_payload(
            (8, 16, 16),
            (
                (slice(1, 4), slice(3, 9), slice(3, 9)),
                (slice(4, 7), slice(7, 14), slice(7, 14)),
            ),
            declared_object_ids=(1, 2),
        )
        measure_object_size_shape.__wrapped__(image_3d, label_payload_3d)


attach_processing_prepare(
    measure_object_size_shape,
    ObjectSizeShapeKernelPreparation().execute,
)
