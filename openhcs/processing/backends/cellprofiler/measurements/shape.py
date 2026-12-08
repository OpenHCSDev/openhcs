"""Shape-measurement backends for CellProfiler-compatible processing."""

from __future__ import annotations
from typing import Annotated, TypeAlias
from openhcs.core.callable.object_label_execution_modes import FullStackLabels
from openhcs.core.measurements.object_label_measurement_values import ObjectFeatureValueTable
from openhcs.core.object_labels.object_label_storage import (
    object_label_dense_array,
    object_label_sparse_ijv_rows,
)
from openhcs.core.source.source_voxel_spacing import SourceVoxelSpacing
from openhcs.interop.cellprofiler.module_object_artifact_declarations import PerObjectMeasurementExecutionModule
from openhcs.processing.backends.cellprofiler.measurements import shape_numba_backend as shape_numba_backend
from openhcs.processing.backends.cellprofiler.measurements.shape_backend import (
    ShapeFeatureArrays,
    ShapeMeasurementBackendStrategy,
    _advanced_2d_features,
    _convex_area_and_solidity_from_labels,
    _shape_feature,
    _zernike_features,
)
from openhcs.core.measurements.measurement_row_materialization import MeasurementProjectedColumnarRows
from openhcs.core.measurements.runtime_measurements import MeasurementRowAxisField
from openhcs.core.payload.runtime_tabular_values import ColumnarRows
from openhcs.interop.cellprofiler.module_artifact_declarations import ObjectMeasurementInputModule
from openhcs.interop.cellprofiler.module_measurement_features import MeasuredObjectAnchorFeature
from openhcs.interop.cellprofiler.module_settings import BoundModuleSettings
from openhcs.interop.cellprofiler.parser import ModuleBlock
from openhcs.interop.cellprofiler.runtime.invocation import CellProfilerMeasurementImage
from openhcs.interop.cellprofiler.runtime.measurement_recording import CurrentPayloadMeasurementRecordMixin
from openhcs.interop.cellprofiler.runtime.object_measurement_row_policies import (
    DeclaredDomainCompactMeasuredObjectMeasurementRowPolicy,
    DenseColumnarObjectMeasurementRowsMixin,
)
from openhcs.interop.cellprofiler.settings_binder import (
    SettingToKeywordBinding,
    parse_cellprofiler_bool,
)
from openhcs.processing.backends.cellprofiler.measurements.shape_module import (
    ShapeMeasurementFeatureSchema,
    ZeroFilledShapeFeature,
)
from openhcs.core.payload.field_spec import FieldSpec
from openhcs.core.payload.runtime_tabular_values import (
    MeasurementObjectRowIdentity,
    FieldsStoredColumnsRows,
)
from openhcs.core.payload.runtime_image_values import ImagePayload
from openhcs.core.callable.processing_contracts import (
    FlexibleContract,
)
from openhcs.processing.backends.cellprofiler.shared._backend import (
    DEFAULT_CELLPROFILER_BACKEND_SELECTION,
    BackendProviderInput,
    CellProfilerBackendProvider,
)
from openhcs.processing.backends.cellprofiler.shared.perf_fixtures import capture_array_fixture
from openhcs.core.object_labels.runtime_object_labels import ObjectLabelVariantData



from abc import ABC
from collections.abc import Mapping
from dataclasses import dataclass, field
import logging
import time
from types import MappingProxyType
import numpy as np
from openhcs.processing.backends.cellprofiler.shared._preparation import CellProfilerCallableKernelPreparation
from metaclass_registry import AutoRegisterMeta
from openhcs.core.memory import numpy as numpy_decorator
from openhcs.core.pipeline.function_contracts import (object_label_input_execution_mode, special_inputs)
from openhcs.core.object_labels.runtime_object_label_domains import (
    ObjectLabelDomain,
    dense_object_label_measurement_row_domain,
)
from openhcs.core.measurements.runtime_measurements import MeasurementRowAxisField
from openhcs.core.measurements.measurement_row_materialization import ObjectMeasurementColumnarRows
from openhcs.core.object_labels.runtime_object_labels import (
    ObjectLabelPayload,
    ObjectLabelValue,
)
from openhcs.core.object_labels.runtime_sparse_labels import SparseIJVLabelRows
from openhcs.processing.backends.analysis.region_properties import LabelRegionPropertiesBackendStrategy
from openhcs.processing.backends.cellprofiler.shared.label_geometry import prepare_arccos_kernels
from openhcs.core.payload.runtime_profile import RuntimeProfiler


class MeasureObjectSizeShapeModule(
    CurrentPayloadMeasurementRecordMixin,
    DenseColumnarObjectMeasurementRowsMixin,
    DeclaredDomainCompactMeasuredObjectMeasurementRowPolicy,
    PerObjectMeasurementExecutionModule,
    ObjectMeasurementInputModule,
    MeasuredObjectAnchorFeature,
    ShapeMeasurementFeatureSchema,
):
    module_name = "MeasureObjectSizeShape"
    function_name = "measure_object_size_shape"
    ignored_settings = ("Select objects to measure", "Select object sets to measure")
    measurement_category_prefixes = (("area", "shape"), ("location",))

    measurement_feature_part_aliases = {
        tuple(ShapeMeasurementFeatureSchema.MeasurementFeature.AREA.feature_family().split("_")): (
            tuple(ShapeMeasurementFeatureSchema.MeasurementFeature.VOLUME.feature_family().split("_")),
        ),
        tuple(
            ShapeMeasurementFeatureSchema.MeasurementFeature.BOUNDING_BOX_AREA.feature_family().split("_")
        ): (
            tuple(
                ShapeMeasurementFeatureSchema.MeasurementFeature.BOUNDING_BOX_VOLUME.feature_family().split("_")
            ),
        ),
        tuple(
            ShapeMeasurementFeatureSchema.MeasurementFeature.PERIMETER.feature_family().split("_")
        ): (
            tuple(
                ShapeMeasurementFeatureSchema.MeasurementFeature.SURFACE_AREA.feature_family().split("_")
            ),
        ),
    }

    def table_source_image_name(
        self,
        measurement_images: tuple[CellProfilerMeasurementImage, ...],
        source_image_name: str | None,
    ) -> str | None:
        """AreaShape rows are object-owned, not image-source-owned."""
        del measurement_images, source_image_name
        return None

    @classmethod
    def project_measurement_record_rows(
        cls,
        rows: ColumnarRows,
        *,
        source_image_name: str | None,
    ) -> ColumnarRows:
        """Project declared shape fields to their CellProfiler category."""
        del source_image_name
        declared_fields = frozenset(cls.measurement_all_field_names())
        undeclared_fields = tuple(
            field_spec.name
            for field_spec in rows.fields
            if field_spec.name not in declared_fields
            and field_spec.name not in MeasurementRowAxisField.field_names()
        )
        if undeclared_fields:
            raise ValueError(
                f"{cls.__name__} emitted undeclared shape fields {undeclared_fields!r}."
            )
        category = "".join(
            part[:1].upper() + part[1:] for part in cls.measurement_category_prefixes[0]
        )
        feature_fields = declared_fields - MeasurementRowAxisField.field_names()
        projected_field_columns = tuple(
            (
                (
                    FieldSpec(
                        name=f"{category}_{field_spec.name}",
                        dtype=field_spec.dtype,
                        required=field_spec.required,
                    )
                    if field_spec.name in feature_fields
                    else field_spec
                ),
                rows.column_values(field_spec.name),
            )
            for field_spec in rows.fields
        )
        projected_columns = MappingProxyType(
            {field_spec.name: values for field_spec, values in projected_field_columns}
        )
        if len(projected_columns) != len(rows.fields):
            raise ValueError(
                f"{cls.__name__} shape feature projection produced duplicate "
                "field identities."
            )
        return MeasurementProjectedColumnarRows(
            projected_columns,
            fields=tuple(field_spec for field_spec, _values in projected_field_columns),
            declared_object_measurement_domain_covered=(
                rows.covers_declared_object_measurement_domain
            ),
            object_row_identity=rows.object_row_identity,
        )

    zernike_backend_provider = CellProfilerBackendProvider.LEGACY_FAST
    regionprops_backend_provider = CellProfilerBackendProvider.NUMBA
    setting_bindings = (
        SettingToKeywordBinding(
            "Calculate the Zernike features?",
            "calculate_zernikes",
            parse_cellprofiler_bool,
        ),
        SettingToKeywordBinding(
            "Calculate the advanced features?",
            "calculate_advanced",
            parse_cellprofiler_bool,
        ),
    )

    @classmethod
    def postprocess_bound_settings(
        cls, module: ModuleBlock, bound: BoundModuleSettings
    ) -> BoundModuleSettings:
        """Retain the native upgrade default for pre-toggle shape modules."""
        bound = super().postprocess_bound_settings(module, bound)
        revision = module.variable_revision_number
        if (
            revision is not None
            and revision <= 2
            and "calculate_advanced" not in bound.kwargs
        ):
            return bound.with_kwargs({"calculate_advanced": False})
        return bound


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


@dataclass(frozen=True)
class ObjectSizeShapeFeatureArrayOwner(ABC, metaclass=AutoRegisterMeta):
    """Shared AreaShape feature-array invocation policy for backend owners."""

    __registry_key__ = "owner_key"
    __skip_if_no_key__ = True
    owner_key = None
    calculate_advanced: bool
    calculate_zernikes: bool
    shape_backend_provider: BackendProviderInput
    zernike_backend_provider: BackendProviderInput
    regionprops_backend_provider: RegionpropsBackendProviderInput
    feature_source_voxel_spacing: SourceVoxelSpacing = field(
        default_factory=SourceVoxelSpacing,
        kw_only=True,
    )

    def feature_arrays_for_labels(
        self,
        labels: np.ndarray,
        *,
        object_domain: tuple[int, ...] | None = None,
    ) -> ShapeFeatureRows:
        measurement = ObjectSizeShapeFeatureMeasurement(
            labels=np.asarray(labels, dtype=np.int32),
            object_domain=object_domain,
            calculate_advanced=self.calculate_advanced,
            calculate_zernikes=self.calculate_zernikes,
            shape_backend_provider=self.shape_backend_provider,
            zernike_backend_provider=self.zernike_backend_provider,
            regionprops_backend_provider=self.regionprops_backend_provider,
            feature_source_voxel_spacing=self.feature_source_voxel_spacing,
        )
        feature_values, measured_object_ids = measurement.feature_arrays()
        return (
            feature_values,
            measured_object_ids,
            tuple(int(value) for value in measurement.object_indices(labels)),
        )


@dataclass(frozen=True)
class ObjectSizeShapeFeatureMeasurement(ObjectSizeShapeFeatureArrayOwner):
    """Backend-owned CellProfiler AreaShape feature-array measurement."""

    owner_key = "feature_measurement"
    labels: np.ndarray
    object_domain: tuple[int, ...] | None = None

    def object_indices(self, labels: np.ndarray) -> np.ndarray:
        """Return the declared CellProfiler object-index axis."""
        if self.object_domain is not None:
            return np.asarray(self.object_domain, dtype=np.int32)
        return np.arange(
            1,
            int(labels.max(initial=0)) + 1,
            dtype=np.int32,
        )

    def feature_arrays(self) -> ShapeFeatureArrays:
        """Return feature arrays and measured label ids for 2-D or 3-D labels."""
        label_array = np.asarray(self.labels, dtype=np.int32)
        if label_array.ndim == 2:
            return self._feature_arrays_2d(label_array)
        if label_array.ndim == 3:
            return self._feature_arrays_3d(label_array)
        raise ValueError(f"Object labels must be 2D or 3D, got {label_array.ndim}D.")

    def _feature_arrays_2d(self, labels: np.ndarray) -> ShapeFeatureArrays:
        total_started_at = time.perf_counter()
        phase_started_at = time.perf_counter()
        shape_backend = ShapeMeasurementBackendStrategy.for_memory_type(
            backend_provider=self.shape_backend_provider
        )
        runtime_profiler.log(
            "moss_backend_resolution",
            time.perf_counter() - phase_started_at,
            function="measure_object_size_shape",
        )
        phase_started_at = time.perf_counter()
        region_props = LabelRegionPropertiesBackendStrategy.for_memory_type(
            backend_provider=self.regionprops_backend_provider
        ).measure_2d(
            labels,
            include_advanced=self.calculate_advanced,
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
        object_indices = self.object_indices(labels)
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
        if self.calculate_advanced:
            phase_started_at = time.perf_counter()
            features.update(_advanced_2d_features(region_props))
            runtime_profiler.log(
                "moss_advanced_features",
                time.perf_counter() - phase_started_at,
                function="measure_object_size_shape",
            )
        if self.calculate_zernikes:
            phase_started_at = time.perf_counter()
            features.update(
                _zernike_features(
                    labels,
                    measured_labels,
                    backend_provider=self.zernike_backend_provider,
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

    def _feature_arrays_3d(self, labels: np.ndarray) -> ShapeFeatureArrays:
        total_started_at = time.perf_counter()
        capture_array_fixture(
            "measure_object_size_shape_3d_input",
            labels=labels,
            calculate_advanced=np.asarray(self.calculate_advanced),
            calculate_zernikes=np.asarray(self.calculate_zernikes),
        )
        shape_backend = ShapeMeasurementBackendStrategy.for_memory_type(
            backend_provider=self.shape_backend_provider
        )
        features, measured_labels = shape_backend.feature_arrays_3d(
            labels,
            calculate_advanced=self.calculate_advanced,
            spacing=self.feature_source_voxel_spacing.spacing_for_ndim(labels.ndim),
        )
        runtime_profiler.log(
            "moss_features_3d_total",
            time.perf_counter() - total_started_at,
            function="measure_object_size_shape",
            objects=int(measured_labels.size),
        )
        return features, measured_labels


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


measure_object_size_shape.__openhcs_prepare__ = (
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
        for slice_index, labels in enumerate(self.measurement_planes):
            rows.extend(
                self.slice_rows(
                    labels,
                    slice_index,
                )
            )
        return rows

    def slice_rows(
        self, labels: ObjectLabelValue, slice_index: int
    ) -> list[dict[str, object]]:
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
        return self.plane_rows(
            np.asarray(sparse_rows.as_yx_label_array(), dtype=np.int32)
        )

    def slice_stack_rows(
        self, sparse_rows: SparseIJVLabelRows
    ) -> list[dict[str, object]]:
        rows: list[dict[str, object]] = []
        slice_indices = sparse_rows.slice_indices()
        for slice_index in slice_indices:
            slice_ijv = np.asarray(
                sparse_rows.slice(slice_index).as_array(), dtype=np.int32
            )
            for row in self.plane_rows(slice_ijv):
                row[MeasurementRowAxisField.SLICE_INDEX.value] = int(slice_index)
                rows.append(row)
        return rows

    def plane_rows(self, ijv: np.ndarray) -> list[dict[str, object]]:
        object_ids = self.object_ids(ijv)
        rows: list[dict[str, object]] = []
        for object_id in object_ids:
            rows.append(self.object_row(ijv, int(object_id)))
        return rows

    def object_ids(self, ijv: np.ndarray) -> np.ndarray:
        return np.unique(ijv[:, 2]).astype(np.int32, copy=False)

    def object_row(self, ijv: np.ndarray, object_id: int) -> dict[str, object]:
        object_pixels = ijv[ijv[:, 2] == object_id]
        pixel_y = object_pixels[:, 0]
        pixel_x = object_pixels[:, 1]
        min_y = int(pixel_y.min())
        min_x = int(pixel_x.min())
        max_y = int(pixel_y.max()) + 1
        max_x = int(pixel_x.max()) + 1
        local = np.zeros((max_y - min_y, max_x - min_x), dtype=np.int32)
        local[pixel_y - min_y, pixel_x - min_x] = object_id
        feature_values, measured_labels, object_domain = self.feature_arrays_for_labels(
            local,
            object_domain=(object_id,),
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


@dataclass(frozen=True)
class ShapeCoordinateFeatureFields:
    """AreaShape feature fields whose values live in object-label XY coordinates."""

    @staticmethod
    def x_fields() -> tuple[str, ...]:
        return (
            _shape_feature(MeasureObjectSizeShapeModule.MeasurementFeature.CENTER_X),
            _shape_feature(
                MeasureObjectSizeShapeModule.MeasurementFeature.BOUNDING_BOX_MINIMUM_X
            ),
            _shape_feature(
                MeasureObjectSizeShapeModule.MeasurementFeature.BOUNDING_BOX_MAXIMUM_X
            ),
        )

    @staticmethod
    def y_fields() -> tuple[str, ...]:
        return (
            _shape_feature(MeasureObjectSizeShapeModule.MeasurementFeature.CENTER_Y),
            _shape_feature(
                MeasureObjectSizeShapeModule.MeasurementFeature.BOUNDING_BOX_MINIMUM_Y
            ),
            _shape_feature(
                MeasureObjectSizeShapeModule.MeasurementFeature.BOUNDING_BOX_MAXIMUM_Y
            ),
        )

    @classmethod
    def apply_local_patch_offset(
        cls,
        feature_values: dict[str, np.ndarray],
        *,
        local_offset_yx: tuple[int, int],
    ) -> None:
        """Restore coordinates removed by sparse per-object patch extraction."""
        offset_y, offset_x = (int(value) for value in local_offset_yx)
        if offset_x:
            for field in cls.x_fields():
                if field in feature_values:
                    feature_values[field] = (
                        np.asarray(feature_values[field], dtype=float) + offset_x
                    )
        if offset_y:
            for field in cls.y_fields():
                if field in feature_values:
                    feature_values[field] = (
                        np.asarray(feature_values[field], dtype=float) + offset_y
                    )


def _desired_region_properties(dimensions: int, calculate_advanced: bool) -> list[str]:
    if dimensions == 2:
        properties = [
            "label",
            "image",
            "area",
            "perimeter",
            "bbox",
            "bbox_area",
            "major_axis_length",
            "minor_axis_length",
            "orientation",
            "centroid",
            "equivalent_diameter",
            "extent",
            "eccentricity",
            "convex_area",
            "solidity",
            "euler_number",
        ]
        if calculate_advanced:
            properties.extend(
                [
                    "inertia_tensor",
                    "inertia_tensor_eigvals",
                    "moments",
                    "moments_central",
                    "moments_hu",
                    "moments_normalized",
                ]
            )
        return properties
    properties = [
        "label",
        "image",
        "area",
        "centroid",
        "bbox",
        "bbox_area",
        "inertia_tensor_eigvals",
        "extent",
        "equivalent_diameter",
        "euler_number",
    ]
    if calculate_advanced:
        properties.append("solidity")
    return properties




def _first_scalar(value: object) -> float:
    array = np.asarray(value)
    if array.size == 0:
        return 0.0
    return float(array.reshape(-1)[0])

