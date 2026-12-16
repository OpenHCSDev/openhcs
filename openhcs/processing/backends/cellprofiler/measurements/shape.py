"""Shape-measurement backends for CellProfiler-compatible processing."""

from __future__ import annotations

from arraypipe.measurements.measurement_row_materialization import MeasurementProjectedColumnarRows
from arraypipe.measurements.runtime_measurements import (
    MeasurementRowAxisField,
    RuntimeMeasurementFeature,
    RuntimeMeasurementFeatureSemanticMarker,
)
from arraypipe.payload.field_spec import FieldSpec
from arraypipe.payload.runtime_tabular_values import ColumnarRows

from openhcs.interop.cellprofiler.module_object_lineage_declarations import PerObjectMeasurementExecutionModule
from openhcs.interop.cellprofiler.module_setting_coverage import BoundModuleSettings
from openhcs.interop.cellprofiler.parser_models import ModuleBlock
from openhcs.interop.cellprofiler.runtime.measurement_image_requests import CellProfilerMeasurementImage
from openhcs.interop.cellprofiler.runtime.measurement_record_mixins import CurrentPayloadMeasurementRecordMixin
from openhcs.interop.cellprofiler.module_artifact_declarations import ObjectMeasurementInputModule
from openhcs.interop.cellprofiler.module_measurement_features import (
    MeasuredObjectAnchorFeature,
    ObjectLocationFeature,
    ShapeDescriptorFeature,
)
from openhcs.interop.cellprofiler.runtime.object_measurement_row_policies import (
    DeclaredDomainCompactMeasuredObjectMeasurementRowPolicy,
)
from openhcs.interop.cellprofiler.settings_binder import (
    SettingToKeywordBinding,
    parse_cellprofiler_bool,
)
from openhcs.processing.backends.cellprofiler.measurements.zernike_descriptors import (
    ShapeZernikeFeatureAuthority,
)
from openhcs.processing.backends.cellprofiler.shared._backend import CellProfilerBackendProvider



import logging
from types import MappingProxyType


class ZeroFilledShapeFeature(RuntimeMeasurementFeatureSemanticMarker):
    """Shape feature that is zero, not missing, for an empty label below the
    largest measured label."""


class MeasureObjectSizeShapeModule(
    CurrentPayloadMeasurementRecordMixin,
    DeclaredDomainCompactMeasuredObjectMeasurementRowPolicy,
    PerObjectMeasurementExecutionModule,
    ObjectMeasurementInputModule,
    MeasuredObjectAnchorFeature,
    ShapeZernikeFeatureAuthority,
):
    module_name = "MeasureObjectSizeShape"
    function_name = "measure_object_size_shape"
    ignored_settings = ("Select objects to measure", "Select object sets to measure")
    measurement_category_prefixes = (("area", "shape"), ("location",))

    class MeasurementFeature(RuntimeMeasurementFeature):
        """Feature families emitted by MeasureObjectSizeShape."""

        AREA = (
            "Area",
            (),
            (MeasuredObjectAnchorFeature, ShapeDescriptorFeature),
        )
        PERIMETER = ("Perimeter", (), (ShapeDescriptorFeature,))
        VOLUME = ("Volume", (), (ShapeDescriptorFeature,))
        SURFACE_AREA = ("SurfaceArea", (), (ShapeDescriptorFeature,))
        ECCENTRICITY = ("Eccentricity", (), (ShapeDescriptorFeature,))
        SOLIDITY = ("Solidity", (), (ShapeDescriptorFeature,))
        CONVEX_AREA = ("ConvexArea", (), (ShapeDescriptorFeature,))
        EXTENT = ("Extent", (), (ShapeDescriptorFeature,))
        CENTER_X = (
            "Center_X",
            (),
            (
                MeasuredObjectAnchorFeature,
                ShapeDescriptorFeature,
                ObjectLocationFeature,
            ),
        )
        CENTER_Y = (
            "Center_Y",
            (),
            (
                MeasuredObjectAnchorFeature,
                ShapeDescriptorFeature,
                ObjectLocationFeature,
            ),
        )
        CENTER_Z = ("Center_Z", (), (ShapeDescriptorFeature, ObjectLocationFeature))
        BOUNDING_BOX_AREA = ("BoundingBoxArea", (), (ShapeDescriptorFeature,))
        BOUNDING_BOX_VOLUME = ("BoundingBoxVolume", (), (ShapeDescriptorFeature,))
        BOUNDING_BOX_MINIMUM_X = (
            "BoundingBoxMinimum_X",
            (),
            (ShapeDescriptorFeature,),
        )
        BOUNDING_BOX_MAXIMUM_X = (
            "BoundingBoxMaximum_X",
            (),
            (ShapeDescriptorFeature,),
        )
        BOUNDING_BOX_MINIMUM_Y = (
            "BoundingBoxMinimum_Y",
            (),
            (ShapeDescriptorFeature,),
        )
        BOUNDING_BOX_MAXIMUM_Y = (
            "BoundingBoxMaximum_Y",
            (),
            (ShapeDescriptorFeature,),
        )
        BOUNDING_BOX_MINIMUM_Z = (
            "BoundingBoxMinimum_Z",
            (),
            (ShapeDescriptorFeature,),
        )
        BOUNDING_BOX_MAXIMUM_Z = (
            "BoundingBoxMaximum_Z",
            (),
            (ShapeDescriptorFeature,),
        )
        EULER_NUMBER = ("EulerNumber", (), (ShapeDescriptorFeature,))
        FORM_FACTOR = ("FormFactor", (), (ShapeDescriptorFeature,))
        MAJOR_AXIS_LENGTH = ("MajorAxisLength", (), (ShapeDescriptorFeature,))
        MINOR_AXIS_LENGTH = ("MinorAxisLength", (), (ShapeDescriptorFeature,))
        ORIENTATION = ("Orientation", (), (ShapeDescriptorFeature,))
        COMPACTNESS = ("Compactness", (), (ShapeDescriptorFeature,))
        MAXIMUM_RADIUS = (
            "MaximumRadius",
            (),
            (ShapeDescriptorFeature, ZeroFilledShapeFeature),
        )
        MEDIAN_RADIUS = (
            "MedianRadius",
            (),
            (ShapeDescriptorFeature, ZeroFilledShapeFeature),
        )
        MEAN_RADIUS = (
            "MeanRadius",
            (),
            (ShapeDescriptorFeature, ZeroFilledShapeFeature),
        )
        MIN_FERET_DIAMETER = (
            "MinFeretDiameter",
            (),
            (ShapeDescriptorFeature, ZeroFilledShapeFeature),
        )
        MAX_FERET_DIAMETER = (
            "MaxFeretDiameter",
            (),
            (ShapeDescriptorFeature, ZeroFilledShapeFeature),
        )
        EQUIVALENT_DIAMETER = ("EquivalentDiameter", (), (ShapeDescriptorFeature,))
        SPATIAL_MOMENT = ("SpatialMoment", (), (ShapeDescriptorFeature,))
        CENTRAL_MOMENT = ("CentralMoment", (), (ShapeDescriptorFeature,))
        NORMALIZED_MOMENT = ("NormalizedMoment", (), (ShapeDescriptorFeature,))
        HU_MOMENT = ("HuMoment", (), (ShapeDescriptorFeature,))
        INERTIA_TENSOR = ("InertiaTensor", (), (ShapeDescriptorFeature,))
        INERTIA_TENSOR_EIGENVALUES = (
            "InertiaTensorEigenvalues",
            (),
            (ShapeDescriptorFeature,),
        )

        def indexed_name(self, *indices: int) -> str:
            if not indices:
                return self.value
            return "_".join((self.value, *(str(int(index)) for index in indices)))

    zernike_max_order = 9
    standard_2d_features = (
        MeasurementFeature.AREA,
        MeasurementFeature.PERIMETER,
        MeasurementFeature.MAJOR_AXIS_LENGTH,
        MeasurementFeature.MINOR_AXIS_LENGTH,
        MeasurementFeature.ECCENTRICITY,
        MeasurementFeature.ORIENTATION,
        MeasurementFeature.CENTER_X,
        MeasurementFeature.CENTER_Y,
        MeasurementFeature.BOUNDING_BOX_AREA,
        MeasurementFeature.BOUNDING_BOX_MINIMUM_X,
        MeasurementFeature.BOUNDING_BOX_MAXIMUM_X,
        MeasurementFeature.BOUNDING_BOX_MINIMUM_Y,
        MeasurementFeature.BOUNDING_BOX_MAXIMUM_Y,
        MeasurementFeature.FORM_FACTOR,
        MeasurementFeature.EXTENT,
        MeasurementFeature.SOLIDITY,
        MeasurementFeature.COMPACTNESS,
        MeasurementFeature.EULER_NUMBER,
        MeasurementFeature.MAXIMUM_RADIUS,
        MeasurementFeature.MEAN_RADIUS,
        MeasurementFeature.MEDIAN_RADIUS,
        MeasurementFeature.CONVEX_AREA,
        MeasurementFeature.MIN_FERET_DIAMETER,
        MeasurementFeature.MAX_FERET_DIAMETER,
        MeasurementFeature.EQUIVALENT_DIAMETER,
    )
    standard_3d_features = (
        MeasurementFeature.VOLUME,
        MeasurementFeature.SURFACE_AREA,
        MeasurementFeature.MAJOR_AXIS_LENGTH,
        MeasurementFeature.MINOR_AXIS_LENGTH,
        MeasurementFeature.CENTER_X,
        MeasurementFeature.CENTER_Y,
        MeasurementFeature.CENTER_Z,
        MeasurementFeature.BOUNDING_BOX_VOLUME,
        MeasurementFeature.BOUNDING_BOX_MINIMUM_X,
        MeasurementFeature.BOUNDING_BOX_MAXIMUM_X,
        MeasurementFeature.BOUNDING_BOX_MINIMUM_Y,
        MeasurementFeature.BOUNDING_BOX_MAXIMUM_Y,
        MeasurementFeature.BOUNDING_BOX_MINIMUM_Z,
        MeasurementFeature.BOUNDING_BOX_MAXIMUM_Z,
        MeasurementFeature.EXTENT,
        MeasurementFeature.EULER_NUMBER,
        MeasurementFeature.EQUIVALENT_DIAMETER,
    )
    measurement_feature_part_aliases = {
        tuple(MeasurementFeature.AREA.feature_family().split("_")): (
            tuple(MeasurementFeature.VOLUME.feature_family().split("_")),
        ),
        tuple(MeasurementFeature.BOUNDING_BOX_AREA.feature_family().split("_")): (
            tuple(MeasurementFeature.BOUNDING_BOX_VOLUME.feature_family().split("_")),
        ),
        tuple(MeasurementFeature.PERIMETER.feature_family().split("_")): (
            tuple(MeasurementFeature.SURFACE_AREA.feature_family().split("_")),
        ),
    }

    @classmethod
    def measurement_field_names(
        cls,
        *,
        dimensions: int = 2,
        calculate_advanced: bool = True,
        calculate_zernikes: bool = True,
        object_id_field: str = "object_label",
        slice_index_field: str = "slice_index",
    ) -> tuple[str, ...]:
        if dimensions not in (2, 3):
            raise ValueError(
                f"Object shape measurements support 2D/3D, got {dimensions}D."
            )
        fields: list[str] = [slice_index_field, object_id_field]
        if dimensions == 2:
            fields.extend(feature.value for feature in cls.standard_2d_features)
            if calculate_advanced:
                advanced_specs: tuple[
                    tuple[RuntimeMeasurementFeature, range, range | None], ...
                ] = (
                    (cls.MeasurementFeature.SPATIAL_MOMENT, range(3), range(4)),
                    (cls.MeasurementFeature.CENTRAL_MOMENT, range(3), range(4)),
                    (cls.MeasurementFeature.NORMALIZED_MOMENT, range(4), range(4)),
                    (cls.MeasurementFeature.HU_MOMENT, range(7), None),
                    (cls.MeasurementFeature.INERTIA_TENSOR, range(2), range(2)),
                    (cls.MeasurementFeature.INERTIA_TENSOR_EIGENVALUES, range(2), None),
                )
                for feature, rows, columns in advanced_specs:
                    if columns is None:
                        fields.extend(feature.indexed_name(row) for row in rows)
                    else:
                        fields.extend(
                            feature.indexed_name(row, column)
                            for row in rows
                            for column in columns
                        )
            if calculate_zernikes:
                fields.extend(
                    cls.shape_zernike_feature_names(max_order=cls.zernike_max_order)
                )
        else:
            fields.extend(feature.value for feature in cls.standard_3d_features)
            if calculate_advanced:
                fields.append(cls.MeasurementFeature.SOLIDITY.value)
        return tuple(dict.fromkeys(fields))

    @classmethod
    def measurement_all_field_names(
        cls,
        *,
        calculate_advanced: bool = True,
        calculate_zernikes: bool = True,
        object_id_field: str = "object_label",
        slice_index_field: str = "slice_index",
    ) -> tuple[str, ...]:
        return tuple(
            dict.fromkeys(
                (
                    *cls.measurement_field_names(
                        dimensions=2,
                        calculate_advanced=calculate_advanced,
                        calculate_zernikes=calculate_zernikes,
                        object_id_field=object_id_field,
                        slice_index_field=slice_index_field,
                    ),
                    *cls.measurement_field_names(
                        dimensions=3,
                        calculate_advanced=calculate_advanced,
                        calculate_zernikes=calculate_zernikes,
                        object_id_field=object_id_field,
                        slice_index_field=slice_index_field,
                    ),
                )
            )
        )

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


