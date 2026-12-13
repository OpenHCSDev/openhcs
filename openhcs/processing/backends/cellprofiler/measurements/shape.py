"""Shape-measurement backends for CellProfiler-compatible processing."""

from __future__ import annotations

from arraypipe.measurements.measurement_row_materialization import MeasurementProjectedColumnarRows
from arraypipe.measurements.runtime_measurements import MeasurementRowAxisField
from arraypipe.payload.field_spec import FieldSpec
from arraypipe.payload.runtime_tabular_values import ColumnarRows

from openhcs.interop.cellprofiler.module_object_lineage_declarations import PerObjectMeasurementExecutionModule
from openhcs.interop.cellprofiler.module_setting_coverage import BoundModuleSettings
from openhcs.interop.cellprofiler.parser_models import ModuleBlock
from openhcs.interop.cellprofiler.runtime.measurement_image_requests import CellProfilerMeasurementImage
from openhcs.interop.cellprofiler.runtime.measurement_record_mixins import CurrentPayloadMeasurementRecordMixin
from openhcs.processing.backends.cellprofiler.measurements import shape_numba_backend as shape_numba_backend
from openhcs.interop.cellprofiler.module_artifact_declarations import ObjectMeasurementInputModule
from openhcs.interop.cellprofiler.module_measurement_features import MeasuredObjectAnchorFeature
from openhcs.interop.cellprofiler.runtime.object_measurement_row_policies import (
    DeclaredDomainCompactMeasuredObjectMeasurementRowPolicy,
)
from openhcs.interop.cellprofiler.settings_binder import (
    SettingToKeywordBinding,
    parse_cellprofiler_bool,
)
from openhcs.processing.backends.cellprofiler.measurements.shape_module import ShapeMeasurementFeatureSchema
from openhcs.processing.backends.cellprofiler.shared._backend import CellProfilerBackendProvider



import logging
from types import MappingProxyType


class MeasureObjectSizeShapeModule(
    CurrentPayloadMeasurementRecordMixin,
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


