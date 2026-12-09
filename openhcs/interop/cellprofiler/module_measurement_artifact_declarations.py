from __future__ import annotations


from openhcs.core.measurements.measurement_row_materialization import MeasurementProjectedColumnarRows
from openhcs.core.measurements.measurement_row_values import is_structural_missing_measurement_cell
from openhcs.core.measurements.runtime_measurements import (
    MeasurementRowAxisField,
    RuntimeMeasurementFeature,
)
from openhcs.core.measurements.wide_measurement_accumulator import wide_measurement_feature_columns
from openhcs.core.payload.field_spec import FieldSpec
from openhcs.core.payload.runtime_tabular_values import ColumnarRows
from openhcs.interop.cellprofiler.module_declarations import CellProfilerModule


class SourceQualifiedMeasurementFeatureModule(CellProfilerModule):
    """Trait for modules whose emitted measurement features include source names."""

    @classmethod
    def source_qualified_measurement_feature_types(
        cls,
    ) -> tuple[type[RuntimeMeasurementFeature], ...]:
        """Return finite module-owned feature enums carrying source identity."""

        return cls.measurement_feature_types()

    @classmethod
    def declared_source_qualified_measurement_feature_family_parts(
        cls,
    ) -> tuple[tuple[str, ...], ...]:
        """Declare every module-owned feature family as source-qualified."""

        families = cls.declared_measurement_feature_family_parts()
        if not families:
            raise TypeError(
                f"{cls.__name__} must declare at least one measurement feature "
                "family to use SourceQualifiedMeasurementFeatureModule."
            )
        return families

    @classmethod
    def source_qualified_measurement_category(cls) -> str:
        """Return the canonical CP category declared first by the module."""
        if not cls.measurement_category_prefixes:
            raise TypeError(
                f"{cls.__name__} must declare a measurement category prefix."
            )
        return "".join(
            part[:1].upper() + part[1:] for part in cls.measurement_category_prefixes[0]
        )

    @classmethod
    def source_qualified_feature_name(
        cls,
        field_name: str,
        source_image_name: str,
    ) -> str:
        """Resolve one exact raw field through module-owned feature members."""
        features = tuple(
            feature
            for feature_type in cls.source_qualified_measurement_feature_types()
            for feature in feature_type
        )
        exact_names = {
            "_".join(
                (
                    cls.source_qualified_measurement_category(),
                    feature.value,
                    source_image_name,
                )
            ): feature
            for feature in features
        }
        if field_name in exact_names:
            return field_name
        matches = tuple(
            feature
            for feature in features
            if feature.measurement_row_field_name == field_name
        )
        if len(matches) != 1:
            raise ValueError(
                f"{cls.__name__} requires exactly one measurement feature for raw "
                f"field {field_name!r}, got {[feature.value for feature in matches]!r}."
            )
        return "_".join(
            (
                cls.source_qualified_measurement_category(),
                matches[0].value,
                source_image_name,
            )
        )


class SourceQualifiedWideMeasurementRowsModule(
    SourceQualifiedMeasurementFeatureModule,
):
    """Project raw wide rows using the module's source-qualified feature schema."""

    def __init_subclass__(cls, **kwargs: object) -> None:
        super().__init_subclass__(**kwargs)
        if cls.__dict__.get("module_name") is None:
            return
        projection_types = cls.measurement_row_projection_types()
        if projection_types:
            raise TypeError(
                f"{cls.__name__} cannot combine wide source-qualified field "
                "projection with module-owned measurement row projectors "
                f"{tuple(projection_type.__qualname__ for projection_type in projection_types)!r}."
            )

    @classmethod
    def project_measurement_record_rows(
        cls,
        rows: ColumnarRows,
        *,
        source_image_name: str,
    ) -> ColumnarRows:
        """Project wide raw fields to exact source-qualified CP features."""
        from types import MappingProxyType


        if not isinstance(rows, ColumnarRows):
            raise TypeError(
                f"{cls.__name__} requires schema-bearing ColumnarRows, "
                f"got {type(rows).__name__}."
            )
        columns = MappingProxyType(
            {str(column): rows.column_values(str(column)) for column in rows.columns}
        )
        feature_columns = wide_measurement_feature_columns(columns)
        if not feature_columns:
            return rows
        source_field = MeasurementRowAxisField.SOURCE_IMAGE_NAME.value
        source_names = tuple(
            dict.fromkeys(
                str(value)
                for value in columns.get(source_field, ())
                if value is not None
                and not is_structural_missing_measurement_cell(value)
                and str(value)
            )
        )
        if not source_names and source_image_name:
            source_names = (source_image_name,)
        if len(source_names) != 1:
            raise ValueError(
                f"{cls.__name__} requires one exact source image for wide "
                f"measurement fields, got {source_names!r}."
            )
        source_image_name = source_names[0]
        feature_field_names = frozenset(
            field_name for field_name, _values in feature_columns
        )
        projected_columns = {
            (
                cls.source_qualified_feature_name(field_name, source_image_name)
                if field_name in feature_field_names
                else field_name
            ): values
            for field_name, values in columns.items()
        }
        if len(projected_columns) != len(columns):
            raise ValueError(
                f"{cls.__name__} source-qualified feature projection produced "
                "duplicate field identities."
            )
        projected_fields = tuple(
            FieldSpec(
                (
                    cls.source_qualified_feature_name(field.name, source_image_name)
                    if field.name in feature_field_names
                    else field.name
                ),
                dtype=field.dtype,
                required=field.required,
            )
            for field in rows.fields
        )
        return MeasurementProjectedColumnarRows(
            MappingProxyType(projected_columns),
            fields=projected_fields,
            declared_object_measurement_domain_covered=(
                rows.covers_declared_object_measurement_domain
            ),
            object_row_identity=rows.object_row_identity,
        )
