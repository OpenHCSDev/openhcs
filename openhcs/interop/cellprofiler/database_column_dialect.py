"""CellProfiler database table and column projection rules."""

from __future__ import annotations

from arraypipe.measurements.runtime_measurements import (
    MeasurementScope,
    MeasurementSubject,
)
from arraypipe.payload.field_spec import FieldSpec
from arraypipe.source.source_metadata import (
    SourceMetadataFields,
    SourceMetadataMapping,
)


from openhcs.interop.cellprofiler.database_column_mapping import (
    CellProfilerColumnNameMapping,
    CellProfilerImageAggregateStatistic,
    CellProfilerImageStructuralFieldFamily,
    CellProfilerObjectCoreMeasurementFeature,
)
from openhcs.interop.cellprofiler.measurement_scope import CELLPROFILER_SCOPE_NAMES

from collections.abc import Iterator, Sequence
from dataclasses import dataclass, replace
from pathlib import Path
from openhcs.interop.cellprofiler.source_metadata import (
    CellProfilerSourceMetadataField,
)


_OBJECT_LOCATION_AXES: tuple[str, ...] = ("X", "Y", "Z")


@dataclass(frozen=True, slots=True)
class SourceImageColumnDialect:
    """CellProfiler database column projections bound to one source image name."""

    source_image_name: str

    def __post_init__(self) -> None:
        object.__setattr__(
            self,
            "source_image_name",
            CellProfilerDatabaseColumnDialect._required(
                self.source_image_name,
                "source_image_name",
            ),
        )

    def path_field(self) -> FieldSpec:
        return FieldSpec(
            "Image_"
            f"{CellProfilerImageStructuralFieldFamily.PATH_NAME.qualified_name(self.source_image_name)}",
            str,
            required=False,
        )

    def file_field(self) -> FieldSpec:
        return FieldSpec(
            "Image_"
            f"{CellProfilerImageStructuralFieldFamily.FILE_NAME.qualified_name(self.source_image_name)}",
            str,
            required=False,
        )

    def feature_field(self, field_spec: FieldSpec) -> FieldSpec:
        return replace(
            field_spec,
            name=f"Image_{field_spec.name}_{self.source_image_name}",
        )

    def thumbnail_field(self) -> FieldSpec:
        return FieldSpec(
            f"Image_Thumbnail_{self.source_image_name}",
            bytes,
            required=False,
        )

    def file_values(self, source_path: Path) -> dict[str, str]:
        """Project this named source identity without reading its image pixels."""
        return {
            self.path_field().name: str(source_path.parent),
            self.file_field().name: source_path.name,
        }


@dataclass(frozen=True, slots=True)
class SubjectColumnDialect:
    """CellProfiler database column projections bound to one measurement subject."""

    dialect: CellProfilerDatabaseColumnDialect
    subject: MeasurementSubject

    def _required_object_name(self) -> str:
        return CellProfilerDatabaseColumnDialect._required(
            self.subject.object_name or "",
            "subject.object_name",
        )

    def object_id_field(self) -> FieldSpec:
        object_name = self._required_object_name()
        return FieldSpec(
            f"{object_name}_{CellProfilerObjectCoreMeasurementFeature.OBJECT_NUMBER.value}",
            int,
            required=True,
        )

    def measurement_field(self, field_spec: FieldSpec) -> FieldSpec:
        if self.subject.scope.is_sample:
            raw_name = f"Image_{field_spec.name}"
        elif self.subject.scope.is_object:
            raw_name = f"{self._required_object_name()}_{field_spec.name}"
        elif self.subject.scope.is_run:
            raw_name = field_spec.name
        else:
            raise ValueError(
                "CellProfiler measurement fields require image, object, or "
                f"experiment scope, got {self.subject.scope.value!r}."
            )
        return replace(field_spec, name=raw_name)

    def source_measurement_field(self, external_field: FieldSpec) -> FieldSpec:
        """Invert one exact external measurement field for this bound subject."""
        raw_name = self.dialect.source_name(external_field.name)
        if raw_name == self.dialect.image_id_field().name:
            return replace(external_field, name=raw_name)
        if self.subject.scope.is_object and raw_name == self.object_id_field().name:
            return replace(
                external_field,
                name=CellProfilerObjectCoreMeasurementFeature.OBJECT_NUMBER.value,
            )
        if self.subject.scope.is_sample:
            aggregate_statistic = CellProfilerImageAggregateStatistic.for_field_name(
                raw_name
            )
            if aggregate_statistic is not None:
                object_field = replace(
                    external_field,
                    name=raw_name[len(aggregate_statistic.field_prefix) :],
                )
                if not object_field.name:
                    raise ValueError(
                        f"CellProfiler aggregate field {external_field.name!r} has "
                        "no object feature name."
                    )
                if (
                    self.dialect.image_aggregate_field(
                        aggregate_statistic,
                        object_field,
                    ).name
                    != raw_name
                ):
                    raise ValueError(
                        "CellProfiler aggregate field does not round-trip through "
                        f"the database dialect: {external_field.name!r}."
                    )
                return replace(external_field, name=raw_name)

        if self.subject.scope.is_sample:
            prefix = "Image_"
        elif self.subject.scope.is_object:
            prefix = f"{self._required_object_name()}_"
        elif self.subject.scope.is_run:
            prefix = ""
        else:
            raise ValueError(
                "CellProfiler measurement fields require image, object, or "
                f"experiment scope, got {self.subject.scope.value!r}."
            )
        if prefix and not raw_name.startswith(prefix):
            raise ValueError(
                f"CellProfiler field {external_field.name!r} is not owned by "
                f"measurement subject {self.subject.name!r}."
            )
        source_field = replace(external_field, name=raw_name[len(prefix) :])
        if not source_field.name:
            raise ValueError(
                f"CellProfiler field {external_field.name!r} has no feature name."
            )
        projected_name = self.measurement_field(source_field).name
        if projected_name != raw_name:
            raise ValueError(
                "CellProfiler measurement field does not round-trip through the "
                f"database dialect: {external_field.name!r}."
            )
        return source_field

    def object_location_field(self, axis_name: str) -> FieldSpec:
        object_name = self._required_object_name()
        normalized_axis = axis_name.strip().upper()
        if normalized_axis not in _OBJECT_LOCATION_AXES:
            raise ValueError(
                f"CellProfiler object location axis must be X, Y, or Z; got {axis_name!r}."
            )
        return FieldSpec(
            f"{object_name}_Location_Center_{normalized_axis}",
            float,
            required=False,
        )


@dataclass(frozen=True, slots=True)
class TableColumnDialect:
    """CellProfiler database table-subject inversion bound to one table name."""

    dialect: CellProfilerDatabaseColumnDialect
    table_name: str

    def image_subject(self, image_id_field_name: str) -> MeasurementSubject:
        """Invert an exact CPA image-table declaration into its subject."""

        subject = MeasurementSubject(
            MeasurementScope.SAMPLE,
            CELLPROFILER_SCOPE_NAMES[MeasurementScope.SAMPLE],
        )
        expected_table = self.dialect.image_table_name()
        expected_image_id = self.dialect.image_id_field().name
        if (
            self.table_name != expected_table
            or self.dialect.source_name(image_id_field_name) != expected_image_id
        ):
            raise ValueError(
                "CellProfiler CPA image declaration does not round-trip through "
                "the database dialect: "
                f"table={self.table_name!r}, image_id={image_id_field_name!r}, "
                f"expected_table={expected_table!r}, "
                f"expected_image_id={expected_image_id!r}."
            )
        return subject

    def object_subject(
        self,
        object_id_field_name: str,
    ) -> MeasurementSubject | None:
        """Invert an exact CPA object-table declaration into its subject."""

        raw_object_id = self.dialect.source_name(object_id_field_name)
        combined_object_id = self.dialect.combined_object_id_field().name
        if raw_object_id == combined_object_id:
            expected_table = self.dialect.combined_object_table_name()
            if self.table_name != expected_table:
                raise ValueError(
                    "CellProfiler CPA combined-object declaration does not "
                    "round-trip through the database dialect: "
                    f"table={self.table_name!r}, object_id={object_id_field_name!r}, "
                    f"expected_table={expected_table!r}, "
                    f"expected_object_id={combined_object_id!r}."
                )
            return None

        suffix = f"_{CellProfilerObjectCoreMeasurementFeature.OBJECT_NUMBER.value}"
        if not raw_object_id.endswith(suffix):
            raise ValueError(
                "CellProfiler object id field does not match the declared core "
                f"object-number feature: {object_id_field_name!r}."
            )
        object_name = self.dialect._required(
            raw_object_id[: -len(suffix)],
            "object_id object name",
        )
        subject = MeasurementSubject(
            MeasurementScope.OBJECT,
            object_name,
            id_field=CellProfilerObjectCoreMeasurementFeature.OBJECT_NUMBER.value,
        )
        expected_table = self.dialect.object_table_name(object_name)
        expected_object_id = self.dialect.for_subject(subject).object_id_field().name
        if self.table_name != expected_table or raw_object_id != expected_object_id:
            raise ValueError(
                "CellProfiler CPA object declaration does not round-trip through "
                "the database dialect: "
                f"table={self.table_name!r}, object_id={object_id_field_name!r}, "
                f"expected_table={expected_table!r}, "
                f"expected_object_id={expected_object_id!r}."
            )
        return subject


@dataclass(frozen=True, slots=True)
class CellProfilerDatabaseColumnDialect:
    """Construct and finally map CellProfiler/CPA database names."""

    table_prefix: str = ""
    column_name_mapping: CellProfilerColumnNameMapping | None = None

    @staticmethod
    def structural_field_prefixes() -> Iterator[str]:
        """Return exact raw prefixes for CellProfiler image-table structure."""

        return (
            family.field_prefix for family in CellProfilerImageStructuralFieldFamily
        )

    def with_column_names(
        self,
        source_names: Sequence[str],
        maximum_length: int,
    ) -> CellProfilerDatabaseColumnDialect:
        """Bind this dialect to the complete raw schema name mapping."""

        return replace(
            self,
            column_name_mapping=CellProfilerColumnNameMapping(
                maximum_length=maximum_length,
                source_names=tuple(source_names),
            ),
        )

    def render_name(self, raw_name: str) -> str:
        """Apply only the final shortening/collision mapping to a raw CP name."""

        if self.column_name_mapping is None:
            return raw_name
        return self.column_name_mapping.render(raw_name)

    def source_name(self, external_name: str) -> str:
        """Invert final database-name rendering against the bound schema."""

        if self.column_name_mapping is None:
            return external_name
        return self.column_name_mapping.source(external_name)

    def ordered_measurement_fields(
        self,
        fields: Sequence[FieldSpec],
        primary_key: Sequence[FieldSpec] = (),
    ) -> tuple[FieldSpec, ...]:
        """Apply CellProfiler's image/object measurement field order."""

        declared = FieldSpec.merge_exact(
            (tuple(fields),),
            context="CellProfiler measurement fields",
        )
        primary = tuple(field for field in primary_key if field in declared)
        primary_names = frozenset(field.name for field in primary)
        return (
            *primary,
            *sorted(
                (field for field in declared if field.name not in primary_names),
                key=lambda field: self.render_name(field.name),
            ),
        )

    @staticmethod
    def ordered_fields(
        fields: Sequence[FieldSpec],
        primary_key: Sequence[FieldSpec] = (),
    ) -> tuple[FieldSpec, ...]:
        declared = FieldSpec.merge_exact(
            (tuple(fields),),
            context="CellProfiler projected fields",
        )
        primary = tuple(field for field in primary_key if field in declared)
        primary_names = frozenset(field.name for field in primary)
        return (
            *primary,
            *(field for field in declared if field.name not in primary_names),
        )

    @staticmethod
    def source_metadata_defaults() -> dict[str, object]:
        """Return CellProfiler's source-plane metadata default values."""

        return CellProfilerSourceMetadataField.static_defaults()

    @staticmethod
    def source_metadata_items(
        metadata: SourceMetadataMapping,
    ) -> dict[str, object]:
        """Project original extraction fields from declared source metadata."""
        return dict(SourceMetadataFields.declared_items(metadata))

    @staticmethod
    def source_file_location_values(
        source_path: Path,
    ) -> dict[str, object]:
        """Project the declared source path as a CellProfiler file-location field."""
        return {
            CellProfilerSourceMetadataField.FILE_LOCATION.field_name: (
                source_path.as_uri()
                if source_path.is_absolute()
                else str(source_path)
            )
        }

    @staticmethod
    def source_acquisition_values(
        metadata: SourceMetadataMapping,
    ) -> dict[str, object]:
        """Project declared acquisition components, never absent axes.

        A represented multi-value domain is not a single acquisition coordinate.
        This is distinct from the original extraction-field namespace.
        """
        return {
            component.name: (
                SourceMetadataFields.canonical_component_value(
                    component,
                    domain[0],
                )
                if len(domain) == 1
                else None
            )
            for component, domain in SourceMetadataFields.component_domains(
                metadata
            ).items()
        }

    @staticmethod
    def for_source_image(source_image_name: str) -> SourceImageColumnDialect:
        """Bind column projections to one named CellProfiler source image."""
        return SourceImageColumnDialect(source_image_name)

    def for_subject(self, subject: MeasurementSubject) -> SubjectColumnDialect:
        """Bind column projections to one declared measurement subject."""
        return SubjectColumnDialect(self, subject)

    def for_table(self, table_name: str) -> TableColumnDialect:
        """Bind table-subject inversion to one declared CPA table name."""
        return TableColumnDialect(self, table_name)

    def image_table_name(self) -> str:
        return f"{self.table_prefix}Per_Image"

    @classmethod
    def from_image_table(cls, table_name: str) -> CellProfilerDatabaseColumnDialect:
        """Invert an exact CPA image-table name into its database dialect."""

        declared_table = cls._required(table_name, "image table name")
        unprefixed_table = cls().image_table_name()
        if not declared_table.endswith(unprefixed_table):
            raise ValueError(
                "CellProfiler CPA image table does not declare the canonical "
                f"{unprefixed_table!r} suffix: {table_name!r}."
            )
        dialect = cls(table_prefix=declared_table[: -len(unprefixed_table)])
        if dialect.image_table_name() != declared_table:
            raise ValueError(
                "CellProfiler CPA image table does not round-trip through the "
                f"database dialect: {table_name!r}."
            )
        return dialect

    def object_table_name(self, object_name: str) -> str:
        self._require_name(object_name, "object_name")
        return f"{self.table_prefix}Per_{object_name}"

    def combined_object_table_name(self) -> str:
        """Return CellProfiler's single-table object export name."""

        return f"{self.table_prefix}Per_Object"

    def relationship_table_name(self, relationship_name: str) -> str:
        self._require_name(relationship_name, "relationship_name")
        return f"{self.table_prefix}{relationship_name}"

    @staticmethod
    def image_id_field() -> FieldSpec:
        return FieldSpec("ImageNumber", int, required=True)

    @staticmethod
    def combined_object_id_field() -> FieldSpec:
        return FieldSpec("ObjectNumber", int, required=True)

    @staticmethod
    def metadata_field(field_spec: FieldSpec) -> FieldSpec:
        return replace(field_spec, name=f"Image_Metadata_{field_spec.name}")

    @staticmethod
    def group_field(group_name: str) -> FieldSpec:
        required_name = CellProfilerDatabaseColumnDialect._required(
            group_name,
            "group_name",
        )
        return FieldSpec(
            "Image_"
            f"{CellProfilerImageStructuralFieldFamily.GROUP.qualified_name(required_name)}",
            int,
            required=False,
        )

    @staticmethod
    def object_location_axis_names() -> tuple[str, ...]:
        """Return declared CellProfiler object-location coordinate axes."""
        return _OBJECT_LOCATION_AXES

    @staticmethod
    def image_aggregate_field(
        statistic: CellProfilerImageAggregateStatistic,
        object_field: FieldSpec,
    ) -> FieldSpec:
        if not isinstance(statistic, CellProfilerImageAggregateStatistic):
            raise TypeError(
                "CellProfiler image aggregates require "
                "CellProfilerImageAggregateStatistic, got "
                f"{type(statistic).__name__}."
            )
        return FieldSpec(
            f"{statistic.field_prefix}{object_field.name}",
            float,
            required=False,
        )

    @staticmethod
    def _required(value: str, field_name: str) -> str:
        stripped = value.strip()
        if stripped:
            return stripped
        raise ValueError(f"CellProfiler field projection requires {field_name}.")

    @classmethod
    def _require_name(cls, value: str, field_name: str) -> None:
        cls._required(value, field_name)
