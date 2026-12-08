"""Generic CellProfiler measurement-table declarations."""

from __future__ import annotations

from openhcs.core.artifacts.kinds import ImageArtifactType
from openhcs.core.measurements.concatenated_columnar_rows import ConcatenatedColumnarRows
from openhcs.core.measurements.measurement_sparse_columnar_rows import MeasurementSparseColumnarRows
from openhcs.core.source.source_plane_alignment import SourcePlaneIdentitySequenceAlignment
from openhcs.interop.cellprofiler.measurement_scope import CELLPROFILER_SCOPE_NAMES
from abc import ABC
from typing import ClassVar

from openhcs.core.measurements.runtime_measurements import (
    MeasurementScope,
    MeasurementRowAxisField,
    MeasurementSubject,
)
from openhcs.core.measurements.measurement_row_materialization import (
    MeasurementProjectedColumnarRows,
    MeasurementRowsAxisProjection,
)
from openhcs.core.payload.runtime_image_values import ImagePayloadMetadata
from openhcs.core.measurements.runtime_measurements import MeasurementTable
from openhcs.core.payload.runtime_tabular_values import ColumnarRows
from openhcs.core.source.source_image_provenance import SourceImageProvenance
from openhcs.core.payload.runtime_image_values import as_runtime_value

from openhcs.core.artifacts.specs import ArtifactSpec, ArtifactSpecCollection
from openhcs.interop.cellprofiler.runtime.measurement_rows import (
    CellProfilerResultMeasurementRows,
    measurement_table_rows,
)
from openhcs.interop.cellprofiler.runtime.measurement_source_names import (
    measurement_source_name_for_specs,
)
from openhcs.interop.cellprofiler.runtime.output_record_request import (
    CellProfilerOutputRecordRequest,
)


class CellProfilerMeasurementTableModule(ABC):
    """Generic measurement-table assembly contract for module declarations."""

    measurement_record_excluded_fields: ClassVar[frozenset[str]] = frozenset()

    @classmethod
    def measurement_table(
        cls, request: CellProfilerOutputRecordRequest
    ) -> MeasurementTable:
        rows = cls.measurement_record_rows(request)
        object_name = cls.measurement_record_object_name(request, rows)
        source_image_name = cls.measurement_record_source_image_name(request, rows)
        source_metadata = cls.measurement_record_source_metadata(request, rows)
        rows = cls.prepare_measurement_record_rows(
            rows,
            source_image_name=source_image_name,
        )
        source_image_name = cls.answer_clear_source_when_rows_declare_object_name(rows, source_image_name)
        subject = (
            MeasurementSubject(MeasurementScope.OBJECT, object_name)
            if object_name is not None
            else MeasurementSubject(
                MeasurementScope.SAMPLE,
                source_image_name
                or CELLPROFILER_SCOPE_NAMES[MeasurementScope.SAMPLE].casefold(),
            )
        )
        return cls.build_measurement_table(
            name=request.spec.name,
            rows=rows,
            subject=subject,
            source_image_name=source_image_name,
            source_metadata=source_metadata,
        )

    @classmethod
    def prepare_measurement_record_rows(
        cls,
        rows: ColumnarRows,
        *,
        source_image_name: str | None,
    ) -> ColumnarRows:
        """Apply module-owned row semantics before field materialization."""
        rows = cls.filter_measurement_record_rows(rows)
        return cls.project_measurement_record_rows(
            rows,
            source_image_name="" if source_image_name is None else source_image_name,
        )

    @classmethod
    def project_measurement_record_rows(
        cls,
        rows: ColumnarRows,
        *,
        source_image_name: str,
    ) -> ColumnarRows:
        """Project producer-owned feature identities into emitted rows."""
        del cls, source_image_name
        return rows

    @classmethod
    def build_measurement_table(
        cls,
        *,
        name: str,
        rows: ColumnarRows,
        subject: MeasurementSubject,
        source_image_name: str | None,
        source_metadata: ImagePayloadMetadata,
    ) -> MeasurementTable:
        """Build one canonical module-owned native measurement table."""
        rows, source_provenance = cls.measurement_rows_and_source_provenance(
            rows,
            source_metadata,
        )
        return MeasurementTable(
            name=name,
            rows=rows,
            source_image_name=source_image_name,
            subject=subject,
            measurement_feature_owner=cls,
            source_provenance=source_provenance,
        )

    @classmethod
    def measurement_record_rows(
        cls, request: CellProfilerOutputRecordRequest
    ) -> ColumnarRows:
        row_batches = []
        for projection_type in cls.measurement_row_projection_types():
            row_batches.append(projection_type.for_request(cls, request).rows())
        if not row_batches:
            return MeasurementSparseColumnarRows.from_rows((), fields=())
        if len(row_batches) == 1:
            return row_batches[0]
        return ConcatenatedColumnarRows(tuple(row_batches))

    @classmethod
    def complete_table_measurement_rows(
        cls,
        request: CellProfilerOutputRecordRequest,
        rows: ColumnarRows,
    ) -> ColumnarRows:
        """Return raw table rows unchanged unless the module declares completion."""
        del cls, request
        return rows

    @classmethod
    def filter_measurement_record_rows(
        cls,
        rows: ColumnarRows,
    ) -> ColumnarRows:
        """Remove module-declared backend-only fields before CP materialization."""
        excluded_fields = cls.measurement_record_excluded_fields
        if not excluded_fields:
            return rows
        retained_fields = tuple(
            field for field in rows.fields if field.name not in excluded_fields
        )
        return MeasurementProjectedColumnarRows(
            {field.name: rows.column_values(field.name) for field in retained_fields},
            fields=retained_fields,
            declared_object_measurement_domain_covered=(
                rows.covers_declared_object_measurement_domain
            ),
            object_row_identity=rows.object_row_identity,
        )

    @classmethod
    def measurement_row_projection_types(
        cls,
    ) -> tuple[type[CellProfilerResultMeasurementRows], ...]:
        return tuple(
            dict.fromkeys(
                projection_type
                for owner_type in cls.__mro__
                for projection_type in owner_type.__dict__.values()
                if isinstance(projection_type, type)
                and issubclass(projection_type, CellProfilerResultMeasurementRows)
                and projection_type is not CellProfilerResultMeasurementRows
            )
        )

    @classmethod
    def measurement_record_object_name(
        cls, request: CellProfilerOutputRecordRequest, rows: ColumnarRows
    ) -> str | None:
        del rows
        return cls.runtime_object_measurement_row_policy().table_object_owner(
            request.callable_contract.artifact_inputs.specs
        )

    @classmethod
    def measurement_record_source_image_name(
        cls, request: CellProfilerOutputRecordRequest, rows: ColumnarRows
    ) -> str | None:
        del rows
        primary_image_inputs = cls.primary_image_inputs(
            request.callable_contract,
            request.callable_contract.artifact_inputs.specs,
        )
        current_source_name = request.source.source_image_name
        declared_source_names = frozenset(spec.name for spec in primary_image_inputs)
        source_image_name = (
            current_source_name
            if current_source_name in declared_source_names
            else measurement_source_name_for_specs(primary_image_inputs)
        )
        return source_image_name

    @classmethod
    def measurement_record_source_metadata(
        cls, request: CellProfilerOutputRecordRequest, rows: ColumnarRows
    ) -> ImagePayloadMetadata:
        del cls, rows
        return request.source.composed_source_metadata(
            (request.source,)
        ) or as_runtime_value(request.source.payload).image_metadata

    @staticmethod
    def rows_only_declare_object_name(rows: ColumnarRows) -> bool:
        object_field = MeasurementRowAxisField.OBJECT_NAME.value
        if object_field not in {field.name for field in rows.fields}:
            return False
        return rows.row_count() > 0 and all(
            object_field in row for row in rows.iter_row_mappings()
        )

    @staticmethod
    def measurement_rows_and_source_provenance(
        rows: ColumnarRows,
        source_metadata: ImagePayloadMetadata,
    ) -> tuple[ColumnarRows, SourceImageProvenance]:
        """Keep row slice indexes local to the table's source-plane axis."""
        source_plane_count = source_metadata.source_provenance.source_plane_count
        if source_plane_count <= 1:
            return rows, source_metadata.source_provenance
        row_projection = MeasurementRowsAxisProjection.from_rows(rows)
        slice_indices = row_projection.present_axis_values(
            MeasurementRowAxisField.SLICE_INDEX.value
        )
        if len(slice_indices) != 1:
            return rows, source_metadata.source_provenance
        slice_index = slice_indices[0]
        if slice_index >= source_plane_count:
            raise ValueError(
                f"Measurement slice_index {slice_index} exceeds source plane count "
                f"{source_plane_count}."
            )
        projected_rows = row_projection.remap_runtime_slice_indices({slice_index: 0})
        if not isinstance(projected_rows, ColumnarRows):
            raise TypeError(
                "Columnar measurement rows must remain columnar after projection."
            )
        return (
            projected_rows,
            source_metadata.for_source_plane(slice_index).source_provenance,
        )

    @classmethod
    def clear_source_when_rows_declare_object_name(cls) -> bool:
        """Return whether row-owned object measurements clear table source context."""
        return True

    @classmethod
    def answer_clear_source_when_rows_declare_object_name(cls, rows, source_image_name):
        """Answer clear_source_when_rows_declare_object_name branch on openhcs.interop.cellprofiler.runtime.measurement_recording.CellProfilerMeasurementTableModule."""
        if cls.rows_only_declare_object_name(rows):
            source_image_name = None
        return source_image_name


class TableMeasurementRecordRowsMixin(CellProfilerMeasurementTableModule):
    """Adds raw CellProfiler measurement table rows."""

    @classmethod
    def measurement_record_rows(
        cls, request: CellProfilerOutputRecordRequest
    ) -> ColumnarRows:
        rows = (
            MeasurementSparseColumnarRows.from_rows((), fields=())
            if cls.measurement_row_projection_types()
            else measurement_table_rows(request.output_value)
        )
        rows = cls.complete_table_measurement_rows(request, rows)
        return ConcatenatedColumnarRows(
            (rows, super().measurement_record_rows(request))
        )


class RelationshipMeasurementRecordRowsMixin(CellProfilerMeasurementTableModule):
    """Adds relationship rows derived from the module relationship declaration."""

    @classmethod
    def measurement_record_rows(
        cls, request: CellProfilerOutputRecordRequest
    ) -> ColumnarRows:
        return ConcatenatedColumnarRows(
            (
                cls.relationship_measurement_rows(request).rows(),
                super().measurement_record_rows(request),
            )
        )


class NoObjectNameMeasurementRecordMixin(CellProfilerMeasurementTableModule):
    """Suppresses object ownership for emitted measurement rows."""

    @classmethod
    def measurement_record_object_name(
        cls, request: CellProfilerOutputRecordRequest, rows: ColumnarRows
    ) -> str | None:
        del request, rows
        return None


class PayloadOnlyMeasurementRecordMixin(CellProfilerMeasurementTableModule):
    """Use payload provenance without a table-level source-image owner."""

    @classmethod
    def measurement_record_source_image_name(
        cls, request: CellProfilerOutputRecordRequest, rows: ColumnarRows
    ) -> None:
        del cls, request, rows
        return None


class AnswerClearSourceWhenRowsDeclareObjectNameCellProfilerMeasurementTableModule(CellProfilerMeasurementTableModule):
    """Shared answer_clear_source_when_rows_declare_object_name override beneath CellProfilerMeasurementTableModule."""

    @classmethod
    def clear_source_when_rows_declare_object_name(cls) -> bool:
        """Keep declared payload provenance for row-owned measurements."""
        return False

    @classmethod
    def answer_clear_source_when_rows_declare_object_name(cls, rows, source_image_name):
        return source_image_name


class CurrentPayloadMeasurementRecordMixin(
    AnswerClearSourceWhenRowsDeclareObjectNameCellProfilerMeasurementTableModule,
    PayloadOnlyMeasurementRecordMixin,
):
    """Uses the current runtime payload without an image-source name."""

    @classmethod
    def measurement_record_source_metadata(
        cls, request: CellProfilerOutputRecordRequest, rows: ColumnarRows
    ) -> ImagePayloadMetadata:
        del cls, rows
        return as_runtime_value(request.source.payload).image_metadata


class AnswerClearSourceWhenRowsDeclareObjectNameCurrentPayloadMeasurementRecordMixin(CurrentPayloadMeasurementRecordMixin):
    """Shared answer_clear_source_when_rows_declare_object_name override beneath CurrentPayloadMeasurementRecordMixin."""

    @classmethod
    def answer_clear_source_when_rows_declare_object_name(cls, rows, source_image_name):
        if cls.rows_only_declare_object_name(rows):
            source_image_name = None
        return source_image_name


class ProducedImageMeasurementRecordMixin(CellProfilerMeasurementTableModule):
    """Uses a declared image output as measurement source."""

    @classmethod
    def primary_image_output_spec(
        cls, request: CellProfilerOutputRecordRequest
    ) -> ArtifactSpec | None:

        image_specs = tuple(
            primary
            for spec in request.callable_contract.artifact_outputs.of_artifact_type(ImageArtifactType)
            for primary in spec.as_primary_spec_tuple()
        )
        if not image_specs:
            return None
        if len(image_specs) == 1:
            return image_specs[0]
        raise ValueError(
            f"Produced-image measurement ownership requires exactly one primary image output spec, got {[spec.name for spec in image_specs]!r}."
        )

    @classmethod
    def require_primary_image_output_spec(
        cls,
        request: CellProfilerOutputRecordRequest,
    ) -> ArtifactSpec:
        spec = cls.primary_image_output_spec(request)
        if spec is None:
            raise ValueError("Measurement ownership requires an image output.")
        return spec

    @classmethod
    def measurement_record_source_image_name(
        cls, request: CellProfilerOutputRecordRequest, rows: ColumnarRows
    ) -> str | None:
        del rows
        source_spec = cls.primary_image_output_spec(request)
        return None if source_spec is None else source_spec.name

    @classmethod
    def measurement_record_source_metadata(
        cls, request: CellProfilerOutputRecordRequest, rows: ColumnarRows
    ) -> ImagePayloadMetadata:
        del rows
        source_spec = cls.primary_image_output_spec(request)
        return (request.source.payload
            if source_spec is None
            else request.artifact_output_value(source_spec)).metadata


class ProducedImagePayloadMeasurementRecordMixin(
    PayloadOnlyMeasurementRecordMixin,
    ProducedImageMeasurementRecordMixin,
):
    """Uses a declared image output payload without an image-source name."""


class DeclaredImageOutputPayloadMeasurementRecordMixin(
    PayloadOnlyMeasurementRecordMixin,
):
    """Uses exact declared image-output provenance as measurement context."""

    @classmethod
    def measurement_record_source_metadata(
        cls, request: CellProfilerOutputRecordRequest, rows: ColumnarRows
    ) -> ImagePayloadMetadata:

        del rows
        image_output_specs = tuple(
            primary
            for spec in request.callable_contract.artifact_outputs.of_artifact_type(ImageArtifactType)
            for primary in spec.as_primary_spec_tuple()
        )
        if not image_output_specs:
            raise ValueError(
                f"{cls.__name__} requires at least one declared image output."
            )
        source_payloads = tuple(
            request.artifact_output_value(spec) for spec in image_output_specs
        )
        identity_policy = request.adapter.request.source_binding_plan.image_set_identity_policy()
        identity_axes = tuple(
            payload.metadata.source_provenance.image_set_axis(
                identity_policy
            )
            for payload in source_payloads
        )
        missing_identity_specs = tuple(
            image_output_specs[index].ref()
            for index, identity_axis in enumerate(identity_axes)
            if not identity_axis
        )
        if missing_identity_specs:
            raise ValueError(
                f"{cls.__name__} image outputs do not carry producer-declared "
                f"source identity: {missing_identity_specs!r}."
            )
        unaligned_indexes = SourcePlaneIdentitySequenceAlignment.unaligned_axis_indexes(
            identity_axes
        )
        if unaligned_indexes:
            raise ValueError(
                f"{cls.__name__} image outputs do not share one source image-set "
                "axis: "
                f"reference={image_output_specs[0].ref()!r}; "
                f"unaligned={tuple(image_output_specs[index].ref() for index in unaligned_indexes)!r}."
            )
        source_metadata = ImagePayloadMetadata.compose(
            source_payloads,
            source_metadata=tuple(
                payload.metadata for payload in source_payloads
            ),
        ).collapse_leading_plane_axis()
        return source_metadata


class SourceQualifiedInputPayloadMeasurementRecordMixin(
    AnswerClearSourceWhenRowsDeclareObjectNameCellProfilerMeasurementTableModule,
):
    """Uses the aligned source axis of row-declared input artifacts."""

    @classmethod
    def measurement_record_source_image_name(
        cls, request: CellProfilerOutputRecordRequest, rows: ColumnarRows
    ) -> str | None:
        if cls.measurement_record_source_names(rows):
            return None
        return super().measurement_record_source_image_name(request, rows)

    @staticmethod
    def measurement_record_source_names(rows: ColumnarRows) -> tuple[str, ...]:
        source_field = MeasurementRowAxisField.SOURCE_IMAGE_NAME.value
        return tuple(
            dict.fromkeys(
                str(row_mapping[source_field])
                for row_mapping in rows.iter_row_mappings()
                if source_field in row_mapping
            )
        )

    @classmethod
    def measurement_record_source_metadata(
        cls, request: CellProfilerOutputRecordRequest, rows: ColumnarRows
    ) -> ImagePayloadMetadata:

        source_names = cls.measurement_record_source_names(rows)
        if not source_names:
            return super().measurement_record_source_metadata(request, rows)

        declared_inputs = ArtifactSpecCollection(
            request.callable_contract.artifact_inputs.specs
        )
        source_specs = []
        for source_name in source_names:
            spec = declared_inputs.by_name(source_name)
            if spec is None:
                raise ValueError(
                    f"{cls.__name__} emitted source-qualified measurement rows for "
                    f"{source_name!r}, but no declared input artifact has that name."
                )
            source_specs.append(spec)

        return request.measurement_source_metadata(tuple(source_specs))
