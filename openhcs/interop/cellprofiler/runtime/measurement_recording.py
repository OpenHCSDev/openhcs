"""Generic CellProfiler measurement-table declarations."""

from __future__ import annotations

from arraypipe.measurements.concatenated_columnar_rows import ConcatenatedColumnarRows
from arraypipe.measurements.measurement_row_materialization import (
    MeasurementProjectedColumnarRows,
    MeasurementRowsAxisProjection,
)
from arraypipe.measurements.measurement_sparse_columnar_rows import MeasurementSparseColumnarRows
from arraypipe.measurements.runtime_measurements import (
    MeasurementRowAxisField,
    MeasurementScope,
    MeasurementSubject,
    MeasurementTable,
)
from arraypipe.payload.runtime_plane_projection import as_runtime_value
from arraypipe.payload.runtime_image_values import ImagePayloadMetadata
from arraypipe.payload.runtime_tabular_values import ColumnarRows
from arraypipe.source.source_image_provenance import SourceImageProvenance

from openhcs.interop.cellprofiler.measurement_scope import CELLPROFILER_SCOPE_NAMES
from abc import ABC
from typing import ClassVar


from openhcs.interop.cellprofiler.runtime.measurement_rows import CellProfilerResultMeasurementRows
from openhcs.interop.cellprofiler.runtime.invocation import (
    CellProfilerSourceCollection,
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
        return cls.build_measurement_table(
            name=request.spec.name,
            rows=rows,
            subject=cls.table_subject(object_name, source_image_name),
            source_image_name=source_image_name,
            source_metadata=source_metadata,
        )

    @staticmethod
    def table_subject(
        object_name: str | None, source_image_name: str | None
    ) -> MeasurementSubject:
        """A table owned by one object set measures it; otherwise it measures the image."""
        if object_name is not None:
            return MeasurementSubject(MeasurementScope.OBJECT, object_name)
        return CellProfilerMeasurementTableModule.sample_table_subject(source_image_name)

    @staticmethod
    def sample_table_subject(source_image_name: str | None) -> MeasurementSubject:
        """An image-level table measures its source image, or the default sample scope."""
        return MeasurementSubject(
            MeasurementScope.SAMPLE,
            source_image_name
            or CELLPROFILER_SCOPE_NAMES[MeasurementScope.SAMPLE].casefold(),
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
        return CellProfilerSourceCollection(
            (request.source,)
        ).composed_source_metadata() or as_runtime_value(
            request.source.payload
        ).image_metadata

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
