from __future__ import annotations

from arraypipe.artifacts.payload_kinds import ImageArtifactType
from arraypipe.artifacts.specs import ArtifactSpec, ArtifactSpecCollection
from arraypipe.measurements.concatenated_columnar_rows import ConcatenatedColumnarRows
from arraypipe.measurements.measurement_sparse_columnar_rows import MeasurementSparseColumnarRows
from arraypipe.measurements.runtime_measurements import MeasurementRowAxisField
from arraypipe.payload.runtime_plane_projection import as_runtime_value
from arraypipe.payload.runtime_image_values import ImagePayloadMetadata
from arraypipe.payload.runtime_tabular_values import ColumnarRows

from openhcs.interop.cellprofiler.runtime.measurement_recording import CellProfilerMeasurementTableModule
from openhcs.interop.cellprofiler.runtime.measurement_rows import measurement_table_rows
from openhcs.interop.cellprofiler.runtime.output_record_request import CellProfilerOutputRecordRequest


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
