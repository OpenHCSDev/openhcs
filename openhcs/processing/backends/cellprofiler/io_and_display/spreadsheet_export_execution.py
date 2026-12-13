from __future__ import annotations

from collections import OrderedDict
from collections.abc import Mapping
from dataclasses import dataclass, replace
from pathlib import Path
from typing import cast

import numpy as np
from arraypipe.artifact_store.runtime_artifact_batch import RuntimeArtifactBatch
from arraypipe.artifacts.payload_kinds import RelationshipsArtifactType
from arraypipe.callable.callable_declarations import DatasetExecutionScope
from arraypipe.callable.runtime_batch_contracts import RuntimeArtifactPartitionBatchRequest
from arraypipe.callable.runtime_batch_executors import (
    RuntimeBatchExecutionDomain,
    runtime_batch_executor,
    runtime_callable_defaults,
)
from arraypipe.context.processing_context import ExecutingContext
from arraypipe.materialization.csv_outputs import (
    ColumnarCsvOutput,
    RenderedColumnarCsvOutput,
)
from arraypipe.measurements.measurement_row_values import MEASUREMENT_SPARSE_CELL
from arraypipe.measurements.measurement_sparse_columnar_rows import MeasurementSparseColumnarRows
from arraypipe.object_labels.runtime_relationships import (
    ObjectRelationship,
    ObjectRelationshipDeclaration,
)
from arraypipe.payload.field_spec import FieldSpec
from arraypipe.pipeline.function_contracts import (
    execution_scope,
    runtime_bound_parameters,
)

from openhcs.interop.cellprofiler.image_set_numbering import CellProfilerImageSetNumbering
from openhcs.interop.cellprofiler.measurement_dialect import CellProfilerMeasurementDialect
from openhcs.interop.cellprofiler.module_declarations import CellProfilerModule
from openhcs.processing.backends.cellprofiler.io_and_display.spreadsheet_bundle_preparation import (
    _METADATA_TEMPLATE,
    prepare_spreadsheet_bundle,
)
from openhcs.processing.backends.cellprofiler.io_and_display.spreadsheet_option_types import (
    SpreadsheetColumnSelection,
    SpreadsheetDelimiter,
    SpreadsheetNanRepresentation,
)
from openhcs.processing.backends.cellprofiler.io_and_display.spreadsheet_options import SpreadsheetFileSelection
from openhcs.processing.backends.cellprofiler.io_and_display.spreadsheet_tables import (
    _cellprofiler_rows,
    _measurement_subject_name,
    _record_measurement_tables,
)


@dataclass(frozen=True, slots=True)
class SpreadsheetPartitionInvocation:
    """One existing worker invocation with globally admitted image numbering."""

    artifact_batch: RuntimeArtifactBatch
    kwargs: dict[str, object]
    image_numbers: CellProfilerImageSetNumbering
    partition_fields: tuple[str, ...] = (
        CellProfilerMeasurementDialect.row_identity_contract.sample_number_field,
    )
    csv_fields: tuple[FieldSpec, ...] = ()


def _prepare_spreadsheet_partition(
    request: SpreadsheetPartitionInvocation,
) -> dict[str, RenderedColumnarCsvOutput]:
    bundle = prepare_spreadsheet_bundle(
        request.artifact_batch,
        image_numbers=request.image_numbers,
        experiment_tables=(),
        **request.kwargs,
    )
    if request.csv_fields:
        bundle = {
            path: replace(
                output,
                content=MeasurementSparseColumnarRows(
                    {
                        field.name: (
                            output.content.column_values(field.name)
                            if field.name in output.content.columns
                            else np.full(
                                len(output.content),
                                MEASUREMENT_SPARSE_CELL,
                                dtype=object,
                            )
                        )
                        for field in request.csv_fields
                    },
                    fields=request.csv_fields,
                ),
                options=replace(
                    output.options,
                    fields=[field.name for field in request.csv_fields],
                ),
            )
            for path, output in bundle.items()
        }
    return {path: output.realized_for_composition(partition_fields=request.partition_fields)
        for path, output in bundle.items()}


@dataclass(frozen=True)
class _PartitionedSpreadsheetKwargs:
    output_directory: str | Path
    add_filename_prefix: bool
    file_selections: tuple[object, ...]
    filename_prefix: str | None = None
    export_all_measurement_types: bool | None = None
    delimiter: str | None = None

    @classmethod
    def from_mapping(cls, kwargs: Mapping[str, object]) -> _PartitionedSpreadsheetKwargs:
        return cls(
            output_directory=kwargs["output_directory"],
            add_filename_prefix=kwargs["add_filename_prefix"],
            file_selections=kwargs["file_selections"],
            filename_prefix=kwargs.get("filename_prefix"),
            export_all_measurement_types=kwargs.get("export_all_measurement_types"),
            delimiter=kwargs.get("delimiter"),
        )

    def require_filename_prefix(self) -> str:
        if self.filename_prefix is None:
            raise KeyError("filename_prefix")
        return self.filename_prefix

    def require_export_all_measurement_types(self) -> bool:
        if self.export_all_measurement_types is None:
            raise KeyError("export_all_measurement_types")
        return self.export_all_measurement_types

    def require_delimiter(self) -> str:
        if self.delimiter is None:
            raise KeyError("delimiter")
        return self.delimiter


def _partitioned_spreadsheet_export(
    request: RuntimeArtifactPartitionBatchRequest,
) -> dict[str, ColumnarCsvOutput | RenderedColumnarCsvOutput]:
    """Use existing lanes only where exact source domains separate the export."""
    batch = request.artifact_batch
    kwargs = {**runtime_callable_defaults(request.func), **request.kwargs}
    kwargs.pop(ExecutingContext.require_parameter_name(), None)
    _decoded_kwargs = _PartitionedSpreadsheetKwargs.from_mapping(kwargs)
    path_templates = (
        str(_decoded_kwargs.output_directory),
        str(_decoded_kwargs.require_filename_prefix()) if _decoded_kwargs.add_filename_prefix else "",
        *(selection.file_name for selection in _decoded_kwargs.file_selections),
    )
    uses_metadata_path = any(
        _METADATA_TEMPLATE.search(value) for value in path_templates
    )
    if len(batch.records_by_axis) < 2:
        return prepare_spreadsheet_bundle(
            batch, context=request.runtime_context, **kwargs
        )
    image_numbers = CellProfilerImageSetNumbering(
        batch.source_image_set_identity_policy
    )
    all_tables = []
    numbers_by_axis: OrderedDict[str, list[int]] = OrderedDict()
    schemas_by_spec = {}
    declarations_by_axis = {}
    homogeneous = True
    for spec, record_tables in _record_measurement_tables(batch):
        for record, table in record_tables:
            all_tables.append(table)
            numbers = image_numbers.for_source_slices(
                scope=record.key.scope,
                provenance=table.source_provenance,
                slice_indices=image_numbers.source_slices_for_measurement_table(table),
                owner=table.name,
            )
            axis_numbers = numbers_by_axis.setdefault(record.key.scope.axis_id, [])
            axis_numbers.extend(
                number for number in numbers.values() if number not in axis_numbers
            )
            schema = table.rows.fields
            declaration = (spec.ref(), table.runtime_semantic_id)
            declarations_by_axis.setdefault(record.key.scope.axis_id, []).append(
                declaration
            )
            previous = schemas_by_spec.setdefault(declaration, schema)
            homogeneous = homogeneous and previous == schema
    if _decoded_kwargs.require_export_all_measurement_types():
        uses_metadata_path = uses_metadata_path or any(
            _METADATA_TEMPLATE.search(_measurement_subject_name(table))
            for table in all_tables
        )
    declaration_sets = tuple(tuple(values) for values in declarations_by_axis.values())
    homogeneous = homogeneous and all(
        declarations == declaration_sets[0] for declarations in declaration_sets
    )
    experiment_tables = (
        CellProfilerModule.derive_experiment_measurement_tables(all_tables)
        if SpreadsheetFileSelection.admits_subject(
            SpreadsheetFileSelection.experiment_subject_name,
            export_all_measurement_types=bool(_decoded_kwargs.require_export_all_measurement_types()),
            file_selections=_decoded_kwargs.file_selections,
        )
        else ()
    )
    relationship_subject = SpreadsheetFileSelection.relationship_subject_name
    automatic_files = bool(_decoded_kwargs.require_export_all_measurement_types())
    relationship_selections = (
        (
            SpreadsheetFileSelection.for_subject(
                relationship_subject, _decoded_kwargs.require_delimiter()
            ),
        )
        if automatic_files
        else tuple(
            selection
            for selection in _decoded_kwargs.file_selections
            if relationship_subject in selection.subjects
        )
    )
    relationships_partitionable = all(
        selection.subjects == (relationship_subject,)
        for selection in relationship_selections
    )
    relationship_invocations = []
    relationship_field_groups = []
    relationship_domains = set()
    relationship_fields = (
        *ObjectRelationshipDeclaration.exported_field_names,
        CellProfilerMeasurementDialect.row_identity_contract.sample_number_field,
    )
    if relationship_selections and relationships_partitionable:
        relationship_kwargs = {
            **kwargs,
            "export_all_measurement_types": False,
            "file_selections": relationship_selections,
        }
        # Retain the original spec-major/axis-major edge order. Declarations
        # separate producers sharing an image; source numbering separates axes.
        for spec in batch.specs_of_type(RelationshipsArtifactType):
            for axis_id, records in batch.records(spec.ref()).items():
                if not any(record.data.payload.source_ids for record in records):
                    continue
                declared_domains = set()
                for record in records:
                    relationship = cast(ObjectRelationship, record.data)
                    if not relationship.payload.source_ids:
                        continue
                    relationship_field_groups.append(
                        tuple(
                            FieldSpec(name, required=False)
                            for name in relationship.relationship_columns()
                        )
                    )
                    axis_numbers = numbers_by_axis.get(axis_id)
                    if axis_numbers is None or not relationship.payload.slice_indices:
                        relationships_partitionable = False
                        continue
                    numbers = image_numbers.for_source_slices(
                        scope=record.key.scope,
                        provenance=relationship.source_provenance,
                        slice_indices=tuple(
                            dict.fromkeys(relationship.payload.slice_indices)
                        ),
                        owner=relationship.name,
                    )
                    if any(number not in axis_numbers for number in numbers.values()):
                        relationships_partitionable = False
                    declaration = tuple(
                        relationship.declaration.exported_columns().values()
                    )
                    declared_domains.update(
                        (*declaration, number) for number in numbers.values()
                    )
                if relationship_domains.intersection(declared_domains):
                    relationships_partitionable = False
                relationship_domains.update(declared_domains)
                relationship_invocations.append(
                    SpreadsheetPartitionInvocation(
                        RuntimeArtifactBatch(
                            (spec,),
                            {axis_id: records},
                            batch.source_image_set_identity_policy,
                            batch.source_binding_plan,
                        ),
                        relationship_kwargs,
                        image_numbers,
                        relationship_fields,
                    )
                )
    if relationship_invocations:
        fields = FieldSpec.merge_exact(relationship_field_groups)
        canonical_rows = _cellprofiler_rows(
            MeasurementSparseColumnarRows(
                {field.name: () for field in fields},
                fields=fields,
            )
        )
        relationship_invocations = [
            replace(invocation, csv_fields=canonical_rows.fields)
            for invocation in relationship_invocations
        ]
    # Existing source-numbering traversal can interleave axes. Byte bodies may
    # be concatenated only when axis partitions preserve that admitted order.
    flattened_numbers = tuple(
        number for values in numbers_by_axis.values() for number in values
    )
    ordered_domains = flattened_numbers == tuple(range(1, len(flattened_numbers) + 1))
    partition_structure_ok = (
        len(numbers_by_axis) >= 2
        and relationships_partitionable
        and homogeneous
    )
    table_partition_ok = (
        not experiment_tables and ordered_domains and not uses_metadata_path
    )
    if not partition_structure_ok or not table_partition_ok:
        return prepare_spreadsheet_bundle(
            batch,
            image_numbers=image_numbers,
            experiment_tables=experiment_tables,
            context=request.runtime_context,
            **kwargs,
        )
    local_selections = tuple(
        selection
        for selection in _decoded_kwargs.file_selections
        if relationship_subject not in selection.subjects
    )
    local_kwargs = {**kwargs, "file_selections": local_selections}
    local_specs = tuple(
        spec
        for spec in batch.input_specs
        if not issubclass(spec.artifact_type, RelationshipsArtifactType)
    )
    invocations = (
        tuple(
            SpreadsheetPartitionInvocation(
                RuntimeArtifactBatch(
                    local_specs,
                    {
                        axis_id: tuple(
                            record
                            for record in batch.records_by_axis[axis_id]
                            if not issubclass(
                                record.key.artifact_type, RelationshipsArtifactType
                            )
                        )
                    },
                    batch.source_image_set_identity_policy,
                    batch.source_binding_plan,
                ),
                local_kwargs,
                image_numbers,
            )
            for axis_id in numbers_by_axis
        )
        if automatic_files or local_selections
        else ()
    ) + tuple(relationship_invocations)
    parts = request.map_partition_invocations(
        _prepare_spreadsheet_partition, invocations
    )
    by_path: OrderedDict[str, list[RenderedColumnarCsvOutput]] = OrderedDict()
    partition_fields_by_path = {}
    for invocation, part in zip(invocations, parts, strict=True):
        for path, output in part.items():
            previous = partition_fields_by_path.setdefault(
                path, invocation.partition_fields
            )
            if previous != invocation.partition_fields:
                raise ValueError(
                    "Spreadsheet partitions declare conflicting file domains."
                )
            by_path.setdefault(path, []).append(output)
    bundle = {
        path: RenderedColumnarCsvOutput.compose(
            outputs,
            partition_fields=partition_fields_by_path[path],
        )
        for path, outputs in by_path.items()
    }
    request.for_request_partitioned_spreadsheet_export(image_numbers, bundle)
    return bundle


@runtime_batch_executor(
    RuntimeBatchExecutionDomain.ARTIFACT_PARTITIONS,
    _partitioned_spreadsheet_export,
)
@execution_scope(DatasetExecutionScope())
@runtime_bound_parameters(RuntimeArtifactBatch)
def export_to_spreadsheet(
    *,
    delimiter: SpreadsheetDelimiter = SpreadsheetDelimiter.COMMA,
    add_image_metadata: bool = False,
    add_image_file_names: bool = False,
    select_measurements: bool = False,
    selected_columns: tuple[SpreadsheetColumnSelection, ...] = (),
    calculate_aggregate_means: bool = False,
    calculate_aggregate_medians: bool = False,
    calculate_aggregate_standard_deviations: bool = False,
    output_directory: str = "",
    export_all_measurement_types: bool = True,
    file_selections: tuple[SpreadsheetFileSelection, ...] = (),
    nan_representation: SpreadsheetNanRepresentation = (
        SpreadsheetNanRepresentation.NAN
    ),
    add_filename_prefix: bool = True,
    filename_prefix: str = "MyExpt_",
    artifact_batch: RuntimeArtifactBatch,
    context: ExecutingContext | None = None,
) -> dict[str, ColumnarCsvOutput]:
    """Render one plate's exact contract-selected spreadsheet file bundle.

    Args:
        add_image_metadata: Copy Image metadata into object rows, projecting
            declared acquisition components from sourced measurement tables
            when requested. Absent coordinates are not synthesized.
        add_image_file_names: Project named source paths and filenames from
            measurement provenance and copy them into object rows. Source
            image pixels are not reloaded. Existing Image features are retained
            regardless of these flags.
        file_selections: Explicit output files and their measurement subjects
            when automatic export of all measurement types is disabled.
    """

    return prepare_spreadsheet_bundle(
        artifact_batch,
        context=context,
        delimiter=delimiter,
        add_image_metadata=add_image_metadata,
        add_image_file_names=add_image_file_names,
        select_measurements=select_measurements,
        selected_columns=selected_columns,
        calculate_aggregate_means=calculate_aggregate_means,
        calculate_aggregate_medians=calculate_aggregate_medians,
        calculate_aggregate_standard_deviations=(
            calculate_aggregate_standard_deviations
        ),
        output_directory=output_directory,
        export_all_measurement_types=export_all_measurement_types,
        file_selections=file_selections,
        nan_representation=nan_representation,
        add_filename_prefix=add_filename_prefix,
        filename_prefix=filename_prefix,
    )
