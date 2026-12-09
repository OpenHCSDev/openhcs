"""CellProfiler-compatible spreadsheet projection over runtime artifacts."""

from __future__ import annotations

from arraypipe.artifacts.plans import ArtifactInputPlan
from arraypipe.artifacts.specs import ArtifactSpec, ArtifactSpecCollection
from arraypipe.materialization.constants import WriteMode
from arraypipe.payload.field_spec import FieldSpec



from openhcs.core.artifact_store.runtime_artifact_batch import RuntimeArtifactBatch
from openhcs.core.callable.function_pattern_syntax import FunctionInvocationKey
from openhcs.core.callable.invocation_artifacts import ArtifactDeclarationStepContext
from openhcs.core.callable.runtime_batch_executors import (
    RuntimeBatchExecutionDomain,
    runtime_batch_executor,
    runtime_callable_defaults,
)
from openhcs.core.materialization.contracts import MaterializationSpec
from openhcs.core.materialization.csv_outputs import (
    ColumnarCsvOutput,
    RenderedColumnarCsvOutput,
)
from openhcs.core.materialization.options import FileBundleOptions
from openhcs.core.measurements.measurement_row_values import MEASUREMENT_SPARSE_CELL
from openhcs.core.measurements.measurement_sparse_columnar_rows import MeasurementSparseColumnarRows

from openhcs.core.callable.callable_declarations import FunctionStepExecutionScope
from openhcs.core.object_labels.runtime_relationships import (
    ObjectRelationship,
    ObjectRelationshipDeclaration,
)
from openhcs.interop.cellprofiler.measurement_dialect import (
    CellProfilerMeasurementDialect,
)


from collections import OrderedDict
from collections.abc import Mapping
from dataclasses import dataclass, replace
from pathlib import Path
from typing import ClassVar, cast

import numpy as np

from arraypipe.artifacts.kinds import SpecialArtifactType
from openhcs.core.artifacts.kinds import (
    DatabaseExportableInputArtifactKind,
    RelationshipsArtifactType,
)
from openhcs.core.context.processing_context import ExecutingContext
from openhcs.core.pipeline.function_contracts import (
    execution_scope,
    runtime_bound_parameters,
)
from openhcs.core.callable.runtime_batch_contracts import RuntimeArtifactPartitionBatchRequest
from openhcs.interop.cellprofiler.image_set_numbering import (
    CellProfilerImageSetNumbering,
)
from openhcs.interop.cellprofiler.module_artifact_declarations import ArtifactExportModule
from openhcs.interop.cellprofiler.module_declarations import CellProfilerModule


from openhcs.interop.cellprofiler.module_setting_coverage import BoundModuleSettings
from openhcs.interop.cellprofiler.parser_models import ModuleBlock
from openhcs.interop.cellprofiler.setting_names import (
    SettingNameFamily,
    block_setting_value,
    is_blank_symbol_name,
    repeating_setting_blocks,
)
from openhcs.interop.cellprofiler.settings_binder import (
    SettingToKeywordBinding,
    parse_cellprofiler_bool,
)
from openhcs.processing.backends.cellprofiler.io_and_display.spreadsheet_bundle_preparation import (
    _METADATA_TEMPLATE,
    prepare_spreadsheet_bundle,
)
from openhcs.processing.backends.cellprofiler.io_and_display.spreadsheet_option_types import (
    SpreadsheetColumnSelection,
    SpreadsheetDelimiter,
    SpreadsheetNanRepresentation,
    cellprofiler_metadata_template,
    cellprofiler_output_directory,
)
from openhcs.processing.backends.cellprofiler.io_and_display.spreadsheet_options import SpreadsheetFileSelection
from openhcs.processing.backends.cellprofiler.io_and_display.spreadsheet_tables import (
    _cellprofiler_rows,
    _measurement_subject_name,
    _record_measurement_tables,
)


class ExportToSpreadsheetModule(ArtifactExportModule):
    """Executable plate-scoped CellProfiler spreadsheet export declaration."""

    module_name = "ExportToSpreadsheet"
    function_name = "export_to_spreadsheet"

    delimiter_setting: ClassVar[SettingNameFamily] = SettingNameFamily(
        "Select the column delimiter"
    )
    add_metadata_setting: ClassVar[SettingNameFamily] = SettingNameFamily(
        "Add image metadata columns to your object data file?"
    )
    add_file_names_setting: ClassVar[SettingNameFamily] = SettingNameFamily(
        "Add image file and folder names to your object data file?"
    )
    select_measurements_setting: ClassVar[SettingNameFamily] = SettingNameFamily(
        "Select the measurements to export",
        ("Select measurements to export",),
    )
    aggregate_means_setting: ClassVar[SettingNameFamily] = SettingNameFamily(
        "Calculate the per-image mean values for object measurements?"
    )
    aggregate_medians_setting: ClassVar[SettingNameFamily] = SettingNameFamily(
        "Calculate the per-image median values for object measurements?"
    )
    aggregate_standard_deviations_setting: ClassVar[SettingNameFamily] = (
        SettingNameFamily(
            "Calculate the per-image standard deviation values for object measurements?"
        )
    )
    output_directory_setting: ClassVar[SettingNameFamily] = SettingNameFamily(
        "Output file location"
    )
    gene_pattern_setting: ClassVar[SettingNameFamily] = SettingNameFamily(
        "Create a GenePattern GCT file?"
    )
    gene_name_source_setting: ClassVar[SettingNameFamily] = SettingNameFamily(
        "Select source of sample row name"
    )
    gene_image_setting: ClassVar[SettingNameFamily] = SettingNameFamily(
        "Select the image to use as the identifier"
    )
    gene_metadata_setting: ClassVar[SettingNameFamily] = SettingNameFamily(
        "Select the metadata to use as the identifier"
    )
    export_all_setting: ClassVar[SettingNameFamily] = SettingNameFamily(
        "Export all measurement types?"
    )
    selected_columns_setting: ClassVar[SettingNameFamily] = SettingNameFamily(
        "Press button to select measurements"
    )
    nan_representation_setting: ClassVar[SettingNameFamily] = SettingNameFamily(
        "Representation of Nan/Inf"
    )
    add_prefix_setting: ClassVar[SettingNameFamily] = SettingNameFamily(
        "Add a prefix to file names?"
    )
    prefix_setting: ClassVar[SettingNameFamily] = SettingNameFamily("Filename prefix")
    overwrite_setting: ClassVar[SettingNameFamily] = SettingNameFamily(
        "Overwrite existing files without warning?"
    )
    excel_size_limit_setting: ClassVar[SettingNameFamily] = SettingNameFamily(
        "Limit output to a size that is allowed in Excel"
    )
    data_to_export_setting: ClassVar[SettingNameFamily] = SettingNameFamily(
        "Data to export"
    )
    combine_with_previous_setting: ClassVar[SettingNameFamily] = SettingNameFamily(
        "Combine these object measurements with those of the previous object?"
    )
    file_name_setting: ClassVar[SettingNameFamily] = SettingNameFamily("File name")
    automatic_file_name_setting: ClassVar[SettingNameFamily] = SettingNameFamily(
        "Use the object name for the file name?"
    )

    setting_bindings = (
        SettingToKeywordBinding(
            delimiter_setting,
            "delimiter",
            SpreadsheetDelimiter.from_cellprofiler,
        ),
        SettingToKeywordBinding(
            add_metadata_setting,
            "add_image_metadata",
            parse_cellprofiler_bool,
        ),
        SettingToKeywordBinding(
            add_file_names_setting,
            "add_image_file_names",
            parse_cellprofiler_bool,
        ),
        SettingToKeywordBinding(
            select_measurements_setting,
            "select_measurements",
            parse_cellprofiler_bool,
        ),
        SettingToKeywordBinding(
            selected_columns_setting,
            "selected_columns",
            SpreadsheetColumnSelection.from_cellprofiler,
        ),
        SettingToKeywordBinding(
            aggregate_means_setting,
            "calculate_aggregate_means",
            parse_cellprofiler_bool,
        ),
        SettingToKeywordBinding(
            aggregate_medians_setting,
            "calculate_aggregate_medians",
            parse_cellprofiler_bool,
        ),
        SettingToKeywordBinding(
            aggregate_standard_deviations_setting,
            "calculate_aggregate_standard_deviations",
            parse_cellprofiler_bool,
        ),
        SettingToKeywordBinding(
            output_directory_setting,
            "output_directory",
            cellprofiler_output_directory,
        ),
        SettingToKeywordBinding(
            export_all_setting,
            "export_all_measurement_types",
            parse_cellprofiler_bool,
        ),
        SettingToKeywordBinding(
            nan_representation_setting,
            "nan_representation",
            SpreadsheetNanRepresentation.from_cellprofiler,
        ),
        SettingToKeywordBinding(
            add_prefix_setting,
            "add_filename_prefix",
            parse_cellprofiler_bool,
        ),
        SettingToKeywordBinding(prefix_setting, "filename_prefix", str),
        SettingToKeywordBinding(
            overwrite_setting,
            parse=parse_cellprofiler_bool,
        ),
    )

    @classmethod
    def ignored_settings_for(
        cls,
        module: ModuleBlock,
    ) -> tuple[str | SettingNameFamily, ...]:
        """Return inactive CP rows that do not participate in CSV rendering."""

        ignored: list[str | SettingNameFamily] = []
        gene_pattern = module.get_setting(cls.gene_pattern_setting.canonical, "")
        if not gene_pattern or not parse_cellprofiler_bool(gene_pattern):
            ignored.extend(
                (
                    cls.gene_pattern_setting,
                    cls.gene_name_source_setting,
                    cls.gene_image_setting,
                    cls.gene_metadata_setting,
                )
            )
        excel_size_limit = module.get_setting(
            cls.excel_size_limit_setting.canonical,
            "No",
        )
        if not parse_cellprofiler_bool(excel_size_limit):
            ignored.append(cls.excel_size_limit_setting)
        return tuple(ignored)

    @classmethod
    def postprocess_bound_settings(
        cls,
        module: ModuleBlock,
        bound: BoundModuleSettings,
    ) -> BoundModuleSettings:
        """Parse repeated export rows and reject unsupported active behavior."""

        gene_pattern = module.get_setting(cls.gene_pattern_setting.canonical, "No")
        if parse_cellprofiler_bool(gene_pattern):
            raise ValueError(
                "ExportToSpreadsheet GenePattern GCT output is not declared by the "
                "OpenHCS file-bundle contract."
            )
        excel_size_limit = module.get_setting(
            cls.excel_size_limit_setting.canonical,
            "No",
        )
        if parse_cellprofiler_bool(excel_size_limit):
            raise ValueError(
                "ExportToSpreadsheet Excel row and column truncation is not "
                "declared by the OpenHCS file-bundle contract."
            )
        kwargs = dict(bound.kwargs)
        kwargs["file_selections"] = cls._file_selections(
            module,
            delimiter=kwargs.get("delimiter", SpreadsheetDelimiter.COMMA),
            export_all=bool(kwargs.get("export_all_measurement_types", True)),
        )
        unmapped = dict(bound.unmapped_kwargs)
        for setting in (
            cls.data_to_export_setting,
            cls.combine_with_previous_setting,
            cls.file_name_setting,
            cls.automatic_file_name_setting,
        ):
            unmapped.pop(cls.normalize_setting_name(setting.canonical), None)
        return BoundModuleSettings(
            kwargs,
            unmapped,
            bound.setting_coverage,
        )

    @classmethod
    def _file_selections(
        cls,
        module: ModuleBlock,
        *,
        delimiter: SpreadsheetDelimiter,
        export_all: bool,
    ) -> tuple[SpreadsheetFileSelection, ...]:
        """Collapse CP's repeated output rows into typed file selections."""

        if export_all:
            return ()
        selections: list[SpreadsheetFileSelection] = []
        for block in repeating_setting_blocks(
            module.iter_settings(),
            start_name=cls.data_to_export_setting,
        ):
            subject = block_setting_value(block, cls.data_to_export_setting).strip()
            if not subject or is_blank_symbol_name(subject):
                continue
            combine = parse_cellprofiler_bool(
                block_setting_value(
                    block,
                    cls.combine_with_previous_setting,
                    default="No",
                )
            )
            automatic = parse_cellprofiler_bool(
                block_setting_value(
                    block,
                    cls.automatic_file_name_setting,
                    default="Yes",
                )
            )
            file_name = (
                f"{subject}{delimiter.default_suffix}"
                if automatic
                else cellprofiler_metadata_template(
                    block_setting_value(block, cls.file_name_setting)
                )
            )
            if not file_name:
                raise ValueError(
                    f"ExportToSpreadsheet subject {subject!r} has no output file name."
                )
            if combine:
                if not selections:
                    raise ValueError(
                        "ExportToSpreadsheet cannot combine its first data row with "
                        "a previous output."
                    )
                previous = selections[-1]
                selections[-1] = SpreadsheetFileSelection(
                    subjects=(*previous.subjects, subject),
                    file_name=previous.file_name,
                )
            else:
                selections.append(SpreadsheetFileSelection((subject,), file_name))
        return tuple(selections)

    @classmethod
    def artifact_contract_inputs(
        cls,
        module: ModuleBlock,
        *,
        invocation_key: FunctionInvocationKey,
        step_context: ArtifactDeclarationStepContext,
    ) -> tuple[ArtifactSpec, ...]:
        """Select the exact ordered tables exported by this plate module."""

        del (
            module,
            invocation_key,
        )
        return ArtifactSpecCollection(
            spec.for_plan_type(ArtifactInputPlan)
            for spec in step_context.available_artifacts.specs
            if issubclass(spec.artifact_type, DatabaseExportableInputArtifactKind)
        ).unique(conflict_context="ExportToSpreadsheet input")

    @classmethod
    def artifact_contract_outputs(
        cls,
        module: ModuleBlock,
        *,
        invocation_key: FunctionInvocationKey,
        step_context: ArtifactDeclarationStepContext,
        artifact_inputs: ArtifactSpecCollection,
    ) -> tuple[ArtifactSpec, ...]:
        """Declare the materialized spreadsheet bundle."""
        return (
            ArtifactSpec.output(
                cls._file_bundle_artifact_name(
                    module,
                    invocation_key=invocation_key,
                    step_context=step_context,
                ),
                SpecialArtifactType,
                materialization=MaterializationSpec(
                    FileBundleOptions(),
                    write_mode=(
                        WriteMode.OVERWRITE
                        if parse_cellprofiler_bool(
                            module.get_setting(cls.overwrite_setting.canonical, "Yes")
                        )
                        else WriteMode.ERROR
                    ),
                ),
            ),
        )

    @classmethod
    def _file_bundle_artifact_name(
        cls,
        module: ModuleBlock,
        *,
        invocation_key: FunctionInvocationKey,
        step_context: ArtifactDeclarationStepContext,
    ) -> str:
        step_index = step_context.step_index
        if not isinstance(step_index, int):
            raise TypeError(
                "ExportToSpreadsheet requires an integer step index for its file "
                "bundle identity."
            )
        suffix = str(step_index + 1)
        if invocation_key.position:
            suffix = f"{suffix}_{invocation_key.position + 1}"
        return f"{module.name}_{suffix}_files"


SpreadsheetDelimiter.COMMA.cellprofiler_literals = ('comma (",")', "comma", ",")
SpreadsheetDelimiter.TAB.cellprofiler_literals = ("tab", "\\t")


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
@execution_scope(FunctionStepExecutionScope.PLATE)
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
