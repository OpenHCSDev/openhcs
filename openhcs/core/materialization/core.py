"""Materialization core (writer-based, greenfield).

Key idea: the abstraction boundary is the output *format* (writers), not per-analysis handlers.
"""
from __future__ import annotations

from polystore.filemanager import FileManager

from openhcs.core.materialization.backend_saver import PathHelper
from openhcs.core.materialization.contracts import (
    _WRITERS_BY_OPTIONS,
    CandidatePathSelector,
    MaterializationContext,
    MaterializationSpec,
    OutputPathProjection,
    PrimaryPathSelector,
    WriterFunction,
    WriterSpec,
    materialization_emits_variable_component_planes,
)
from openhcs.core.materialization.csv_row_rendering import csv_render
from openhcs.core.materialization.input_projections import (
    MaterializationInput,
    MaterializationInputItem,
)
from openhcs.core.materialization.materialization_authorities import (
    AllowedBackendsAuthority,
    BackendKwargsAbsent,
    BackendKwargsAuthority,
    BackendKwargsInput,
    BackendSequenceAuthority,
    MaterializationBatch,
    SingleFileWriterAuthority,
    TextPayloadAuthority,
    TiffArrayAuthority,
)
from openhcs.core.materialization.materialization_path_authorities import (
    ImageFileCandidatePathAuthority,
    MaterializationCandidatePathAuthority,
    TiffStackCandidatePathAuthority,
    _format_image_sequence_index,
    _normalized_relative_materialization_path,
    _relative_materialization_output_path,
)
from openhcs.core.materialization.outputs import (
    MaterializationValue,
    Output,
    ROIOutput,
    TabularRow,
    TabularRows,
    TabularRowsAuthority,
    TextOutput,
    Utf8TextOutput,
    tabular_rows_from_payload,
)
from openhcs.core.materialization.roi_path_authorities import (
    PrimaryPathAuthority,
    ROICandidatePathAuthority,
    ROIPrimaryPathAuthority,
)
from openhcs.core.materialization.roi_source_stems import SourceStemAuthority
from openhcs.core.materialization.roi_target_policies import _ROI_MATERIALIZATION_TARGETS
from openhcs.core.materialization.roi_targets import (
    ROIMaterializationPlaneMetadataAuthority,
    ROIMaterializationSourceSpatialDomain,
    ROIMaterializationTargetRequest,
    roi_emits_variable_component_planes,
)
from openhcs.core.materialization.tiff_stack_axis_projection import RuntimePlaneStackAxisMetadataProjection
from openhcs.core.materialization.tiff_stack_metadata import (
    _TIFF_STACK_SLICE_METADATA,
    TiffStackSlicePayloadAuthority,
    _tiff_stack_slice_path,
)

import json
import logging
import re
from collections.abc import Callable, Mapping, Sequence, Sized
from dataclasses import replace
from functools import singledispatch
from pathlib import Path, PurePosixPath

import numpy as np
import pandas as pd
from python_introspect import JsonValue, to_jsonable

import openhcs.core.util.numpy_jsonable  # noqa: F401  (numpy values in to_jsonable)
from openhcs.core.payload.image_file_serialization import ImageFileFormat
from openhcs.core.payload.runtime_tabular_values import ColumnarRows
from openhcs.core.source.source_image_identity import SourceImageIdentity
from openhcs.core.source.source_image_provenance import SourceImageProvenance
from openhcs.core.source.source_matching import source_metadata_value
from openhcs.core.materialization.options import (
    CsvOptions,
    FileBundleOptions,
    FileOutputOptions,
    ImageFileOptions,
    _NAMED_PATH_BACKREFERENCE,
    JsonOptions,
    PointROIOptions,
    ROIOptions,
    SpatialGraphROIOptions,
    SWCOptions,
    TabularExtractionOptions,
    TextOptions,
    TiffStackOptions,
)
from openhcs.core.materialization.spatial_graph_writers import (
    write_point_roi_zip,
    write_spatial_graph_roi_zip,
    write_spatial_graph_swc,
)

from openhcs.core.io.roi_source_metadata import ROIArchiveSourceMetadata
from openhcs.core.artifacts.plans import ArtifactOutputPlan
from openhcs.core.axes.axis_declarations import Axis
from openhcs.core.context.processing_context import ExecutingContext

logger = logging.getLogger(__name__)


BACKEND_KWARGS_ABSENT = BackendKwargsAbsent()


@singledispatch
def materialization_is_empty(value: MaterializationValue) -> bool:
    """Return whether a materialization payload carries no output data."""
    return False


@materialization_is_empty.register(type(None))
def none_materialization_is_empty(value: None) -> bool:
    return True


@materialization_is_empty.register(np.ndarray)
def numpy_materialization_is_empty(value: np.ndarray) -> bool:
    return value.size == 0


@materialization_is_empty.register(pd.DataFrame)
def dataframe_materialization_is_empty(value: pd.DataFrame) -> bool:
    return value.empty


@materialization_is_empty.register(pd.Series)
def series_materialization_is_empty(value: pd.Series) -> bool:
    return value.empty


@materialization_is_empty.register(Sized)
def sized_materialization_is_empty(value: Sized) -> bool:
    return len(value) == 0


def _tiff_stack_summary_path(paths: PathHelper, options: TiffStackOptions) -> str:
    return paths.related_output_path(options, options.summary_suffix)


def registered_materialization_option_types() -> tuple[type[FileOutputOptions], ...]:
    """Return writer option declarations from the authoritative writer registry."""

    return tuple(_WRITERS_BY_OPTIONS)


def writer_for(
    options_type: type,
    *,
    primary_path: PrimaryPathSelector | None = None,
    candidate_paths: CandidatePathSelector | None = None,
    output_path_projection: OutputPathProjection | None = None,
    emits_variable_component_planes: Callable[
        [object, MaterializationValue], bool
    ] | None = None,
    uses_filename_source_identity: Callable[
        [object, MaterializationValue], bool
    ] | None = None,
):
    """Register a writer for a given options type.

    This is intentionally metaprogramming-friendly: adding a new format is
    defining one options dataclass and one function.
    """

    def decorator(fn: WriterFunction):
        if options_type in _WRITERS_BY_OPTIONS:
            raise ValueError(
                f"Writer already registered for options type {options_type.__name__}"
            )
        selected_primary_path = primary_path
        if selected_primary_path is None:
            selected_primary_path = PrimaryPathAuthority.first_output_path
        selected_candidate_paths = candidate_paths
        if selected_candidate_paths is None:
            selected_candidate_paths = (
                MaterializationCandidatePathAuthority.single_output
            )
        _WRITERS_BY_OPTIONS[options_type] = WriterSpec(
            options_type=options_type,
            write=fn,
            primary_path=selected_primary_path,
            candidate_paths=selected_candidate_paths,
            output_path_projection=output_path_projection,
            emits_variable_component_planes=emits_variable_component_planes,
            uses_filename_source_identity=uses_filename_source_identity,
        )
        return fn

    return decorator


@tabular_rows_from_payload.register(pd.DataFrame)
def dataframe_tabular_rows(
    data: pd.DataFrame,
    options: TabularExtractionOptions,
) -> TabularRows:
    del options
    return TabularRows(TabularRow(dict(row)) for row in data.to_dict(orient="records"))


@tabular_rows_from_payload.register(pd.Series)
def series_tabular_rows(
    data: pd.Series,
    options: TabularExtractionOptions,
) -> TabularRows:
    del options
    return TabularRows((TabularRow(dict(data.to_dict())),))


@tabular_rows_from_payload.register(ColumnarRows)
def columnar_rows_tabular_rows(
    data: ColumnarRows,
    options: TabularExtractionOptions,
) -> TabularRows:
    del options
    return TabularRows(
        (TabularRow(dict(row)) for row in data.row_mappings()),
        declared_fieldnames=tuple(field.name for field in data.fields),
    )


@singledispatch
def _mapping_column_length(value: MaterializationValue) -> int | None:
    """Return row count for a mapping value that behaves like a table column."""
    try:
        return len(value)  # type: ignore[arg-type]
    except TypeError:
        return None


@_mapping_column_length.register(np.ndarray)
def _ndarray_column_length(value: np.ndarray) -> int | None:
    """Return leading row count for an array column, or None for 0-D scalars."""
    return int(value.shape[0]) if value.shape else None


@_mapping_column_length.register(Mapping)
@_mapping_column_length.register(str)
@_mapping_column_length.register(bytes)
@_mapping_column_length.register(bytearray)
def _one_cell_column_length(value: MaterializationValue) -> None:
    """A mapping or a text value is one cell repeated on every row."""
    return None


def _mapping_column_value(
    value: MaterializationValue,
    row_index: int,
) -> MaterializationValue:
    """Return one row value from a column-like mapping value."""
    length = _mapping_column_length(value)
    if length is None:
        return value
    if row_index >= length:
        return value
    return value[row_index]  # type: ignore[index]


@tabular_rows_from_payload.register(Mapping)
def mapping_tabular_rows(
    data: Mapping,
    options: TabularExtractionOptions,
) -> TabularRows:
    """Project mapping-of-columns payloads into row mappings."""
    columns = {str(column): value for column, value in data.items()}
    field_names = tuple(options.fields) if options.fields else tuple(columns)
    column_lengths = tuple(
        length
        for field_name in field_names
        if field_name in columns
        for length in (_mapping_column_length(columns[field_name]),)
        if length is not None
    )
    row_count = max(column_lengths) if column_lengths else 1
    rows = TabularRows()
    for row_index in range(row_count):
        row = TabularRow(
            {
                field_name: _mapping_column_value(columns[field_name], row_index)
                for field_name in field_names
                if field_name in columns
            }
        )
        if TabularRowsAuthority.should_add_slice_index(row, options.fields):
            row[TabularRowsAuthority.SLICE_INDEX_FIELD] = row_index
        rows.append(row)
    return rows


def _render_json(data: MaterializationValue, options: JsonOptions) -> str:
    payload: MaterializationValue
    if options.requests_extraction():
        payload = TabularRowsAuthority.build(data, options)
    else:
        payload = data

    if options.wrap_list and isinstance(payload, list):
        payload = {"total_items": len(payload), "results": payload}

    return json.dumps(to_jsonable(payload), indent=options.indent)


@to_jsonable.register(pd.DataFrame)
def _jsonable_dataframe(value: pd.DataFrame) -> JsonValue:
    return to_jsonable(value.to_dict(orient="records"))


@to_jsonable.register(pd.Series)
def _jsonable_series(value: pd.Series) -> JsonValue:
    return to_jsonable(value.to_dict())


def register_single_file_writer(
    options_type: type,
    *,
    render: Callable,
    validate_payload: Callable | None = None,
    primary_path: PrimaryPathSelector | None = None,
) -> None:
    writer_for(options_type, primary_path=primary_path)(
        SingleFileWriterAuthority.writer(render, validate_payload=validate_payload)
    )


register_single_file_writer(CsvOptions, render=csv_render)
register_single_file_writer(JsonOptions, render=_render_json)


register_single_file_writer(
    TextOptions,
    render=lambda payload, _options: payload,
    validate_payload=TextPayloadAuthority.validate,
)


def _image_relative_output_path(
    data: MaterializationValue,
    options: ImageFileOptions,
    context: MaterializationContext,
    *,
    sequence_index: int,
) -> str | None:
    template = options.relative_path_template
    if template is None:
        return None
    metadata = data.metadata
    source_identity = metadata.source_provenance.scalar_source_identity
    component_metadata = source_identity.component_metadata

    def replace_backreference(match: re.Match[str]) -> str:
        if component_metadata is None:
            raise ValueError(
                "Image materialization path template requires source component "
                f"metadata for {match.group('name')!r}."
            )
        value = source_metadata_value(component_metadata, match.group("name"))
        if value is None:
            raise ValueError(
                "Image materialization path template references undeclared source "
                f"metadata {match.group('name')!r}; available fields are "
                f"{tuple(component_metadata)!r}."
            )
        return value

    expanded = _NAMED_PATH_BACKREFERENCE.sub(
        replace_backreference,
        template,
    )
    expanded = _format_image_sequence_index(expanded, sequence_index)
    relative_path = _normalized_relative_materialization_path(expanded)
    scoped_relative_path = context.scoped_relative_path(
        relative_path,
        options.relative_path_scope,
    )
    return _relative_materialization_output_path(
        context.base_path,
        _normalized_relative_materialization_path(str(scoped_relative_path)),
    )


def image_file_emits_variable_component_planes(
    options: ImageFileOptions,
    data: MaterializationValue,
) -> bool:
    if not options.filename_identity.handle_image_file_emits_variable_component_planes(
        options
    ):
        return False
    return len(MaterializationInput.from_image_value(data, options).items) > 1


def image_file_uses_filename_source_identity(
    options: ImageFileOptions,
    data: MaterializationValue,
) -> bool:
    del data
    return options.filename_identity.handle_image_file_uses_filename_source_identity()


@writer_for(
    ImageFileOptions,
    candidate_paths=ImageFileCandidatePathAuthority.paths,
    emits_variable_component_planes=image_file_emits_variable_component_planes,
    uses_filename_source_identity=image_file_uses_filename_source_identity,
)
def write_image_file(
    data: MaterializationValue,
    options: ImageFileOptions,
    context: MaterializationContext,
) -> list[Output]:
    """Write image payloads through the nominal image serialization format."""
    materialization_input = MaterializationInput.from_image_value(
        data,
        options,
    )
    metadata_projection = RuntimePlaneStackAxisMetadataProjection(
        context.variable_components,
        context.artifact_source_identity,
    )
    projected_items = tuple(
        replace(
            item,
            value=metadata_projection.metadata_for_item(item).attach_to(item.value),
        )
        for item in materialization_input.items
    )
    if len(projected_items) > 1 and not materialization_emits_variable_component_planes(
        options, data
    ):
        projected_items = (
            MaterializationInputItem(
                value=data,
                source_description="materialization payload",
            ),
        )

    paths = context.paths(options)
    source_stem_authority = SourceStemAuthority.from_processing_context(context.context)
    preserves_planned_path = (
        options.filename_identity.handle_write_image_file(options, paths)
    )
    outputs = []
    for sequence_index, item in enumerate(projected_items, start=1):
        path = _image_relative_output_path(
            item.value, options, context, sequence_index=sequence_index,
        )
        if path is None:
            if preserves_planned_path:
                path = paths.primary_output_path(options)
            else:
                filename = context.named_source_filename(
                    item.metadata, options.primary_output_suffix
                )
                if filename is None:
                    filename = (
                        source_stem_authority.required_source_stem(
                            item.metadata, context.artifact_filename_identity,
                        )
                        + options.primary_output_suffix
                    )
                path = str(paths.parent / filename)
        outputs.append((path, item))
    output_paths = tuple(path for path, _item in outputs)
    if len(set(output_paths)) != len(output_paths):
        raise ValueError(
            "Image materialization source identities produced duplicate paths: "
            f"{output_paths!r}."
        )
    return [
        Output.from_metadata(
            path=path,
            content=ImageFileFormat.require_path(path).prepare(item.value),
            metadata=item.metadata,
        )
        for path, item in outputs
    ]


def _file_bundle_outputs(
    data: MaterializationValue,
    context: MaterializationContext,
) -> list[Output]:
    if type(data) is not dict:
        raise TypeError("File bundle payload must be a built-in dict.")

    outputs: list[Output] = []
    normalized_paths: set[PurePosixPath] = set()
    for relative_value, content in data.items():
        relative_path = _normalized_relative_materialization_path(relative_value)
        if relative_path in normalized_paths:
            raise ValueError(
                f"File bundle contains duplicate normalized path {relative_path!s}."
            )
        normalized_paths.add(relative_path)
        output_path = _relative_materialization_output_path(
            context.base_path,
            relative_path,
        )
        outputs.append(
            _file_bundle_entry_output(
                content,
                output_path,
                context.sample_numbers_for_export(Path(relative_value)),
            )
        )
    return outputs


@singledispatch
def _file_bundle_entry_output(
    content: Output,
    path: str,
    sample_numbers: Mapping[str, tuple[int, ...]] | None,
) -> Output:
    """Return the output one file-bundle entry declares."""
    return content.for_file_bundle_entry(path, sample_numbers)


@_file_bundle_entry_output.register(str)
def _text_file_bundle_entry_output(content, path, sample_numbers) -> Output:
    return Utf8TextOutput.from_text(
        path=path, content=content, sample_numbers_by_axis=sample_numbers
    )


@_file_bundle_entry_output.register(bytes)
def _bytes_file_bundle_entry_output(content, path, sample_numbers) -> Output:
    return Output(path=path, content=content, sample_numbers_by_axis=sample_numbers)


@writer_for(FileBundleOptions)
def write_file_bundle(
    data: MaterializationValue,
    options: FileBundleOptions,
    context: MaterializationContext,
) -> list[Output]:
    """Write a validated insertion-ordered bundle beneath the artifact directory."""
    del options
    return _file_bundle_outputs(data, context)


def _roi_output_path_projection(
    data: MaterializationValue,
    options: ROIOptions,
    context: MaterializationContext,
) -> tuple[str, ...]:
    """Derive possible runtime ROI outputs from the writer's target authority."""
    request = ROIMaterializationTargetRequest.from_context(data, options, context)
    if materialization_is_empty(request.materialization_input.data):
        return (request.summary_path,)
    return (
        *(
            target.archive.path
            for target in _ROI_MATERIALIZATION_TARGETS.targets(request)
        ),
        request.summary_path,
    )


@writer_for(
    ROIOptions,
    primary_path=ROIPrimaryPathAuthority.primary_path,
    candidate_paths=ROICandidatePathAuthority.paths,
    output_path_projection=_roi_output_path_projection,
    emits_variable_component_planes=roi_emits_variable_component_planes,
)
def _write_roi_zip(
    data: MaterializationValue,
    options: ROIOptions,
    ctx: MaterializationContext,
) -> list[Output]:
    from polystore.roi import extract_rois_from_labeled_mask

    request = ROIMaterializationTargetRequest.from_context(data, options, ctx)
    materialization_input = request.materialization_input
    payload = materialization_input.data
    summary_path = request.summary_path

    if materialization_is_empty(payload):
        return [
            TextOutput(
                path=summary_path,
                content="No segmentation masks generated (empty data)\n",
            )
        ]

    targets = _ROI_MATERIALIZATION_TARGETS.targets(request)
    outs: list[Output] = []
    total_roi_count = 0
    roi_paths: list[str] = []
    source_domain_authority = ROIMaterializationSourceSpatialDomain()
    for target in targets:
        target_rois: list = []
        for item in target.items:
            source_domain = source_domain_authority.domain_for_item(item)
            rois = extract_rois_from_labeled_mask(
                item.data,
                min_area=options.min_area,
                extract_contours=options.extract_contours,
                spatial_origin_yx=source_domain.origin_yx,
                source_spatial_shape_yx=source_domain.source_shape_yx,
            )
            object_subject_binding = ctx.output_plan.object_subject_binding()
            if object_subject_binding is not None:
                rois = [
                    replace(
                        roi,
                        metadata={
                            **roi.metadata,
                            **object_subject_binding.feature_metadata(
                                roi.metadata,
                                producer_step_scope_id=(
                                    ctx.output_plan.producer_step_scope_id
                                ),
                                producer_step_index=(
                                    ctx.output_plan.producer_step_index
                                ),
                            ),
                        },
                    )
                    for roi in rois
                ]
            target_rois.extend(rois)

        total_roi_count += len(target_rois)
        if target_rois:
            roi_paths.append(target.archive.path)
            item_metadata = target.items[0].metadata
            item_metadata = item_metadata.with_source_provenance(
                item_metadata.source_provenance.with_common_scalar_identity_from_planes()
            )
            item_metadata = (
                ROIMaterializationPlaneMetadataAuthority.metadata_for_target(
                    target,
                    ctx.variable_components,
                    item_metadata,
                )
            )
            source_identity = target.archive.source_identity
            if source_identity is not None:
                item_metadata = item_metadata.with_source_provenance(
                    SourceImageProvenance(
                        source_path=source_identity.path,
                        source_component_metadata=source_identity.component_metadata,
                    ).with_missing_from(item_metadata.source_provenance)
                )
            item_metadata = item_metadata.replace_fields(
                source_spatial_domain=source_domain_authority.domain_for_target(target)
            )
            outs.append(
                ROIOutput(
                    path=target.archive.path,
                    content=ROIArchiveSourceMetadata.bind(target_rois, item_metadata),
                    metadata=item_metadata,
                )
            )

    summary = (
        f"Segmentation ROIs: {total_roi_count} parent labels\n"
        "Spatial dimensions: 2D\n"
        f"Projected source planes: {len(materialization_input.items)}\n"
    )
    if roi_paths:
        summary += "ROI files:\n"
        for roi_path in roi_paths:
            summary += f"- {roi_path}\n"
    else:
        summary += "No ROIs extracted (all regions below min_area threshold)\n"
    outs.append(TextOutput(path=summary_path, content=summary))
    return outs


@writer_for(SWCOptions)
def _write_spatial_graph_swc(
    data: MaterializationValue,
    options: SWCOptions,
    ctx: MaterializationContext,
) -> list[Output]:
    return write_spatial_graph_swc(
        MaterializationInput.from_value(data, options).data,
        options,
        ctx,
    )


@writer_for(PointROIOptions)
def _write_point_roi_zip(
    data: MaterializationValue,
    options: PointROIOptions,
    ctx: MaterializationContext,
) -> list[Output]:
    return write_point_roi_zip(
        MaterializationInput.from_value(data, options).data,
        options,
        ctx,
    )


@writer_for(SpatialGraphROIOptions)
def _write_spatial_graph_roi_zip(
    data: MaterializationValue,
    options: SpatialGraphROIOptions,
    ctx: MaterializationContext,
) -> list[Output]:
    return write_spatial_graph_roi_zip(
        MaterializationInput.from_value(data, options).data,
        options,
        ctx,
    )


def tiff_stack_emits_variable_component_planes(
    options: TiffStackOptions,
    data: MaterializationValue,
) -> bool:
    materialization_input = MaterializationInput.from_value(data, options)
    metadata_input = MaterializationInput.from_runtime_slice_projected_value(
        data,
        options,
    )
    slices = TiffStackSlicePayloadAuthority.slices(materialization_input)
    return len(slices) > 1 and len(metadata_input.items) == len(slices)


def tiff_stack_uses_filename_source_identity(
    options: TiffStackOptions,
    data: MaterializationValue,
) -> bool:
    return not tiff_stack_emits_variable_component_planes(options, data)


@writer_for(
    TiffStackOptions,
    candidate_paths=TiffStackCandidatePathAuthority.paths,
    emits_variable_component_planes=tiff_stack_emits_variable_component_planes,
    uses_filename_source_identity=tiff_stack_uses_filename_source_identity,
)
def _write_tiff_stack(
    data: MaterializationValue,
    options: TiffStackOptions,
    ctx: MaterializationContext,
) -> list[Output]:
    materialization_input = MaterializationInput.from_value(data, options)
    metadata_input = MaterializationInput.from_runtime_slice_projected_value(
        data,
        options,
    )
    data = materialization_input.data
    paths = ctx.paths(options)

    if materialization_is_empty(data):
        summary_path = _tiff_stack_summary_path(paths, options)
        return [TextOutput(path=summary_path, content=options.empty_summary)]

    slices = TiffStackSlicePayloadAuthority.slices(materialization_input)

    slice_metadata = _TIFF_STACK_SLICE_METADATA.metadata_for_slices(
        metadata_input,
        len(slices),
        variable_components=ctx.variable_components,
        artifact_source_identity=ctx.artifact_source_identity,
    )

    outs: list[Output] = []
    for i, arr in enumerate(slices):
        filename = _tiff_stack_slice_path(
            paths,
            options,
            index=i,
            slice_count=len(slices),
        )
        out_arr = TiffArrayAuthority.output_array(arr, options)
        outs.append(
            Output.from_metadata(
                path=filename,
                content=out_arr,
                metadata=slice_metadata[i],
            )
        )

    summary_path = _tiff_stack_summary_path(paths, options)
    first = None
    if slices:
        first = slices[0]
    source_path = paths.source_identity_base_path(options)
    if source_path is not None:
        base_filename_pattern = (
            source_path.name
            if len(slices) == 1
            else f"{paths.primary_output_basename(options)}" f"{options.slice_pattern}"
        )
    else:
        base_filename_pattern = f"{paths.name}{options.slice_pattern}"
    summary_content = (
        f"Images saved: {len(slices)} files\n"
        f"Base filename pattern: {base_filename_pattern}\n"
        f"Image dtype: {TiffArrayAuthority.dtype_name(first)}\n"
        f"Image shape: {TiffArrayAuthority.shape_text(first)}\n"
    )
    outs.append(TextOutput(path=summary_path, content=summary_content))
    return outs


def materialization_outputs(
    spec: MaterializationSpec,
    data: MaterializationValue,
    path: str,
    filemanager: FileManager,
    context: ExecutingContext | None = None,
    extra_inputs: dict | None = None,
    *,
    artifact_source_identity: SourceImageIdentity | None = None,
    artifact_filename_identity: SourceImageIdentity | None = None,
    variable_components: Sequence[type[Axis]] = (),
    source_paths: Sequence[str] = (),
    pipeline_position: int | None = None,
    output_plan: ArtifactOutputPlan,
) -> tuple[Output, ...]:
    """Derive selected writer outputs without saving."""

    materialization_context = MaterializationContext(
        base_path=path,
        backends=[],
        backend_kwargs={},
        filemanager=filemanager,
        extra_inputs={} if extra_inputs is None else extra_inputs,
        context=context,
        artifact_source_identity=artifact_source_identity,
        artifact_filename_identity=artifact_filename_identity,
        variable_components=tuple(variable_components),
        write_mode=spec.write_mode,
        source_paths=tuple(str(p) for p in source_paths),
        pipeline_position=pipeline_position,
        output_plan=output_plan,
    )
    return MaterializationBatch.render(
        spec,
        data,
        materialization_context,
    ).outputs


def prepare_materialization(
    spec: MaterializationSpec,
    data: MaterializationValue,
    path: str,
    filemanager: FileManager,
    backends: Sequence[str] | str,
    backend_kwargs: BackendKwargsInput = BACKEND_KWARGS_ABSENT,
    context: ExecutingContext | None = None,
    extra_inputs: dict | None = None,
    *,
    artifact_source_identity: SourceImageIdentity | None = None,
    artifact_filename_identity: SourceImageIdentity | None = None,
    variable_components: Sequence[type[Axis]] = (),
    source_paths: Sequence[str] = (),
    pipeline_position: int | None = None,
    output_plan: ArtifactOutputPlan,
) -> MaterializationBatch:
    """Prepare one exact batch for saving and immediate publication."""

    normalized_backends = BackendSequenceAuthority.normalize(backends)
    AllowedBackendsAuthority.validate(spec, normalized_backends)
    effective_backend_kwargs = BackendKwargsAuthority.normalize(backend_kwargs)
    if extra_inputs is None:
        effective_extra_inputs = {}
    else:
        effective_extra_inputs = extra_inputs

    ctx = MaterializationContext(
        base_path=path,
        backends=normalized_backends,
        backend_kwargs=effective_backend_kwargs,
        filemanager=filemanager,
        extra_inputs=effective_extra_inputs,
        context=context,
        artifact_source_identity=artifact_source_identity,
        artifact_filename_identity=artifact_filename_identity,
        variable_components=tuple(variable_components),
        write_mode=spec.write_mode,
        source_paths=tuple(str(p) for p in source_paths),
        pipeline_position=pipeline_position,
        output_plan=output_plan,
    )

    return MaterializationBatch.render(spec, data, ctx)


def materialize(
    spec: MaterializationSpec,
    data: MaterializationValue,
    path: str,
    filemanager: FileManager,
    backends: Sequence[str] | str,
    backend_kwargs: BackendKwargsInput = BACKEND_KWARGS_ABSENT,
    context: ExecutingContext | None = None,
    extra_inputs: dict | None = None,
    *,
    artifact_source_identity: SourceImageIdentity | None = None,
    artifact_filename_identity: SourceImageIdentity | None = None,
    variable_components: Sequence[type[Axis]] = (),
    source_paths: Sequence[str] = (),
    pipeline_position: int | None = None,
    output_plan: ArtifactOutputPlan,
) -> str:
    """Materialize data and return the primary path derived from its writer batch."""
    batch = prepare_materialization(
        spec,
        data,
        path,
        filemanager,
        backends,
        backend_kwargs,
        context=context,
        extra_inputs=extra_inputs,
        artifact_source_identity=artifact_source_identity,
        artifact_filename_identity=artifact_filename_identity,
        variable_components=variable_components,
        source_paths=source_paths,
        pipeline_position=pipeline_position,
        output_plan=output_plan,
    )
    batch.save()
    return batch.primary_path
