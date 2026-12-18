"""CellProfiler Analyst export projections.

This module intentionally builds render-only CPA views from existing OpenHCS
runtime artifacts. It does not make CPA tables a new semantic authority.
"""

from __future__ import annotations
from openhcs.core.boundary_coercion import require_instance

from typing import TypeAlias
from arraypipe.payload.runtime_image_values import ImagePayload
AnalystValue: TypeAlias = int | float | str | bytes | None


from functools import singledispatch
from numbers import Integral, Real
from types import NoneType
import numpy as _np_scalar


@singledispatch
def _coerce_analyst_value(val: object) -> AnalystValue:
    raise TypeError(f"Unsupported CPA analyst value type: {type(val).__name__}")


@_coerce_analyst_value.register(NoneType)
def _(val: None) -> AnalystValue:
    return None


@_coerce_analyst_value.register(bool)
def _(val: bool) -> AnalystValue:
    return int(val)


@_coerce_analyst_value.register(int)
def _(val: int) -> AnalystValue:
    return val


@_coerce_analyst_value.register(float)
def _(val: float) -> AnalystValue:
    return val


@_coerce_analyst_value.register(str)
def _(val: str) -> AnalystValue:
    return val


@_coerce_analyst_value.register(bytes)
def _(val: bytes) -> AnalystValue:
    return val


@_coerce_analyst_value.register(_np_scalar.floating)
def _(val: _np_scalar.floating) -> AnalystValue:
    return float(val)


@_coerce_analyst_value.register(Integral)
def _(val: Integral) -> AnalystValue:
    return int(val)


@_coerce_analyst_value.register(Real)
def _(val: Real) -> AnalystValue:
    return float(val)


@singledispatch
def _coerce_cpa_required_int(val: object) -> int:
    raise TypeError(f"Unsupported CPA integer field type: {type(val).__name__}")


@_coerce_cpa_required_int.register(int)
def _(val: int) -> int:
    return int(val)


@_coerce_cpa_required_int.register(float)
def _(val: float) -> int:
    return int(val)


@_coerce_cpa_required_int.register(str)
def _(val: str) -> int:
    return int(val)


@_coerce_cpa_required_int.register(bytes)
def _(val: bytes) -> int:
    return int(val)


@_coerce_cpa_required_int.register(Integral)
def _(val: Integral) -> int:
    return int(val)

from collections import defaultdict
from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass, replace

from arraypipe.artifact_store.runtime_artifact_batch import RuntimeArtifactBatch
from arraypipe.artifact_store.runtime_artifact_records import StoredRuntimeValue
from arraypipe.artifacts.payload_kinds import (
    ImageArtifactType,
    MeasurementBearingArtifactType,
    RelationshipsArtifactType,
)
from arraypipe.artifacts.specs import ArtifactSpecCollection
from arraypipe.context.processing_context import ExecutingContext
from arraypipe.measurements.concatenated_columnar_rows import ConcatenatedColumnarRows
from arraypipe.measurements.measurement_sparse_columnar_rows import (
    MeasurementSparseColumnarRows,
)
from arraypipe.measurements.runtime_measurements import (
    MeasurementScope,
    MeasurementSubject,
    RuntimeScopedMeasurementTable,
)
from arraypipe.object_labels.runtime_relationships import ObjectRelationship
from arraypipe.payload.field_spec import FieldSpec
from arraypipe.payload.runtime_tabular_values import ColumnarRows
from arraypipe.source.source_binding_plans import CompiledSourceBindingPlan
from arraypipe.source.source_metadata import SourceMetadataScalar

from openhcs.interop.cellprofiler.analyst_export_channel_specs import (
    CPAImageChannelSpec,
)
from openhcs.interop.cellprofiler.analyst_export_settings import (
    CellProfilerDatabaseExportSettings,
)
_INDEX_LENGTH_NUMBER_ROSTER: tuple[str, ...] = ("Index", "Length", "Number")
from openhcs.interop.cellprofiler.analyst_projection import (
    CellProfilerAnalystProjection,
)
from openhcs.interop.cellprofiler.analyst_projection_types import CPARelationshipTable
from openhcs.interop.cellprofiler.database_column_dialect import (
    CellProfilerDatabaseColumnDialect,
)
from openhcs.interop.cellprofiler.database_column_mapping import (
    CellProfilerExperimentProjectionField,
    CellProfilerProjectedTable,
    CellProfilerSourceImageProjectionField,
)
from openhcs.interop.cellprofiler.image_set_numbering import (
    CellProfilerImageSetNumbering,
)
from openhcs.interop.cellprofiler.measurement_dialect import (
    CELLPROFILER_MEASUREMENT_DIALECT,
)
from openhcs.interop.cellprofiler.module_declarations import CellProfilerModule
from openhcs.interop.cellprofiler.analyst_projection_types import CPADeclaredDtype
from openhcs.interop.cellprofiler.database_column_mapping import CellProfilerImageAggregateStatistic
from collections.abc import Iterable
from arraypipe.measurements.measurement_row_values import MEASUREMENT_SPARSE_CELL
from types import MappingProxyType
from arraypipe.measurements.runtime_measurements import MeasurementTable
from arraypipe.object_labels.runtime_relationships import ObjectRelationshipDeclaration
from numbers import Real
from arraypipe.measurements.measurement_row_values import is_structural_missing_measurement_cell
import numpy as np
from arraypipe.source.source_image_identity import source_component_metadata_consensus

from base64 import b64encode
from collections.abc import Iterator
from io import BytesIO
from itertools import chain
from pathlib import Path
from PIL import Image
from arraypipe.axes.component_group_scope import RuntimeExecutionAxisScope
from arraypipe.measurements.measurement_row_materialization import (
    MeasurementTableRowLayout,
    measurement_table_row_layout_from_fields,
)
from arraypipe.measurements.runtime_measurements import (
    MeasurementRowAxisField,
    MeasurementRowValueField,
)
from arraypipe.measurements.wide_measurement_accumulator import WideMeasurementRowAccumulator
from arraypipe.payload.image_file_serialization import (
    ImageFileFormat,
    ImageFileRevision,
)
from arraypipe.payload.runtime_identifier import normalize_runtime_identifier
from arraypipe.source.source_image_provenance import SourceImageProvenance
from arraypipe.source.workspace_path_lookup import VirtualWorkspacePathLookup
from openhcs.interop.cellprofiler.database_column_dialect import (
    SubjectColumnDialect,
)

def _source_image_projection_values(
    source_path: Path,
    source_image_name: str,
    dialect: CellProfilerDatabaseColumnDialect,
    *,
    source_axis_indices: tuple[int, ...] = (),
) -> Mapping[str, AnalystValue]:
    header = ImageFileFormat.require_path(source_path).require_source_metadata(
        source_path
    )
    source_dtype, height, width = header.require_image_geometry()
    if np.issubdtype(source_dtype, np.integer):
        scaling = float(np.iinfo(source_dtype).max)
    else:
        scaling = 1.0
    values_by_field: dict[CellProfilerSourceImageProjectionField, AnalystValue] = {
        CellProfilerSourceImageProjectionField.FRAME: header.frame_for_source_indices(
            source_axis_indices
        ),
        CellProfilerSourceImageProjectionField.HEIGHT: height,
        CellProfilerSourceImageProjectionField.MD5_DIGEST: (
            ImageFileRevision.from_path(source_path).md5_digest()
        ),
        CellProfilerSourceImageProjectionField.SCALING: scaling,
        CellProfilerSourceImageProjectionField.SERIES: 0,
        CellProfilerSourceImageProjectionField.URL: source_path.resolve().as_uri(),
        CellProfilerSourceImageProjectionField.WIDTH: width,
    }
    source_image = dialect.for_source_image(source_image_name)
    return {
        source_image.feature_field(field.field_spec).name: value
        for field, value in values_by_field.items()
    }

def _merge_projected_row_values(
    target: dict[str, AnalystValue],
    additions: Mapping[str, object],
    *,
    owner: str,
) -> None:
    for field_name, value in additions.items():
        if field_name in target and target[field_name] != value:
            raise ValueError(
                f"{owner} has conflicting values for field {field_name!r}: "
                f"{target[field_name]!r} != {value!r}."
            )
        target[field_name] = _coerce_analyst_value(value)

def _thumbnail_png_base64(pixels: np.ndarray, *, auto_scale: bool) -> str:
    image = np.asarray(pixels)
    if image.dtype == bool:
        normalized = image.astype(np.float64)
    elif np.issubdtype(image.dtype, np.integer):
        normalized = image.astype(np.float64) / float(np.iinfo(image.dtype).max)
    elif np.issubdtype(image.dtype, np.floating):
        normalized = image.astype(np.float64, copy=False)
    else:
        raise TypeError(
            "CPA thumbnails require numeric or boolean image payloads, "
            f"got {image.dtype}."
        )
    if auto_scale and image.dtype != bool:
        normalized = (normalized - normalized.min()) / normalized.max()
    if normalized.ndim == 2:
        pil_image = Image.fromarray((normalized * 255).astype("uint8"), "L")
    elif normalized.ndim == 3 and normalized.shape[-1] == 3:
        pil_image = Image.fromarray((normalized * 255).astype("uint8"), "RGB")
    else:
        raise ValueError(
            "CPA thumbnails require a 2D grayscale or three-channel RGB image, "
            f"got shape {normalized.shape!r}."
        )
    major_axis = max(pil_image.size)
    minor_axis = 200 * min(pil_image.size) // major_axis
    thumbnail_size = (
        (200, minor_axis) if pil_image.size[0] == major_axis else (minor_axis, 200)
    )
    pil_image = pil_image.resize(thumbnail_size)
    output = BytesIO()
    pil_image.save(output, format="PNG")
    return b64encode(output.getvalue()).decode()

def _identity_field_spec(field_spec: FieldSpec) -> FieldSpec:
    return field_spec

@dataclass(frozen=True, slots=True)
class CPASubjectTableProjection(SubjectColumnDialect):
    """One measurement table and subject bound to CPA field projection state."""

    table: MeasurementTable
    field_projection_cache: dict[tuple[MeasurementSubject, str], FieldSpec | None]
    project_database_field: Callable[[FieldSpec], FieldSpec]

    def measurement_columns(
        self,
        rows: ColumnarRows,
    ) -> tuple[FieldSpec, ...]:
        """Project declared table fields while retaining row-owned feature names."""
        layout = measurement_table_row_layout_from_fields(self.table.rows.fields)
        structural_fields = (
            (
                self.dialect.image_id_field(),
                self.object_id_field(),
            )
            if self.subject.scope.is_object
            else (
                (self.dialect.image_id_field(),)
                if self.subject.scope.is_sample
                else ()
            )
        )
        projected_table_fields = tuple(
            projected
            for field in self.table.rows.fields
            for projected in (self._admitted_measurement_field(field.name),)
            if projected is not None
        )
        declared_fields = FieldSpec.merge_exact(
            (
                structural_fields,
                (
                    ()
                    if layout is MeasurementTableRowLayout.LONG
                    else projected_table_fields
                ),
            ),
            context=f"CPA table {self.table.name!r} declared fields",
        )
        declared_by_name = {
            field_spec.name: field_spec
            for field_spec in (*structural_fields, *projected_table_fields)
        }
        value_fields = tuple(
            field_spec
            for field_spec in self.table.rows.fields
            if field_spec.name in MeasurementRowValueField.field_names()
        )
        dynamic_dtype = value_fields[0].dtype if value_fields else None
        row_fields = tuple(
            declared_by_name.get(
                field_name,
                FieldSpec(field_name, dynamic_dtype, required=False),
            )
            for field_name in rows.columns
        )
        return FieldSpec.merge_exact(
            (
                declared_fields,
                row_fields,
            ),
            context=f"CPA table {self.table.name!r} fields",
        )

    def _admitted_measurement_field(
        self,
        field_name: str,
    ) -> FieldSpec | None:
        key = (self.subject, field_name)
        if key not in self.field_projection_cache:
            self.field_projection_cache[key] = self._project_measurement_field(
                field_name
            )
        return self.field_projection_cache[key]

    def _project_measurement_field(
        self,
        field_name: str,
    ) -> FieldSpec | None:
        normalized_field_name = normalize_runtime_identifier(field_name)
        row_identity = CELLPROFILER_MEASUREMENT_DIALECT.row_identity_contract
        if row_identity.selected_sample_identity_fields(
            frozenset((normalized_field_name,))
        ):
            return self.dialect.image_id_field()
        if self.subject.scope.is_object and (
            field_name == self.table.subject.object_id_field
            or row_identity.selected_object_identity_field(
                frozenset((normalized_field_name,))
            )
            is not None
        ):
            return self.object_id_field()
        if field_name in MeasurementRowAxisField.field_names():
            return None
        fields_by_name = {field.name: field for field in self.table.rows.fields}
        source_field = fields_by_name.get(field_name)
        if source_field is None:
            value_fields = tuple(
                field
                for field in self.table.rows.fields
                if field.name in MeasurementRowValueField.field_names()
            )
            value_field = value_fields[0] if value_fields else None
            source_field = FieldSpec(
                field_name,
                dtype=None if value_field is None else value_field.dtype,
                required=False,
            )
        feature_name = CELLPROFILER_MEASUREMENT_DIALECT.projected_feature_name(
            field_name,
            (),
        )
        projected_field = FieldSpec(
            feature_name,
            dtype=source_field.dtype,
            required=source_field.required,
        )
        projected_field = self.project_database_field(projected_field)
        return self.measurement_field(projected_field)

    def project_runtime_rows(
        self,
        rows: ColumnarRows,
    ) -> ColumnarRows:
        columns: dict[str, Sequence[object]] = {}
        fields: list[FieldSpec] = []
        for name in rows.columns:
            field = self._admitted_measurement_field(name)
            if field is None:
                continue
            values = rows.column_values(name)
            if field.name in columns:
                previous = ColumnarRows.column_array(columns[field.name])
                incoming = ColumnarRows.column_array(values)
                previous_present = np.fromiter(
                    (
                        not is_structural_missing_measurement_cell(value)
                        for value in previous
                    ),
                    dtype=bool,
                    count=len(previous),
                )
                incoming_present = np.fromiter(
                    (
                        not is_structural_missing_measurement_cell(value)
                        for value in incoming
                    ),
                    dtype=bool,
                    count=len(incoming),
                )
                if np.any(previous_present & incoming_present):
                    raise ValueError(
                        f"CPA row projection for table '{self.table.name}' would overwrite field {field.name!r}."
                    )
                merged = previous.astype(object, copy=True)
                merged[incoming_present] = incoming[incoming_present]
                columns[field.name] = merged
            else:
                columns[field.name] = values
            fields.append(field)
        declared = FieldSpec.merge_exact(
            (tuple(fields),), context=f"CPA table {self.table.name!r} projected fields"
        )
        return MeasurementSparseColumnarRows(MappingProxyType(columns), fields=declared)

@dataclass(slots=True)
class CPATableRowProjection:
    """Authoritative row projection for CPA-compatible table records."""

    dialect: CellProfilerDatabaseColumnDialect
    image_set_numbering: CellProfilerImageSetNumbering
    context: ExecutingContext | None = None

    def measurement_projections(
        self,
        scoped_table: RuntimeScopedMeasurementTable,
        *,
        projected_rows: ColumnarRows | None = None,
    ) -> Iterator[tuple[MeasurementSubject, ColumnarRows, tuple[FieldSpec, ...]]]:
        """Admit correlated rows and field declarations in one table epoch."""
        table = scoped_table.table
        admitted_fields: dict[tuple[MeasurementSubject, str], FieldSpec | None] = {}
        subject_rows = self._measurement_subject_rows(
            scoped_table, projected_rows=projected_rows
        )
        first_subject_rows = next(subject_rows, None)
        if first_subject_rows is None:
            first_subject_rows = (
                table.subject,
                MeasurementSparseColumnarRows(MappingProxyType({}), fields=()),
            )
        owner = table.measurement_feature_owner
        project_database_field = (
            owner.handle_measurement_projections()
            if owner is not None
            else _identity_field_spec
        )
        for subject, source_rows in chain((first_subject_rows,), subject_rows):
            subject_projection = CPASubjectTableProjection(
                dialect=self.dialect,
                table=table,
                subject=subject,
                field_projection_cache=admitted_fields,
                project_database_field=project_database_field,
            )
            rows = subject_projection.project_runtime_rows(source_rows)
            yield subject, rows, subject_projection.measurement_columns(rows)

    def _measurement_subject_rows(
        self,
        scoped_table: RuntimeScopedMeasurementTable,
        *,
        projected_rows: ColumnarRows | None = None,
    ) -> Iterator[tuple[MeasurementSubject, ColumnarRows]]:
        table = scoped_table.table
        if projected_rows is None:
            projected_rows = scoped_table.projected_rows_for(self.image_set_numbering)
        default_subject = table.subject.name or CELLPROFILER_MEASUREMENT_DIALECT.scope_name(table.subject.scope)
        if (
            table.subject.scope.is_run
            and measurement_table_row_layout_from_fields(table.rows.fields)
            is MeasurementTableRowLayout.WIDE
        ):
            yield table.subject, projected_rows
            return
        accumulator = WideMeasurementRowAccumulator(
            CELLPROFILER_MEASUREMENT_DIALECT.row_identity_contract
        )
        accumulator.add_declared_rows(
            projected_rows,
            CELLPROFILER_MEASUREMENT_DIALECT,
            default_subject=default_subject,
            default_scope=table.subject.scope,
            object_id_field=table.subject.object_id_field,
            qualifier_field_names=CELLPROFILER_MEASUREMENT_DIALECT.row_qualifier_field_names(),
        )
        object_subjects = accumulator.object_subjects()
        object_subject_set = frozenset(object_subjects)
        for (
            subject_name,
            subject_rows,
        ) in accumulator.columnar_rows_by_subject().items():
            subject = (
                MeasurementSubject(MeasurementScope.OBJECT, subject_name)
                if subject_name in object_subject_set
                else MeasurementSubject(table.subject.scope, subject_name)
            )
            yield subject, subject_rows

    def image_numbers_for_relationship(
        self, record: StoredRuntimeValue, relationship: ObjectRelationship
    ) -> dict[int, int]:
        """Admit the exact source endpoints consumed by relationship rows."""
        slice_indices = relationship.payload.slice_indices or (0,) * len(
            relationship.payload.source_ids
        )
        return self.image_set_numbering.for_source_slices(
            scope=record.key.scope,
            provenance=relationship.source_provenance,
            slice_indices=tuple(dict.fromkeys(slice_indices)),
            owner=relationship.name,
        )

    def relationship_rows(
        self,
        record: StoredRuntimeValue,
        relationship: ObjectRelationship,
    ) -> tuple[Mapping[str, AnalystValue], ...]:
        slice_indices = relationship.payload.slice_indices or (0,) * len(
            relationship.payload.source_ids
        )
        image_numbers_by_slice = self.image_numbers_for_relationship(
            record, relationship
        )
        return tuple(
            {
                "image_number1": image_numbers_by_slice[slice_index],
                "object_number1": int(source_id),
                "image_number2": image_numbers_by_slice[slice_index],
                "object_number2": int(target_id),
            }
            for source_id, target_id, slice_index in zip(
                relationship.payload.source_ids,
                relationship.payload.target_ids,
                slice_indices,
                strict=True,
            )
        )

    def collect_image_provenance(
        self,
        provenance: SourceImageProvenance,
        *,
        scope: RuntimeExecutionAxisScope,
        source_image_name: str,
        image_rows_by_number: dict[int, dict[str, AnalystValue]],
        source_metadata_by_image_number: dict[
            int,
            list[Mapping[str, SourceMetadataScalar]],
        ],
        source_axis_indices: tuple[int, ...] = (),
    ) -> None:
        """Fold typed source provenance directly into projected image rows."""

        plane_count = provenance.source_plane_count
        plane_indices = range(plane_count) if plane_count > 0 else range(1)
        for plane_index in plane_indices:
            plane_provenance = provenance.for_source_plane(plane_index)
            image_number = self.image_set_numbering.for_source_slice(
                scope=scope,
                provenance=provenance,
                slice_index=plane_index,
                owner=source_image_name,
            )
            image_id = self.dialect.image_id_field()
            target = image_rows_by_number.setdefault(
                image_number,
                {image_id.name: image_number},
            )
            values: dict[str, AnalystValue] = {}
            raw_source_path = plane_provenance.source_path
            if raw_source_path is not None:
                source_path = self._resolved_source_path(raw_source_path)
                source_image = self.dialect.for_source_image(source_image_name)
                values.update(source_image.file_values(source_path))
                # Every contributor must agree on the physical source. The held
                # image row already owns the derived file fields for that source.
                _merge_projected_row_values(
                    target,
                    values,
                    owner=f"CPA image {image_number}",
                )
                if source_path.is_file():
                    values[
                        source_image.feature_field(
                            CellProfilerSourceImageProjectionField.URL.field_spec,
                        ).name
                    ] = source_path.resolve().as_uri()
                    source_fields = tuple(
                        source_image.feature_field(field.field_spec).name
                        for field in CellProfilerSourceImageProjectionField
                    )
                    if not all(field in target for field in source_fields):
                        values.update(
                            _source_image_projection_values(
                                source_path,
                                source_image_name,
                                self.dialect,
                                source_axis_indices=source_axis_indices,
                            )
                        )
                    else:
                        frame = (
                            ImageFileFormat.require_path(source_path)
                            .require_source_metadata(source_path)
                            .frame_for_source_indices(source_axis_indices)
                            if source_axis_indices
                            else 0
                        )
                        values[
                            source_image.feature_field(
                                CellProfilerSourceImageProjectionField.FRAME.field_spec,
                            ).name
                        ] = frame
            component_metadata = plane_provenance.source_component_metadata
            metadata_items = {
                field_name: value
                for field_name, value in self.dialect.source_metadata_defaults().items()
            }
            if component_metadata is not None:
                metadata_items.update(
                    self.dialect.source_metadata_items(component_metadata)
                )
            if source_path is not None:
                for field_name, value in self.dialect.source_file_location_values(
                    source_path
                ).items():
                    metadata_items.setdefault(field_name, value)
            _merge_projected_row_values(
                target,
                values,
                owner=f"CPA image {image_number}",
            )
            source_metadata_by_image_number[image_number].append(metadata_items)

    @staticmethod
    def image_provenance_sources(
        tables: Sequence[RuntimeScopedMeasurementTable],
        records: Sequence[StoredRuntimeValue],
        image_channels: Sequence[CPAImageChannelSpec],
    ) -> Iterator[tuple[SourceImageProvenance, RuntimeExecutionAxisScope, str]]:
        """Visit measured and held source contributors in CPA admission order."""
        aliases = frozenset(channel.alias for channel in image_channels)
        for scoped in tables:
            provenance = scoped.table.source_provenance
            for alias in provenance.represented_source_image_names:
                if alias in aliases:
                    yield provenance.for_source_image(
                        alias
                    ), scoped.execution_scope, alias
        for channel in image_channels:
            for record in records:
                if record.key.name == channel.alias:
                    yield record.data.metadata.source_provenance, record.key.scope, channel.alias

    def collect_source_bound_image_provenance(
        self,
        *,
        source_binding_plan: CompiledSourceBindingPlan,
        image_inputs: ArtifactSpecCollection,
        image_channels: Sequence[CPAImageChannelSpec],
        axis_id: str,
        settings: CellProfilerDatabaseExportSettings,
        image_rows_by_number: dict[int, dict[str, AnalystValue]],
        source_metadata_by_image_number: dict[
            int, list[Mapping[str, SourceMetadataScalar]]
        ],
    ) -> None:
        """Project declared source occurrences for image sets actually exported."""

        channel_aliases = frozenset(channel.alias for channel in image_channels)
        selected_images = ArtifactSpecCollection(
            tuple(
                image_inputs.require_by_name_and_artifact_type(name, ImageArtifactType)
                for name in chain(
                    (channel.alias for channel in image_channels),
                    (
                        settings.thumbnail_image_names
                        if settings.write_image_thumbnails
                        else ()
                    ),
                )
            )
        )
        source_bindings = source_binding_plan.bindings_for_artifact_refs(
            selected_images.ref_set(),
        )
        if not source_bindings:
            return
        if self.context is None:
            if settings.write_image_thumbnails and any(
                binding.alias in settings.thumbnail_image_names
                for binding in source_bindings
            ):
                raise ValueError(
                    "CPA source-bound thumbnails require a runtime context."
                )
            return
        workspace = self.context.runtime_source_workspace_projections.projection_if_available()
        if workspace is None:
            if settings.write_image_thumbnails and any(
                binding.alias in settings.thumbnail_image_names
                for binding in source_bindings
            ):
                raise ValueError(
                    "CPA source-bound thumbnails require a source workspace."
                )
            return
        scope = RuntimeExecutionAxisScope(axis_id)
        for binding in source_bindings:
            for path, projection in workspace.source_occurrences_for_binding(
                binding, axis_id=axis_id
            ):
                lookup = VirtualWorkspacePathLookup.from_paths(path, path)
                provenance = SourceImageProvenance(
                    source_path=path,
                    source_component_metadata=workspace.source_metadata_for(lookup),
                    source_image_names=(binding.alias,),
                )
                if (
                    self.image_set_numbering.existing_number_for_source_slice(
                        scope=scope,
                        provenance=provenance,
                        slice_index=0,
                        owner=binding.alias,
                    )
                    is None
                ):
                    continue
                selection = binding.explicit_source
                if selection is not None and (
                    selection.series not in (None, "0")
                    or selection.index not in (None, "0")
                ):
                    raise ValueError(
                        f"CPA source image {binding.alias!r} requires format-owned "
                        "Frame/Series projection for its embedded source selection."
                    )
                if binding.alias in channel_aliases:
                    self.collect_image_provenance(
                        provenance,
                        scope=scope,
                        source_image_name=binding.alias,
                        image_rows_by_number=image_rows_by_number,
                        source_metadata_by_image_number=source_metadata_by_image_number,
                        source_axis_indices=projection.ref.source_axis_indices,
                    )

                if (
                    settings.write_image_thumbnails
                    and binding.alias in settings.thumbnail_image_names
                ):
                    (payload,) = workspace.load_binding_payloads(
                        (path,),
                        binding=binding,
                        filemanager=self.context.filemanager,
                    )
                    self.collect_image_thumbnail(
                        payload,
                        scope=scope,
                        image_name=binding.alias,
                        settings=settings,
                        image_rows_by_number=image_rows_by_number,
                    )

    def collect_image_thumbnail(
        self,
        payload: ImagePayload,
        *,
        scope: RuntimeExecutionAxisScope,
        image_name: str,
        settings: CellProfilerDatabaseExportSettings,
        image_rows_by_number: dict[int, dict[str, AnalystValue]],
    ) -> None:
        """Render the selected named pixels into their exact source image rows."""
        provenance = payload.metadata.source_provenance
        image_numbers = self.image_numbers_for_provenance(
            provenance,
            scope=scope,
            owner=image_name,
        )
        pixels = np.asarray(payload.data)
        planes = self._thumbnail_planes(pixels, len(image_numbers))
        thumbnail_field = self.dialect.for_source_image(image_name).thumbnail_field()
        image_id_field = self.dialect.image_id_field()
        for image_number, plane in zip(image_numbers, planes, strict=True):
            target = image_rows_by_number.setdefault(
                image_number,
                {image_id_field.name: image_number},
            )
            _merge_projected_row_values(
                target,
                {
                    thumbnail_field.name: _thumbnail_png_base64(
                        plane,
                        auto_scale=settings.auto_scale_thumbnail_intensities,
                    )
                },
                owner=f"CPA image {image_number}",
            )

    @staticmethod
    def _thumbnail_planes(
        pixels: np.ndarray,
        plane_count: int,
    ) -> tuple[np.ndarray, ...]:
        if plane_count <= 1:
            return (pixels,)
        if pixels.ndim < 3 or pixels.shape[0] != plane_count:
            raise ValueError(
                "CPA thumbnail image stack does not match its source-plane count: "
                f"shape={pixels.shape!r}, planes={plane_count}."
            )
        return tuple(pixels[index] for index in range(plane_count))

    def image_numbers_for_provenance(
        self,
        provenance: SourceImageProvenance,
        *,
        scope: RuntimeExecutionAxisScope,
        owner: str,
    ) -> tuple[int, ...]:
        plane_count = provenance.source_plane_count
        plane_indices = range(plane_count) if plane_count > 0 else range(1)
        return tuple(
            self.image_set_numbering.for_source_slice(
                scope=scope,
                provenance=provenance,
                slice_index=plane_index,
                owner=owner,
            )
            for plane_index in plane_indices
        )

    def _resolved_source_path(self, source_path: str) -> Path:
        if (context := self.context) is not None:
            return context.resolve_virtual_source_path(source_path)
        return Path(source_path).resolve(strict=False)

    def required_int(
        self,
        row: Mapping[str, object],
        field_spec: FieldSpec,
        table_name: str,
    ) -> int:
        if field_spec.name not in row:
            raise ValueError(
                f"CPA export requires field {field_spec.name!r} in table "
                f"'{table_name}'."
            )
        value = row[field_spec.name]
        try:
            return _coerce_cpa_required_int(value)
        except (TypeError, ValueError) as exc:
            raise ValueError(
                f"CPA export requires integer field {field_spec.name!r} in "
                f"table '{table_name}', got {value!r}."
            ) from exc



@dataclass(frozen=True, slots=True)
class CellProfilerAnalystProjectionBuilder:
    """Build CPA projection records from typed OpenHCS runtime values."""

    source_binding_plan: CompiledSourceBindingPlan
    dialect: CellProfilerDatabaseColumnDialect | None = None
    context: ExecutingContext | None = None

    def __post_init__(self) -> None:
        if self.dialect is not None and not isinstance(
            self.dialect,
            CellProfilerDatabaseColumnDialect,
        ):
            raise TypeError(
                "CellProfilerAnalystProjectionBuilder.dialect must be "
                "CellProfilerDatabaseColumnDialect, got "
                f"{type(self.dialect).__name__}."
            )

    def build(
        self,
        artifact_batch: RuntimeArtifactBatch,
        settings: CellProfilerDatabaseExportSettings,
        image_channels: Sequence[CPAImageChannelSpec],
        *,
        map_partition_invocations: (
            Callable[[Callable[[object], object], Sequence[object]], tuple[object, ...]]
            | None
        ) = None,
    ) -> CellProfilerAnalystProjection:
        if not isinstance(artifact_batch, RuntimeArtifactBatch):
            raise TypeError(
                "CellProfilerAnalystProjectionBuilder.build requires "
                "RuntimeArtifactBatch."
            )
        if not isinstance(settings, CellProfilerDatabaseExportSettings):
            raise TypeError(
                "CellProfilerAnalystProjectionBuilder.build requires "
                "CellProfilerDatabaseExportSettings."
            )
        self._validate_image_channels(artifact_batch, image_channels)
        image_inputs = ArtifactSpecCollection(
            artifact_batch.specs_of_type(ImageArtifactType)
        )
        if settings.write_image_thumbnails:
            for image_name in settings.thumbnail_image_names:
                image_inputs.require_by_name_and_artifact_type(
                    image_name, ImageArtifactType
                )

        dialect = self._dialect(settings)
        row_projection = CPATableRowProjection(
            dialect,
            CellProfilerImageSetNumbering(
                artifact_batch.source_image_set_identity_policy
            ),
            self.context,
        )
        image_subject = MeasurementSubject(
            MeasurementScope.SAMPLE,
            CELLPROFILER_MEASUREMENT_DIALECT.scope_name(MeasurementScope.SAMPLE),
        )
        image_rows_by_number: dict[int, dict[str, AnalystValue]] = {}
        source_metadata_by_image_number: dict[
            int,
            list[Mapping[str, SourceMetadataScalar]],
        ] = defaultdict(list)
        image_columns: tuple[FieldSpec, ...] = (
            row_projection.dialect.image_id_field(),
            *(
                field_spec
                for channel in image_channels
                for source_image in (dialect.for_source_image(channel.alias),)
                for field_spec in (
                    source_image.path_field(),
                    source_image.file_field(),
                    *(
                        source_image.feature_field(feature.field_spec)
                        for feature in CellProfilerSourceImageProjectionField
                    ),
                )
            ),
            *(
                dialect.group_field(group_name)
                for group_name in _INDEX_LENGTH_NUMBER_ROSTER
            ),
            *(
                dialect.for_source_image(image_name).thumbnail_field()
                for image_name in settings.thumbnail_image_names
            ),
        )
        experiment_rows: list[Mapping[str, AnalystValue]] = []
        experiment_columns = tuple(
            field.field_spec for field in CellProfilerExperimentProjectionField
        )
        object_rows_by_subject: dict[MeasurementSubject, list[ColumnarRows]] = {}
        object_columns_by_subject: dict[
            MeasurementSubject,
            tuple[FieldSpec, ...],
        ] = {}
        relationship_rows_by_name: dict[str, list[Mapping[str, AnalystValue]]] = defaultdict(
            list
        )
        relationship_declarations_by_name: dict[
            str,
            tuple[str, str, str, int | None],
        ] = {}

        measurement_inputs = frozenset(
            (spec.name, spec.artifact_type)
            for spec in artifact_batch.input_specs
            if issubclass(spec.artifact_type, MeasurementBearingArtifactType)
        )
        measurement_tables = {
            axis_id: tuple(
                RuntimeScopedMeasurementTable(
                    table,
                    record_identity=record.location.path,
                    execution_scope=record.key.scope,
                )
                for record in records
                if (record.key.name, record.key.artifact_type) in measurement_inputs
                for table in record.key.artifact_type.measurement_tables(
                    record,
                    CELLPROFILER_MEASUREMENT_DIALECT,
                )
            )
            for axis_id, records in artifact_batch.records_by_axis.items()
        }
        image_records = artifact_batch.records_of_type(ImageArtifactType)
        relationship_records = artifact_batch.records_of_type(RelationshipsArtifactType)
        sources_by_axis = {
            axis_id: tuple(
                row_projection.image_provenance_sources(
                    measurement_tables[axis_id], image_records[axis_id], image_channels
                )
            )
            for axis_id in artifact_batch.records_by_axis
        }
        projected_by_axis: dict[str, CellProfilerAnalystProjection] = {}
        # Source-bound thumbnail loading remains the original serial owner.
        # Its pixel materialization cannot be duplicated merely to admit numbers.
        if (
            map_partition_invocations is not None
            and len(measurement_tables) > 1
            and not settings.write_image_thumbnails
        ):
            partition_rows = {}
            for axis_id, tables in measurement_tables.items():
                partition_rows[axis_id] = tuple(
                    scoped.table.subject.scope.project_cpa_rows(
                        scoped, row_projection
                    )
                    for scoped in tables
                )
                for provenance, scope, alias in sources_by_axis[axis_id]:
                    row_projection.image_numbers_for_provenance(
                        provenance, scope=scope, owner=alias
                    )
                if settings.wants_relationship_tables:
                    for record in relationship_records[axis_id]:
                        row_projection.image_numbers_for_relationship(
                            record, require_instance(record.data, ObjectRelationship)
                        )
            worker_projection = replace(row_projection, context=None)
            projected_partitions = map_partition_invocations(
                CellProfilerAnalystProjectionBuilder.project_measurement_partition,
                tuple(
                    (worker_projection, tables, partition_rows[axis_id])
                    for axis_id, tables in measurement_tables.items()
                ),
            )
            projected_by_axis = dict(
                zip(
                    measurement_tables,
                    tuple(
                        require_instance(partition, CellProfilerAnalystProjection)
                        for partition in projected_partitions
                    ),
                    strict=True,
                )
            )
        for axis_id in artifact_batch.records_by_axis:
            prepared = projected_by_axis.get(axis_id)
            if prepared is None:
                image_columns, experiment_columns = self._collect_measurements(
                    tables=measurement_tables[axis_id],
                    row_projection=row_projection,
                    image_rows_by_number=image_rows_by_number,
                    image_columns=image_columns,
                    experiment_rows=experiment_rows,
                    experiment_columns=experiment_columns,
                    object_rows_by_subject=object_rows_by_subject,
                    object_columns_by_subject=object_columns_by_subject,
                )
            else:
                image_columns, experiment_columns = self._collect_partition(
                    prepared,
                    row_projection=row_projection,
                    image_rows_by_number=image_rows_by_number,
                    image_columns=image_columns,
                    experiment_rows=experiment_rows,
                    experiment_columns=experiment_columns,
                    object_rows_by_subject=object_rows_by_subject,
                    object_columns_by_subject=object_columns_by_subject,
                )
            for provenance, scope, alias in sources_by_axis[axis_id]:
                row_projection.collect_image_provenance(
                    provenance,
                    scope=scope,
                    source_image_name=alias,
                    image_rows_by_number=image_rows_by_number,
                    source_metadata_by_image_number=source_metadata_by_image_number,
                )
            row_projection.collect_source_bound_image_provenance(
                source_binding_plan=self.source_binding_plan,
                image_inputs=image_inputs,
                image_channels=image_channels,
                axis_id=axis_id,
                settings=settings,
                image_rows_by_number=image_rows_by_number,
                source_metadata_by_image_number=source_metadata_by_image_number,
            )
            if settings.write_image_thumbnails:
                self._collect_image_thumbnails(
                    image_inputs=image_inputs,
                    records=image_records[axis_id],
                    settings=settings,
                    row_projection=row_projection,
                    image_rows_by_number=image_rows_by_number,
                )
            if settings.wants_relationship_tables:
                self._collect_relationships(
                    records=relationship_records[axis_id],
                    row_projection=row_projection,
                    relationship_rows_by_name=relationship_rows_by_name,
                    relationship_declarations_by_name=(
                        relationship_declarations_by_name
                    ),
                )
        all_measurement_tables = tuple(
            scoped_table.table
            for tables in measurement_tables.values()
            for scoped_table in tables
        )
        for table in CellProfilerModule.derive_experiment_measurement_tables(
            all_measurement_tables
        ):
            image_columns, experiment_columns = self._collect_measurement_table(
                scoped_table=RuntimeScopedMeasurementTable(table=table),
                row_projection=row_projection,
                image_rows_by_number=image_rows_by_number,
                image_columns=image_columns,
                experiment_rows=experiment_rows,
                experiment_columns=experiment_columns,
                object_rows_by_subject=object_rows_by_subject,
                object_columns_by_subject=object_columns_by_subject,
            )
        source_metadata_columns = self._collect_common_source_metadata(
            source_metadata_by_image_number=source_metadata_by_image_number,
            declared_fields=self.source_binding_plan.metadata_fields,
            row_projection=row_projection,
            image_rows_by_number=image_rows_by_number,
        )
        image_columns = FieldSpec.merge_exact(
            (image_columns, source_metadata_columns),
            context=f"CPA table {dialect.image_table_name()!r} fields",
        )
        self._collect_image_group_values(
            image_rows_by_number,
            row_projection=row_projection,
        )

        if projected_by_axis:
            # Numbering keys include the axis namespace. Complete axis joins
            # therefore have disjoint object identities and need no global join.
            object_tables = tuple(
                CellProfilerProjectedTable(
                    table_name=row_projection.dialect.object_table_name(
                        subject.object_name
                    ),
                    rows=ConcatenatedColumnarRows(tuple(rows)),
                    columns=object_columns_by_subject[subject],
                    subject=subject,
                )
                for subject, rows in object_rows_by_subject.items()
            )
        else:
            object_tables = self._join_object_tables(
                object_rows_by_subject,
                object_columns_by_subject,
                row_projection=row_projection,
            )
        image_columns = self._collect_image_aggregates(
            settings=settings,
            object_tables=tuple(
                _item
                for table in object_tables
                for _item in table.for_table_build(settings)
            ),
            image_rows_by_number=image_rows_by_number,
            image_columns=image_columns,
            row_projection=row_projection,
        )
        relationship_tables = tuple(
            CPARelationshipTable(
                table_name=dialect.relationship_table_name(table_name),
                rows=tuple(rows),
                relationship=relationship_declarations_by_name[table_name][0],
                object_name1=relationship_declarations_by_name[table_name][1],
                object_name2=relationship_declarations_by_name[table_name][2],
                module_number=relationship_declarations_by_name[table_name][3],
            )
            for table_name, rows in relationship_rows_by_name.items()
        )
        return CellProfilerAnalystProjection(
            image_table=CellProfilerProjectedTable(
                table_name=dialect.image_table_name(),
                rows=MeasurementSparseColumnarRows.from_rows(
                    tuple(
                        row
                        for _image_number, row in sorted(image_rows_by_number.items())
                    ),
                    fields=image_columns,
                ),
                columns=image_columns,
                subject=image_subject,
            ),
            object_tables=object_tables,
            relationship_tables=relationship_tables,
            experiment_table=CellProfilerProjectedTable(
                table_name=dialect.object_table_name("Experiment"),
                rows=MeasurementSparseColumnarRows.from_rows(
                    tuple(experiment_rows or ({},)),
                    fields=experiment_columns,
                ),
                columns=experiment_columns,
                subject=MeasurementSubject(
                    MeasurementScope.RUN,
                    "Experiment",
                ),
            ),
            image_channels=tuple(image_channels),
            image_set_numbering=row_projection.image_set_numbering,
        )

    @staticmethod
    def project_measurement_partition(
        invocation: tuple[
            CPATableRowProjection,
            tuple[RuntimeScopedMeasurementTable, ...],
            tuple[ColumnarRows | None, ...],
        ],
    ) -> CellProfilerAnalystProjection:
        """Complete the measurement tables in one admitted axis namespace."""
        projection, tables, rows = invocation
        projected = tuple(
            (
                tuple(
                    projection.measurement_projections(
                        scoped,
                        projected_rows=prepared,
                    )
                )
                if prepared is not None
                else ()
            )
            for scoped, prepared in zip(tables, rows, strict=True)
        )
        image_rows: dict[int, dict[str, AnalystValue]] = {}
        experiment_rows: list[Mapping[str, AnalystValue]] = []
        object_rows: dict[MeasurementSubject, list[ColumnarRows]] = {}
        object_columns: dict[MeasurementSubject, tuple[FieldSpec, ...]] = {}
        image_columns, experiment_columns = (
            CellProfilerAnalystProjectionBuilder._collect_measurements(
                tables=tables,
                projections=projected,
                row_projection=projection,
                image_rows_by_number=image_rows,
                image_columns=(),
                experiment_rows=experiment_rows,
                experiment_columns=(),
                object_rows_by_subject=object_rows,
                object_columns_by_subject=object_columns,
            )
        )
        return CellProfilerAnalystProjection(
            image_table=CellProfilerProjectedTable(
                table_name=projection.dialect.image_table_name(),
                rows=MeasurementSparseColumnarRows.from_rows(
                    tuple(image_rows.values()),
                    fields=image_columns,
                ),
                columns=image_columns,
                subject=MeasurementSubject(
                    MeasurementScope.SAMPLE,
                    CELLPROFILER_MEASUREMENT_DIALECT.scope_name(
                        MeasurementScope.SAMPLE
                    ),
                ),
            ),
            experiment_table=CellProfilerProjectedTable(
                table_name=projection.dialect.object_table_name("Experiment"),
                rows=MeasurementSparseColumnarRows.from_rows(
                    tuple(experiment_rows),
                    fields=experiment_columns,
                ),
                columns=experiment_columns,
                subject=MeasurementSubject(MeasurementScope.RUN, "Experiment"),
            ),
            object_tables=CellProfilerAnalystProjectionBuilder._join_object_tables(
                object_rows, object_columns, row_projection=projection
            ),
            relationship_tables=(),
        )

    def _collect_image_thumbnails(
        self,
        *,
        image_inputs: ArtifactSpecCollection,
        records: Sequence[StoredRuntimeValue],
        settings: CellProfilerDatabaseExportSettings,
        row_projection: CPATableRowProjection,
        image_rows_by_number: dict[int, dict[str, AnalystValue]],
    ) -> None:
        for image_name in settings.thumbnail_image_names:
            spec = image_inputs.require_by_name_and_artifact_type(
                image_name, ImageArtifactType
            )
            if self.source_binding_plan.declares_artifact_ref(spec.ref()):
                continue  # The declared source-occurrence owner projects these pixels.
            for record in records:
                if record.key.name == image_name:
                    row_projection.collect_image_thumbnail(
                        record.data,
                        scope=record.key.scope,
                        image_name=image_name,
                        settings=settings,
                        image_rows_by_number=image_rows_by_number,
                    )

    def _dialect(
        self,
        settings: CellProfilerDatabaseExportSettings,
    ) -> CellProfilerDatabaseColumnDialect:
        if self.dialect is not None:
            return self.dialect
        return CellProfilerDatabaseColumnDialect(settings.table_prefix)

    @staticmethod
    def _join_object_tables(
        object_rows_by_subject: Mapping[MeasurementSubject, Sequence[ColumnarRows]],
        object_columns_by_subject: Mapping[MeasurementSubject, tuple[FieldSpec, ...]],
        *,
        row_projection: CPATableRowProjection,
    ) -> tuple[CellProfilerProjectedTable, ...]:
        object_table_values: list[CellProfilerProjectedTable] = []
        for subject, rows in object_rows_by_subject.items():
            object_name = subject.object_name
            if object_name is None:
                raise ValueError("CPA object table requires an object subject.")
            object_table_values.append(
                CellProfilerProjectedTable.from_columnar_batches(
                    table_name=row_projection.dialect.object_table_name(object_name),
                    batches=rows,
                    columns=object_columns_by_subject[subject],
                    identity_fields=(
                        row_projection.dialect.image_id_field().name,
                        row_projection.dialect.for_subject(subject).object_id_field().name,
                    ),
                    subject=subject,
                )
            )
        return tuple(object_table_values)

    @classmethod
    def _collect_partition(
        cls,
        prepared: CellProfilerAnalystProjection,
        *,
        row_projection: CPATableRowProjection,
        image_rows_by_number: dict[int, dict[str, AnalystValue]],
        image_columns: tuple[FieldSpec, ...],
        experiment_rows: list[Mapping[str, AnalystValue]],
        experiment_columns: tuple[FieldSpec, ...],
        object_rows_by_subject: dict[MeasurementSubject, list[ColumnarRows]],
        object_columns_by_subject: dict[MeasurementSubject, tuple[FieldSpec, ...]],
    ) -> tuple[tuple[FieldSpec, ...], tuple[FieldSpec, ...]]:
        image = prepared.image_table
        image_columns = FieldSpec.merge_exact(
            (image_columns, image.columns),
            context=f"CPA table {image.table_name!r} fields",
        )
        cls._collect_image_rows(
            owner=image.table_name,
            rows=image.rows.iter_row_mappings(),
            row_projection=row_projection,
            target=image_rows_by_number,
        )
        experiment = prepared.experiment_table
        experiment_columns = FieldSpec.merge_exact(
            (experiment_columns, experiment.columns),
            context=f"CPA table {experiment.table_name!r} fields",
        )
        cls._merge_experiment_rows(
            owner=experiment.table_name,
            rows=experiment.rows.iter_row_mappings(),
            target=experiment_rows,
        )
        for table in prepared.object_tables:
            subject = table.subject
            if subject is None:
                raise ValueError("CPA object table requires an object subject.")
            subject.for_subject_collect_partition()
            object_columns_by_subject[subject] = FieldSpec.merge_exact(
                (object_columns_by_subject.get(subject, ()), table.columns),
                context=f"CPA table {table.table_name!r} fields",
            )
            object_rows_by_subject.setdefault(subject, []).append(table.rows)
        return image_columns, experiment_columns

    @classmethod
    def _collect_measurements(
        cls,
        *,
        tables: Sequence[RuntimeScopedMeasurementTable],
        row_projection: CPATableRowProjection,
        image_rows_by_number: dict[int, dict[str, AnalystValue]],
        object_rows_by_subject: dict[
            MeasurementSubject,
            list[ColumnarRows],
        ],
        image_columns: tuple[FieldSpec, ...],
        experiment_rows: list[Mapping[str, AnalystValue]],
        experiment_columns: tuple[FieldSpec, ...],
        object_columns_by_subject: dict[
            MeasurementSubject,
            tuple[FieldSpec, ...],
        ],
        projections: (
            Sequence[
                Sequence[tuple[MeasurementSubject, ColumnarRows, tuple[FieldSpec, ...]]]
            ]
            | None
        ) = None,
    ) -> tuple[tuple[FieldSpec, ...], tuple[FieldSpec, ...]]:
        for scoped_table, projected in zip(
            tables,
            (None for _ in tables) if projections is None else projections,
            strict=True,
        ):
            image_columns, experiment_columns = cls._collect_measurement_table(
                scoped_table=scoped_table,
                projections=projected,
                row_projection=row_projection,
                image_rows_by_number=image_rows_by_number,
                image_columns=image_columns,
                experiment_rows=experiment_rows,
                experiment_columns=experiment_columns,
                object_rows_by_subject=object_rows_by_subject,
                object_columns_by_subject=object_columns_by_subject,
            )
        return image_columns, experiment_columns

    @classmethod
    def _collect_measurement_table(
        cls,
        *,
        scoped_table: RuntimeScopedMeasurementTable,
        row_projection: CPATableRowProjection,
        image_rows_by_number: dict[int, dict[str, AnalystValue]],
        image_columns: tuple[FieldSpec, ...],
        experiment_rows: list[Mapping[str, AnalystValue]],
        experiment_columns: tuple[FieldSpec, ...],
        object_rows_by_subject: dict[
            MeasurementSubject,
            list[ColumnarRows],
        ],
        object_columns_by_subject: dict[
            MeasurementSubject,
            tuple[FieldSpec, ...],
        ],
        projections: (
            Sequence[tuple[MeasurementSubject, ColumnarRows, tuple[FieldSpec, ...]]]
            | None
        ) = None,
    ) -> tuple[tuple[FieldSpec, ...], tuple[FieldSpec, ...]]:
        table = scoped_table.table
        if not table.subject.scope.exports_to_cpa_tables:
            return image_columns, experiment_columns
        for subject, rows, columns in (
            row_projection.measurement_projections(scoped_table)
            if projections is None
            else projections
        ):
            if subject.scope.is_sample:
                image_table_name = row_projection.dialect.image_table_name()
                image_columns = FieldSpec.merge_exact(
                    (image_columns, columns),
                    context=f"CPA table {image_table_name!r} fields",
                )
                cls._collect_image_rows(
                    owner=table.name,
                    rows=rows,
                    row_projection=row_projection,
                    target=image_rows_by_number,
                )
                continue
            if subject.scope.is_run:
                experiment_table_name = row_projection.dialect.object_table_name(
                    "Experiment"
                )
                experiment_columns = FieldSpec.merge_exact(
                    (experiment_columns, columns),
                    context=f"CPA table {experiment_table_name!r} fields",
                )
                cls._merge_experiment_rows(
                    owner=table.name,
                    rows=rows.iter_row_mappings(),
                    target=experiment_rows,
                )
                continue
            object_name = subject.object_name
            if object_name is None:
                raise ValueError("CPA object table requires an object subject.")
            object_rows = object_rows_by_subject.setdefault(subject, [])
            object_table_name = row_projection.dialect.object_table_name(object_name)
            object_columns_by_subject[subject] = FieldSpec.merge_exact(
                (object_columns_by_subject.get(subject, ()), columns),
                context=f"CPA table {object_table_name!r} fields",
            )
            cls._merge_object_rows(
                table=table,
                rows=rows,
                subject=subject,
                row_projection=row_projection,
                target=object_rows,
            )
        return image_columns, experiment_columns

    @staticmethod
    def _collect_image_rows(
        *,
        owner: str,
        rows: Iterable[Mapping[str, object]] | ColumnarRows,
        row_projection: CPATableRowProjection,
        target: dict[int, dict[str, AnalystValue]],
    ) -> None:
        image_id_field = row_projection.dialect.image_id_field()
        for row in (
            rows.iter_row_mappings() if isinstance(rows, ColumnarRows) else rows
        ):
            image_number = row_projection.required_int(
                row,
                image_id_field,
                owner,
            )
            projected_row = target.setdefault(
                image_number,
                {image_id_field.name: image_number},
            )
            _merge_projected_row_values(
                projected_row,
                row,
                owner=f"CPA image {image_number}",
            )

    @staticmethod
    def _merge_experiment_rows(
        *,
        owner: str,
        rows: Iterable[Mapping[str, object]],
        target: list[Mapping[str, AnalystValue]],
    ) -> None:
        row_tuple = tuple(rows)
        if len(row_tuple) > 1:
            raise ValueError(
                f"CPA experiment measurement table '{owner}' must contain "
                f"at most one row, got {len(row_tuple)}."
            )
        if not row_tuple:
            return
        if not target:
            target.append({k: _coerce_analyst_value(v) for k, v in row_tuple[0].items()})
            return
        merged = dict(target[0])
        for field_name, value in row_tuple[0].items():
            if field_name in merged and merged[field_name] != value:
                raise ValueError(
                    "CPA experiment measurements have conflicting values for "
                    f"field {field_name!r}: {merged[field_name]!r} != {value!r}."
                )
            merged[field_name] = _coerce_analyst_value(value)
        target[0] = merged

    def _collect_relationships(
        self,
        *,
        records: Sequence[StoredRuntimeValue],
        row_projection: CPATableRowProjection,
        relationship_rows_by_name: dict[str, list[Mapping[str, AnalystValue]]],
        relationship_declarations_by_name: dict[
            str,
            tuple[str, str, str, int | None],
        ],
    ) -> None:
        for record in records:
            relationship = require_instance(record.data, ObjectRelationship)
            relationship_declaration = require_instance(relationship.declaration, ObjectRelationshipDeclaration)
            declaration = (
                relationship_declaration.relationship_type,
                relationship_declaration.source.name,
                relationship_declaration.target.name,
                relationship_declaration.producer_module_number,
            )
            existing = relationship_declarations_by_name.get(relationship.name)
            if existing is not None and existing != declaration:
                raise ValueError(
                    f"CPA relationship artifact '{relationship.name}' has "
                    f"conflicting declarations: {existing!r} != {declaration!r}."
                )
            relationship_declarations_by_name[relationship.name] = declaration
            rows = row_projection.relationship_rows(record, relationship)
            relationship_rows_by_name[relationship.name].extend(rows)

    @staticmethod
    def _collect_image_group_values(
        image_rows_by_number: dict[int, dict[str, AnalystValue]],
        *,
        row_projection: CPATableRowProjection,
    ) -> None:
        group_fields = tuple(
            row_projection.dialect.group_field(group_name)
            for group_name in _INDEX_LENGTH_NUMBER_ROSTER
        )
        image_numbers = tuple(sorted(image_rows_by_number))
        image_count = len(image_numbers)
        for index, image_number in enumerate(image_numbers, start=1):
            row = image_rows_by_number[image_number]
            row[group_fields[0].name] = index
            row[group_fields[1].name] = image_count
            row[group_fields[2].name] = 1

    @classmethod
    def _collect_image_aggregates(
        cls,
        *,
        settings: CellProfilerDatabaseExportSettings,
        object_tables: Sequence[CellProfilerProjectedTable],
        image_rows_by_number: dict[int, dict[str, AnalystValue]],
        image_columns: tuple[FieldSpec, ...],
        row_projection: CPATableRowProjection,
    ) -> tuple[FieldSpec, ...]:
        statistics = tuple(
            (name, reducer)
            for enabled, name, reducer in (
                (
                    settings.calculate_per_image_mean,
                    CellProfilerImageAggregateStatistic.MEAN,
                    np.nanmean,
                ),
                (
                    settings.calculate_per_image_median,
                    CellProfilerImageAggregateStatistic.MEDIAN,
                    np.nanmedian,
                ),
                (
                    settings.calculate_per_image_standard_deviation,
                    CellProfilerImageAggregateStatistic.STANDARD_DEVIATION,
                    np.nanstd,
                ),
            )
            if enabled
        )
        if not statistics:
            return image_columns
        image_id_field = row_projection.dialect.image_id_field()
        aggregate_fields: list[FieldSpec] = []
        for object_table in object_tables:
            subject = object_table.subject
            if subject is None:
                raise ValueError("CPA object aggregate requires an object subject.")
            subject.for_subject_collect_image_aggregates()
            object_id_field = row_projection.dialect.for_subject(subject).object_id_field()
            feature_fields = tuple(
                field_spec
                for field_spec in object_table.columns
                if field_spec.name not in {image_id_field.name, object_id_field.name}
                and cls._aggregate_field_is_numeric(
                    field_spec,
                    object_table.rows,
                )
            )
            physical_columns = {
                name: object_table.rows.column_values(name)
                for name in object_table.rows.columns
            }
            image_ids = tuple(
                row_projection.required_int(
                    {image_id_field.name: value},
                    image_id_field,
                    object_table.table_name,
                )
                for value in physical_columns[image_id_field.name]
            )
            indexes_by_image: dict[int, list[int]] = defaultdict(list)
            for index, image_number in enumerate(image_ids):
                indexes_by_image[image_number].append(index)
            feature_values = {
                field.name: ColumnarRows.column_array(
                    physical_columns.get(
                        field.name, (MEASUREMENT_SPARSE_CELL,) * len(image_ids)
                    )
                )
                for field in feature_fields
            }
            for statistic_name, reducer in statistics:
                for feature_field in feature_fields:
                    aggregate_field = row_projection.dialect.image_aggregate_field(
                        statistic_name,
                        feature_field,
                    )
                    aggregate_fields.append(aggregate_field)
                    source = feature_values[feature_field.name]
                    for image_number, indexes in indexes_by_image.items():
                        selected = source[indexes]
                        values = (
                            selected.astype(float, copy=False)
                            if selected.dtype.kind in "biuf"
                            else np.asarray(
                                [
                                    float(value)
                                    for value in selected
                                    if value is not None
                                    and not is_structural_missing_measurement_cell(
                                        value
                                    )
                                ],
                                dtype=float,
                            )
                        )
                        value = None if not values.size else float(reducer(values))
                        image_rows_by_number.setdefault(
                            image_number,
                            {image_id_field.name: image_number},
                        )[aggregate_field.name] = value
        return FieldSpec.merge_exact(
            (image_columns, tuple(aggregate_fields)),
            context=f"CPA table {row_projection.dialect.image_table_name()!r} fields",
        )

    @staticmethod
    def _aggregate_field_is_numeric(
        field_spec: FieldSpec,
        rows: ColumnarRows,
    ) -> bool:
        if field_spec.dtype is not None:
            matched = CPADeclaredDtype.match(field_spec.dtype)
            return False if matched is None else matched.is_numeric
        source = (
            rows.column_values(field_spec.name)
            if field_spec.name in rows.columns
            else ()
        )
        values = tuple(
            value
            for value in source
            if value is not None and not is_structural_missing_measurement_cell(value)
        )
        return bool(values) and all(
            isinstance(value, Real) and not isinstance(value, bool) for value in values
        )

    @classmethod
    def _collect_common_source_metadata(
        cls,
        *,
        source_metadata_by_image_number: Mapping[
            int,
            Sequence[Mapping[str, SourceMetadataScalar]],
        ],
        declared_fields: Sequence[FieldSpec],
        row_projection: CPATableRowProjection,
        image_rows_by_number: dict[int, dict[str, AnalystValue]],
    ) -> tuple[FieldSpec, ...]:
        source_fields = FieldSpec.merge_exact(
            (tuple(declared_fields),),
            context="CPA declared source metadata fields",
        )
        declared_by_name = {field.name: field for field in source_fields}
        for image_number, metadata_rows in source_metadata_by_image_number.items():
            if not metadata_rows:
                continue
            consensus = source_component_metadata_consensus(metadata_rows)
            common_metadata = {} if consensus is None else consensus
            projected_metadata = {
                row_projection.dialect.metadata_field(declared_by_name[key]).name: (
                    declared_by_name[key].coerce_scalar(value)
                )
                for key, value in common_metadata.items()
                if key in declared_by_name
            }
            _merge_projected_row_values(
                image_rows_by_number[image_number],
                projected_metadata,
                owner=f"CPA image {image_number}",
            )
        return tuple(
            row_projection.dialect.metadata_field(field_spec)
            for field_spec in source_fields
        )

    @staticmethod
    def _merge_object_rows(
        *,
        table: MeasurementTable,
        rows: ColumnarRows,
        subject: MeasurementSubject,
        row_projection: CPATableRowProjection,
        target: list[ColumnarRows],
    ) -> None:
        if not rows.row_count():
            return
        identities = (
            row_projection.dialect.image_id_field(),
            row_projection.dialect.for_subject(subject).object_id_field(),
        )
        columns = {name: rows.column_values(name) for name in rows.columns}
        for field_spec in identities:
            if field_spec.name not in columns:
                raise ValueError(
                    f"CPA export requires field {field_spec.name!r} in table '{table.name}'."
                )
            columns[field_spec.name] = tuple(
                row_projection.required_int(
                    {field_spec.name: value}, field_spec, table.name
                )
                for value in columns[field_spec.name]
            )
        target.append(
            MeasurementSparseColumnarRows(
                MappingProxyType(columns),
                fields=rows.fields,
            )
        )

    @staticmethod
    def _validate_image_channels(
        artifact_batch: RuntimeArtifactBatch,
        image_channels: Sequence[CPAImageChannelSpec],
    ) -> None:
        declared_image_names = frozenset(
            spec.name for spec in artifact_batch.specs_of_type(ImageArtifactType)
        )
        seen_aliases: set[str] = set()
        for channel in image_channels:
            if not isinstance(channel, CPAImageChannelSpec):
                raise TypeError(
                    "CellProfilerAnalystProjectionBuilder image channels must be "
                    f"CPAImageChannelSpec values, got {type(channel).__name__}."
                )
            if channel.alias not in declared_image_names:
                raise ValueError(
                    "CPA image channel references an image absent from the exact "
                    f"runtime artifact contract: {channel.alias!r}."
                )
            if channel.alias in seen_aliases:
                raise ValueError(
                    f"CPA image channel alias {channel.alias!r} is declared twice."
                )
            seen_aliases.add(channel.alias)
