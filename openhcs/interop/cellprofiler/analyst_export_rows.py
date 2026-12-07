from __future__ import annotations

from abc import ABC
from base64 import b64encode
from collections.abc import Callable, Iterator, Mapping, Sequence
from dataclasses import dataclass
from io import BytesIO
from itertools import chain
from pathlib import Path
from types import MappingProxyType
from typing import Any

import numpy as np
from PIL import Image

from openhcs.core.artifact_store.runtime_stores import StoredRuntimeValue
from openhcs.core.artifacts.kinds import ImageArtifactType
from openhcs.core.artifacts.specs import ArtifactSpecCollection
from openhcs.core.axes.component_group_scope import RuntimeExecutionAxisScope
from openhcs.core.context.processing_context import ExecutingContext
from openhcs.core.measurements.measurement_row_materialization import (
    MeasurementSparseColumnarRows,
    MeasurementTableRowLayout,
    WideMeasurementRowAccumulator,
    is_structural_missing_measurement_cell,
    measurement_table_row_layout_from_fields,
)
from openhcs.core.measurements.runtime_measurements import (
    MeasurementRowAxisField,
    MeasurementRowValueField,
    MeasurementScope,
    MeasurementSubject,
    MeasurementTable,
    RuntimeScopedMeasurementTable,
)
from openhcs.core.object_labels.runtime_relationships import ObjectRelationship
from openhcs.core.payload.field_spec import FieldSpec
from openhcs.core.payload.image_file_serialization import (
    ImageFileFormat,
    ImageFileRevision,
)
from openhcs.core.payload.runtime_identifier import normalize_runtime_identifier
from openhcs.core.payload.runtime_tabular_values import ColumnarRows
from openhcs.core.source.source_bindings import CompiledSourceBindingPlan
from openhcs.core.source.source_image_provenance import SourceImageProvenance
from openhcs.core.source.source_metadata import SourceMetadataScalar
from openhcs.core.source.workspace_path_lookup import VirtualWorkspacePathLookup
from openhcs.interop.cellprofiler.analyst_export_settings import (
    CellProfilerDatabaseExportSettings,
    CPAImageChannelSpec,
)
from openhcs.interop.cellprofiler.database_column_dialect import (
    CellProfilerDatabaseColumnDialect,
    CellProfilerSourceImageProjectionField,
)
from openhcs.interop.cellprofiler.image_set_numbering import CellProfilerImageSetNumbering
from openhcs.interop.cellprofiler.measurement_dialect import CELLPROFILER_MEASUREMENT_DIALECT


def _source_image_projection_values(
    source_path: Path,
    source_image_name: str,
    dialect: CellProfilerDatabaseColumnDialect,
    *,
    source_axis_indices: tuple[int, ...] = (),
) -> Mapping[str, Any]:
    header = ImageFileFormat.require_path(source_path).require_source_metadata(
        source_path
    )
    source_dtype, height, width = header.require_image_geometry()
    if np.issubdtype(source_dtype, np.integer):
        scaling = float(np.iinfo(source_dtype).max)
    else:
        scaling = 1.0
    values_by_field = {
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
    return {
        dialect.source_image_feature_field(
            source_image_name,
            field.field_spec,
        ).name: value
        for field, value in values_by_field.items()
    }


def _merge_projected_row_values(
    target: dict[str, Any],
    additions: Mapping[str, Any],
    *,
    owner: str,
) -> None:
    for field_name, value in additions.items():
        if field_name in target and target[field_name] != value:
            raise ValueError(
                f"{owner} has conflicting values for field {field_name!r}: "
                f"{target[field_name]!r} != {value!r}."
            )
        target[field_name] = value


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


class SourcePathPresence2(ABC):
    """Presence family for source_path in CPATableRowProjection._resolved_source_path."""

    def for_source_path_resolved_source_path(self, owner: CPATableRowProjection) -> Path | None:
        """Apply source_path presence in CPATableRowProjection._resolved_source_path."""
        pass

    @classmethod
    def from_optional(cls, value: str | None) -> SourcePathPresence2:
        return AbsentSourcePathPresence2() if value is None else HeldSourcePathPresence2(value)


@dataclass(frozen=True)
class AbsentSourcePathPresence2(SourcePathPresence2):
    """Absent `SourcePathPresence2` carrying no value."""


@dataclass(frozen=True)
class HeldSourcePathPresence2(SourcePathPresence2):
    """Held `SourcePathPresence2` carrying its present value."""

    value: str

    def for_source_path_resolved_source_path(self, owner: CPATableRowProjection) -> Path | None:
        if owner.context is None:
            return Path(self.value).resolve(strict=False)
        if owner.context.filemanager is None:
            raise RuntimeError('Virtual workspace source resolution requires a runtime FileManager.')
        projection = owner.context.runtime_source_workspace_projections.projection_if_available()
        if projection is None:
            return Path(self.value).resolve(strict=False)
        return Path(projection.resolved_source_path_for(VirtualWorkspacePathLookup.from_paths(self.value, self.value), owner.context.filemanager)).resolve(strict=False)


@dataclass(slots=True)
class CPATableRowProjection:
    """Authoritative row projection for CPA-compatible table records."""

    dialect: CellProfilerDatabaseColumnDialect
    image_set_numbering: CellProfilerImageSetNumbering
    context: ExecutingContext | None = None

    def measurement_projections(
        self,
        table: MeasurementTable,
        *,
        scope: RuntimeExecutionAxisScope | None,
        projected_rows: ColumnarRows | None = None,
    ) -> Iterator[tuple[MeasurementSubject, ColumnarRows, tuple[FieldSpec, ...]]]:
        """Admit correlated rows and field declarations in one table epoch."""
        admitted_fields: dict[tuple[MeasurementSubject, str], FieldSpec | None] = {}
        subject_rows = self._measurement_subject_rows(
            table, scope=scope, projected_rows=projected_rows
        )
        first_subject_rows = next(subject_rows, None)
        if first_subject_rows is None:
            first_subject_rows = (
                table.subject,
                MeasurementSparseColumnarRows(MappingProxyType({}), fields=()),
            )
        owner = table.measurement_feature_owner
        project_database_field = (
            owner.handle_measurement_projections() if owner is not None else None
        )
        for subject, source_rows in chain((first_subject_rows,), subject_rows):
            rows = self._project_runtime_rows(
                table,
                source_rows,
                subject=subject,
                field_projection_cache=admitted_fields,
                project_database_field=project_database_field,
            )
            yield subject, rows, self._measurement_columns(
                table,
                rows,
                subject=subject,
                field_projection_cache=admitted_fields,
                project_database_field=project_database_field,
            )

    def _measurement_subject_rows(
        self,
        table: MeasurementTable,
        *,
        scope: RuntimeExecutionAxisScope | None,
        projected_rows: ColumnarRows | None = None,
    ) -> Iterator[tuple[MeasurementSubject, ColumnarRows]]:
        if projected_rows is None:
            projected_rows = table.rows
            if table.subject.scope is not MeasurementScope.RUN:
                if scope is None:
                    raise ValueError(
                        f"Measurement table {table.name!r} requires an execution scope."
                    )
                projected_rows = self.image_set_numbering.project_measurement_rows(
                    scope=scope,
                    table=table,
                )
        default_subject = table.subject.name or CELLPROFILER_MEASUREMENT_DIALECT.scope_name(table.subject.scope)
        if (
            table.subject.scope is MeasurementScope.RUN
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

    def _measurement_columns(
        self,
        table: MeasurementTable,
        rows: ColumnarRows,
        *,
        subject: MeasurementSubject,
        field_projection_cache: dict[tuple[MeasurementSubject, str], FieldSpec | None],
        project_database_field: Callable[[FieldSpec], FieldSpec] | None,
    ) -> tuple[FieldSpec, ...]:
        """Project declared table fields while retaining row-owned feature names."""

        layout = measurement_table_row_layout_from_fields(table.rows.fields)
        structural_fields = (
            (self.dialect.image_id_field(), self.object_id_field(subject))
            if subject.scope is MeasurementScope.OBJECT
            else (
                (self.dialect.image_id_field(),)
                if subject.scope is MeasurementScope.SAMPLE
                else ()
            )
        )
        projected_table_fields = tuple(
            projected
            for field in table.rows.fields
            for projected in (
                self._admitted_measurement_field(
                    table,
                    field.name,
                    subject=subject,
                    field_projection_cache=field_projection_cache,
                    project_database_field=project_database_field,
                ),
            )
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
            context=f"CPA table {table.name!r} declared fields",
        )
        declared_by_name = {
            field_spec.name: field_spec
            for field_spec in (*structural_fields, *projected_table_fields)
        }
        value_fields = tuple(
            field_spec
            for field_spec in table.rows.fields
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
            context=f"CPA table {table.name!r} fields",
        )

    def _admitted_measurement_field(
        self,
        table: MeasurementTable,
        field_name: str,
        *,
        subject: MeasurementSubject,
        field_projection_cache: dict[tuple[MeasurementSubject, str], FieldSpec | None],
        project_database_field: Callable[[FieldSpec], FieldSpec] | None,
    ) -> FieldSpec | None:
        key = (subject, field_name)
        if key not in field_projection_cache:
            field_projection_cache[key] = self._project_measurement_field(
                table,
                field_name,
                subject=subject,
                project_database_field=project_database_field,
            )
        return field_projection_cache[key]

    def _project_measurement_field(
        self,
        table: MeasurementTable,
        field_name: str,
        *,
        subject: MeasurementSubject,
        project_database_field: Callable[[FieldSpec], FieldSpec] | None,
    ) -> FieldSpec | None:
        normalized_field_name = normalize_runtime_identifier(field_name)
        row_identity = CELLPROFILER_MEASUREMENT_DIALECT.row_identity_contract
        if row_identity.selected_sample_identity_fields(
            frozenset((normalized_field_name,))
        ):
            return self.dialect.image_id_field()
        if subject.scope is MeasurementScope.OBJECT and (
            field_name == table.subject.object_id_field
            or row_identity.selected_object_identity_field(
                frozenset((normalized_field_name,))
            )
            is not None
        ):
            return self.object_id_field(subject)
        if field_name in MeasurementRowAxisField.field_names():
            return None
        fields_by_name = {field.name: field for field in table.rows.fields}
        source_field = fields_by_name.get(field_name)
        if source_field is None:
            value_fields = tuple(
                field
                for field in table.rows.fields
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
        if project_database_field is not None:
            projected_field = project_database_field(projected_field)
        return self.dialect.measurement_field(
            subject,
            projected_field,
        )

    def _project_runtime_rows(
        self,
        table: MeasurementTable,
        rows: ColumnarRows,
        *,
        subject: MeasurementSubject,
        field_projection_cache: dict[tuple[MeasurementSubject, str], FieldSpec | None],
        project_database_field: Callable[[FieldSpec], FieldSpec] | None,
    ) -> ColumnarRows:
        columns: dict[str, Sequence[object]] = {}
        fields: list[FieldSpec] = []
        for name in rows.columns:
            field = self._admitted_measurement_field(
                table,
                name,
                subject=subject,
                field_projection_cache=field_projection_cache,
                project_database_field=project_database_field,
            )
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
                        f"CPA row projection for table '{table.name}' would overwrite field {field.name!r}."
                    )
                merged = previous.astype(object, copy=True)
                merged[incoming_present] = incoming[incoming_present]
                columns[field.name] = merged
            else:
                columns[field.name] = values
            fields.append(field)
        declared = FieldSpec.merge_exact(
            (tuple(fields),), context=f"CPA table {table.name!r} projected fields"
        )
        return MeasurementSparseColumnarRows(MappingProxyType(columns), fields=declared)

    def object_id_field(self, subject: MeasurementSubject) -> FieldSpec:
        return self.dialect.object_id_field(subject)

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
    ) -> tuple[Mapping[str, Any], ...]:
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
        image_rows_by_number: dict[int, dict[str, Any]],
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
            values: dict[str, Any] = {}
            source_path = self._resolved_source_path(SourcePathPresence2.from_optional(plane_provenance.source_path))
            if source_path is not None:
                values.update(
                    self.dialect.source_image_file_values(
                        source_path, source_image_name
                    )
                )
                # Every contributor must agree on the physical source. The held
                # image row already owns the derived file fields for that source.
                _merge_projected_row_values(
                    target,
                    values,
                    owner=f"CPA image {image_number}",
                )
                if source_path.is_file():
                    values[
                        self.dialect.source_image_feature_field(
                            source_image_name,
                            CellProfilerSourceImageProjectionField.URL.field_spec,
                        ).name
                    ] = source_path.resolve().as_uri()
                    source_fields = tuple(
                        self.dialect.source_image_feature_field(
                            source_image_name,
                            field.field_spec,
                        ).name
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
                            self.dialect.source_image_feature_field(
                                source_image_name,
                                CellProfilerSourceImageProjectionField.FRAME.field_spec,
                            ).name
                        ] = frame
            component_metadata = plane_provenance.source_component_metadata
            metadata_items = {
                field_name: value
                for field_name, value in self.dialect.source_metadata_defaults().items()
            }
            metadata_items.update(
                self.dialect.source_metadata_values(component_metadata, source_path)
            )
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
        image_rows_by_number: dict[int, dict[str, Any]],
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
        payload: Any,
        *,
        scope: RuntimeExecutionAxisScope,
        image_name: str,
        settings: CellProfilerDatabaseExportSettings,
        image_rows_by_number: dict[int, dict[str, Any]],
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
        thumbnail_field = self.dialect.thumbnail_field(image_name)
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

    def _resolved_source_path(self, source_path: SourcePathPresence2) -> Path | None:
        return source_path.for_source_path_resolved_source_path(self)

    def required_int(
        self,
        row: Mapping[str, Any],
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
            return int(value)
        except (TypeError, ValueError) as exc:
            raise ValueError(
                f"CPA export requires integer field {field_spec.name!r} in "
                f"table '{table_name}', got {value!r}."
            ) from exc
