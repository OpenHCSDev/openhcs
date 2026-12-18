"""CellProfiler measurement row projection authorities."""

from __future__ import annotations

from abc import ABC, abstractmethod
from collections.abc import Callable, Mapping
from dataclasses import dataclass, fields as dataclass_fields, is_dataclass
from enum import Enum
import json
from typing import Annotated, TypeVar, get_args, get_origin, get_type_hints

from arraypipe.measurements.concatenated_columnar_rows import ConcatenatedColumnarRows
from arraypipe.measurements.measurement_sparse_columnar_rows import MeasurementSparseColumnarRows
from arraypipe.measurements.runtime_measurements import (
    MeasurementRowAxisField,
)
from arraypipe.util.field_spec import FieldSpec
from arraypipe.payload.runtime_plane_projection import as_runtime_value
from arraypipe.payload.runtime_image_values import ImagePayloadMetadata
from arraypipe.payload.runtime_plane_projection import RuntimePlaneAxisValueProjection
from arraypipe.payload.runtime_tabular_values import ColumnarRows
from arraypipe.array_steps.function_runtime import RuntimeCallableArgument



from openhcs.interop.cellprofiler.module_measurement_features import (
    CellProfilerMeasurementFeatureOwner,
    FormattingMeasurementFeatureTemplate,
)

NestedDeclarationT = TypeVar("NestedDeclarationT")
FieldAnnotationT = TypeVar("FieldAnnotationT")


def _validate_measurement_slice_inputs(
    source_metadata: ImagePayloadMetadata,
    slice_index: int,
) -> None:
    if not isinstance(source_metadata, ImagePayloadMetadata):
        raise TypeError(
            "Measurement source projection requires ImagePayloadMetadata, got "
            f"{type(source_metadata).__name__}."
        )
    if isinstance(slice_index, bool) or not isinstance(slice_index, int):
        raise TypeError(
            "Measurement source projection slice_index must be int, got "
            f"{type(slice_index).__name__}."
        )
    if slice_index < 0:
        raise ValueError(
            "Measurement source projection slice_index cannot be negative."
        )


def _single_source_image_name(
    projected_metadata: ImagePayloadMetadata,
    slice_index: int,
) -> str:
    source_names = projected_metadata.source_provenance.represented_source_image_names
    if len(source_names) != 1:
        raise ValueError(
            "Measurement source projection requires exactly one source image name "
            f"for slice {slice_index}, got {source_names!r}."
        )
    return source_names[0]


def measurement_source_image_name_for_projected_slice(
    source_metadata: ImagePayloadMetadata,
    plane_projection: RuntimePlaneAxisValueProjection,
    slice_index: int,
) -> str:
    """Project one stacked measurement row's exact source name from runtime metadata."""
    _validate_measurement_slice_inputs(source_metadata, slice_index)
    plane_projection.require_complete_axis(
        message="Measurement row source projection requires a preserved runtime plane axis, not a preselected plane.",
    )
    if source_metadata.plane_axis is not plane_projection.axis:
        raise ValueError(
            f"Measurement source metadata plane axis conflicts with the runtime projection: {source_metadata.plane_axis!r} != {plane_projection.axis!r}."
        )
    source_plane_count = source_metadata.source_provenance.source_plane_count
    if source_plane_count != plane_projection.axis_size:
        raise ValueError(
            f"Measurement source metadata plane count conflicts with the runtime projection: {source_plane_count} != {plane_projection.axis_size}."
        )
    if slice_index >= plane_projection.axis_size:
        raise ValueError(
            f"Measurement source projection slice_index exceeds the runtime axis: {slice_index} >= {plane_projection.axis_size}."
        )
    return _single_source_image_name(
        source_metadata.for_source_plane(slice_index),
        slice_index,
    )


def measurement_source_image_name_for_unstacked_slice(
    source_metadata: ImagePayloadMetadata,
    slice_index: int,
) -> str:
    """Project one unstacked measurement row's exact source name from runtime metadata."""
    _validate_measurement_slice_inputs(source_metadata, slice_index)
    source_metadata.plane_axis.require_unstacked(
        f"Measurement source metadata declares plane axis {source_metadata.plane_axis.name!r} without a runtime projection."
    )
    if slice_index != 0:
        raise ValueError(
            f"Scalar measurement source metadata cannot project nonzero slice index {slice_index}."
        )
    return _single_source_image_name(source_metadata, slice_index)




@dataclass(frozen=True, slots=True)
class ModuleOwnedResultMeasurementRows(ABC):
    """Result rows whose semantic declarations live on the owning module MRO."""

    results: ColumnarRows
    module_type: type[object]

    @classmethod
    @abstractmethod
    def for_request(
        cls,
        module_type: type[object],
        request: object,
    ) -> ModuleOwnedResultMeasurementRows:
        """Bind one module-owned projector to its exact runtime request."""

    @abstractmethod
    def rows(self) -> ColumnarRows:
        """Return the exact projected measurement table."""

    def source_feature_fields(
        self,
    ) -> tuple[dict[str, FieldSpec], tuple[FieldSpec, ...]]:
        """Return all source fields keyed by name plus non-axis feature fields."""
        axis_names = MeasurementRowAxisField.field_names()
        source_fields = {
            field_spec.name: field_spec for field_spec in self.results.fields
        }
        feature_fields = tuple(
            field_spec
            for field_spec in self.results.fields
            if field_spec.name not in axis_names
        )
        return source_fields, feature_fields

    def project_static_feature_rows(
        self,
        *,
        axis_fields: tuple[MeasurementRowAxisField, ...],
        feature_name_for: Callable[[FieldSpec], str],
        required: bool = True,
        validate_row: Callable[[Mapping[str, object]], None] | None = None,
        empty_if_no_fields: bool = False,
        **from_rows_kwargs: object,
    ) -> MeasurementSparseColumnarRows:
        """Project source feature fields into sparse rows with fixed feature names."""
        if empty_if_no_fields and not self.results.fields:
            return MeasurementSparseColumnarRows.from_rows((), fields=())
        source_fields, feature_fields = self.source_feature_fields()
        axis_names = tuple(axis.value for axis in axis_fields)
        feature_names = {
            field_spec.name: feature_name_for(field_spec)
            for field_spec in feature_fields
        }
        projected_fields = (
            *(source_fields[name] for name in axis_names),
            *(
                FieldSpec(
                    feature_names[field_spec.name],
                    field_spec.dtype,
                    required=required,
                )
                for field_spec in feature_fields
            ),
        )
        projected_rows: list[dict[str, object]] = []
        for source_row in self.results.iter_row_mappings():
            if validate_row is not None:
                validate_row(source_row)
            projected_row = {name: source_row[name] for name in axis_names}
            for field_spec in feature_fields:
                projected_row[feature_names[field_spec.name]] = source_row[
                    field_spec.name
                ]
            projected_rows.append(projected_row)
        return MeasurementSparseColumnarRows.from_rows(
            projected_rows,
            fields=projected_fields,
            **from_rows_kwargs,
        )

    def source_field(self, field: Enum | str) -> FieldSpec:
        """Return one exact field declared by the producer-owned row schema."""

        field_name = str(field.value if isinstance(field, Enum) else field)
        matching = tuple(
            field_spec
            for field_spec in self.results.fields
            if field_spec.name == field_name
        )
        if len(matching) != 1:
            raise ValueError(
                f"{type(self).__name__} requires exactly one source field "
                f"{field_name!r}, got {matching!r}."
            )
        return matching[0]

    def _producer_row_annotations(
        self,
        row_type: type[object],
    ) -> tuple[tuple[FieldSpec, tuple[object, ...]], ...]:
        """Resolve producer dataclass fields and their nominal annotation metadata."""
        if not isinstance(row_type, type) or not is_dataclass(row_type):
            raise TypeError(
                "Producer measurement row schema must be a dataclass type, got "
                f"{row_type!r}."
            )
        annotations = get_type_hints(row_type, include_extras=True)
        return tuple(
            (
                self.source_field(row_field.name),
                (
                    tuple(get_args(field_annotation)[1:])
                    if get_origin(field_annotation) is Annotated
                    else ()
                ),
            )
            for row_field in dataclass_fields(row_type)
            for field_annotation in (annotations[row_field.name],)
        )

    def producer_fields_annotated_with(
        self,
        row_type: type[object],
        annotation_type: type[FieldAnnotationT],
    ) -> tuple[tuple[FieldSpec, FieldAnnotationT], ...]:
        """Return producer fields carrying exactly one annotation of a given type."""
        selected: list[tuple[FieldSpec, FieldAnnotationT]] = []
        for field_spec, metadata in self._producer_row_annotations(row_type):
            matching = tuple(
                annotation
                for annotation in metadata
                if isinstance(annotation, annotation_type)
            )
            if len(matching) > 1:
                raise TypeError(
                    f"{row_type.__name__}.{field_spec.name} declares multiple "
                    f"{annotation_type.__name__} annotations: {matching!r}."
                )
            if matching:
                selected.append((field_spec, matching[0]))
        return tuple(selected)

    def producer_field_annotated_by(
        self,
        row_type: type[object],
        annotation: object,
    ) -> FieldSpec:
        """Return the single producer field carrying one exact nominal annotation."""
        matching = tuple(
            field_spec
            for field_spec, metadata in self._producer_row_annotations(row_type)
            if any(declared is annotation for declared in metadata)
        )
        if len(matching) != 1:
            raise TypeError(
                f"{row_type.__name__} must declare exactly one field annotated by "
                f"{annotation!r}, got {matching!r}."
            )
        return matching[0]

    @staticmethod
    def json_object_mapping(
        value: RuntimeCallableArgument,
    ) -> Mapping[str, RuntimeCallableArgument]:
        if isinstance(value, Mapping):
            return value
        if value in (None, ""):
            return {}
        parsed = json.loads(str(value))
        if not isinstance(parsed, Mapping):
            raise TypeError(
                f"Expected JSON object mapping, got {type(parsed).__name__}."
            )
        return parsed

    def nested_declarations(
        self,
        base_type: type[NestedDeclarationT],
    ) -> tuple[type[NestedDeclarationT], ...]:
        if not issubclass(self.module_type, CellProfilerMeasurementFeatureOwner):
            raise TypeError(
                f"{type(self).__name__} requires a CellProfilerMeasurementFeatureOwner, "
                f"got {self.module_type.__name__}."
            )
        return self.module_type.declared_authority_types(base_type)

    def single_nested_declaration(
        self,
        base_type: type[NestedDeclarationT],
    ) -> type[NestedDeclarationT]:
        declarations = self.nested_declarations(base_type)
        if len(declarations) != 1:
            raise ValueError(
                f"{self.module_type.__name__} must declare exactly one "
                f"{base_type.__name__} nested type for {type(self).__name__}, "
                f"got {[declaration.__name__ for declaration in declarations]!r}."
            )
        return declarations[0]

    @property
    def feature_template_type(self) -> type[FormattingMeasurementFeatureTemplate]:
        return self.single_nested_declaration(
            FormattingMeasurementFeatureTemplate,
        )


def measurement_table_rows(rows: RuntimeCallableArgument) -> ColumnarRows:
    return as_runtime_value(rows).as_measurement_table_rows(ConcatenatedColumnarRows)
