"""CellProfiler measurement row projection authorities."""

from __future__ import annotations

from abc import ABC, abstractmethod
from collections.abc import Mapping
from dataclasses import dataclass, fields as dataclass_fields, is_dataclass
from enum import Enum
import json
from typing import Annotated, TypeVar, get_args, get_origin, get_type_hints

from arraypipe.measurements.concatenated_columnar_rows import ConcatenatedColumnarRows
from arraypipe.payload.field_spec import FieldSpec
from arraypipe.payload.runtime_plane_projection import as_runtime_value
from arraypipe.payload.runtime_image_values import ImagePayloadMetadata
from arraypipe.payload.runtime_plane_projection import RuntimePlaneAxisValueProjection
from arraypipe.payload.runtime_tabular_values import ColumnarRows
from arraypipe.steps.function_runtime import RuntimeCallableArgument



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
class ProducerRowFieldSchema:
    """Resolved dataclass field annotations for one producer measurement row type."""

    row_type: type[object]
    annotations: tuple[tuple[FieldSpec, tuple[object, ...]], ...]

    def fields_annotated_with(
        self,
        annotation_type: type[FieldAnnotationT],
    ) -> tuple[tuple[FieldSpec, FieldAnnotationT], ...]:
        """Return producer fields carrying exactly one annotation of a given type."""
        selected: list[tuple[FieldSpec, FieldAnnotationT]] = []
        for field_spec, metadata in self.annotations:
            matching = tuple(
                annotation
                for annotation in metadata
                if isinstance(annotation, annotation_type)
            )
            if len(matching) > 1:
                raise TypeError(
                    f"{self.row_type.__name__}.{field_spec.name} declares multiple "
                    f"{annotation_type.__name__} annotations: {matching!r}."
                )
            if matching:
                selected.append((field_spec, matching[0]))
        return tuple(selected)

    def field_annotated_by(
        self,
        annotation: object,
    ) -> FieldSpec:
        """Return the single producer field carrying one exact nominal annotation."""
        matching = tuple(
            field_spec
            for field_spec, metadata in self.annotations
            if any(declared is annotation for declared in metadata)
        )
        if len(matching) != 1:
            raise TypeError(
                f"{self.row_type.__name__} must declare exactly one field annotated by "
                f"{annotation!r}, got {matching!r}."
            )
        return matching[0]


@dataclass(frozen=True, slots=True)
class CellProfilerResultMeasurementRows(ABC):
    """Project one schema-bearing absorbed function result into measurement rows."""

    results: ColumnarRows

    @classmethod
    @abstractmethod
    def for_request(
        cls,
        module_type: type[object],
        request: object,
    ) -> CellProfilerResultMeasurementRows:
        """Bind one module-owned projector to its exact runtime request."""

    @abstractmethod
    def rows(self) -> ColumnarRows:
        """Return the exact projected measurement table."""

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

    def producer_row_schema(
        self,
        row_type: type[object],
    ) -> ProducerRowFieldSchema:
        """Resolve producer dataclass fields and their nominal annotation metadata once."""
        if not isinstance(row_type, type) or not is_dataclass(row_type):
            raise TypeError(
                "Producer measurement row schema must be a dataclass type, got "
                f"{row_type!r}."
            )
        annotations = get_type_hints(row_type, include_extras=True)
        return ProducerRowFieldSchema(
            row_type=row_type,
            annotations=tuple(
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
            ),
        )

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


@dataclass(frozen=True, slots=True)
class ModuleOwnedResultMeasurementRows(CellProfilerResultMeasurementRows):
    """Result rows whose semantic declarations live on the owning module MRO."""

    module_type: type[object]

    @classmethod
    def nested_declarations(
        cls,
        module_type: type[object],
        base_type: type[NestedDeclarationT],
    ) -> tuple[type[NestedDeclarationT], ...]:
        if not issubclass(module_type, CellProfilerMeasurementFeatureOwner):
            raise TypeError(
                f"{cls.__name__} requires a CellProfilerMeasurementFeatureOwner, "
                f"got {module_type.__name__}."
            )
        return module_type.declared_authority_types(base_type)

    @classmethod
    def single_nested_declaration(
        cls,
        module_type: type[object],
        base_type: type[NestedDeclarationT],
    ) -> type[NestedDeclarationT]:
        declarations = cls.nested_declarations(module_type, base_type)
        if len(declarations) != 1:
            raise ValueError(
                f"{module_type.__name__} must declare exactly one "
                f"{base_type.__name__} nested type for {cls.__name__}, "
                f"got {[declaration.__name__ for declaration in declarations]!r}."
            )
        return declarations[0]

    @property
    def feature_template_type(self) -> type[FormattingMeasurementFeatureTemplate]:
        return self.single_nested_declaration(
            self.module_type,
            FormattingMeasurementFeatureTemplate,
        )


def measurement_table_rows(rows: RuntimeCallableArgument) -> ColumnarRows:
    return as_runtime_value(rows).as_measurement_table_rows(ConcatenatedColumnarRows)
