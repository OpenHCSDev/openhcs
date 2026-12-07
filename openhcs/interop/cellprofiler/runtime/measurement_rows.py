"""CellProfiler measurement row projection authorities."""

from __future__ import annotations

from abc import ABC, abstractmethod
from collections.abc import Mapping
from dataclasses import dataclass, fields as dataclass_fields, is_dataclass
from enum import Enum
import json
from types import MappingProxyType
from typing import Annotated, TypeVar, get_args, get_origin, get_type_hints

import numpy as np

from openhcs.core.measurements.measurement_row_materialization import (
    ConcatenatedColumnarRows,
    MeasurementProjectedColumnarRows,
)
from openhcs.core.payload.field_spec import FieldSpec
from openhcs.core.measurements.runtime_measurements import (
    MeasurementRowAxisField,
    MeasurementRowValueField,
    ObjectCoreMeasurementFeature,
    ObjectLocationCoordinateValues,
    object_location_coordinate_arrays,
)
from openhcs.core.payload.runtime_identifier import normalize_runtime_identifier
from openhcs.core.payload.runtime_image_values import ImagePayloadMetadata
from openhcs.core.object_labels.runtime_object_label_domains import (
    ObjectLabelDomainScope,
)
from openhcs.core.payload.runtime_plane_projection import RuntimePlaneAxisValueProjection
from openhcs.core.payload.runtime_slice_alignment import RuntimeSliceAlignedValues
from openhcs.core.payload.runtime_tabular_values import (
    ColumnarRows,
)
from openhcs.core.object_labels.runtime_object_labels import (
    ObjectLabelValue,
    object_label_axis_centers,
    object_label_project_plane,
)
from openhcs.interop.cellprofiler.module_measurement_features import (
    CellProfilerMeasurementFeatureOwner,
    FormattingMeasurementFeatureTemplate,
)
from openhcs.interop.cellprofiler.database_column_dialect import (
    CellProfilerObjectCoreMeasurementFeature,
)
from openhcs.core.steps.function_runtime import RuntimeCallableArgument

NestedDeclarationT = TypeVar("NestedDeclarationT")
FieldAnnotationT = TypeVar("FieldAnnotationT")


class PlaneProjectionPresence9(ABC):
    """Presence family for plane_projection in measurement_source_image_name_for_slice."""

    @abstractmethod
    def for_plane_projection_measurement_source_image_name_for_slice(self, source_metadata: ImagePayloadMetadata, slice_index: int):
        """Apply plane_projection presence in measurement_source_image_name_for_slice."""
        ...

    @classmethod
    def from_optional(cls, value: RuntimePlaneAxisValueProjection | None) -> PlaneProjectionPresence9:
        return AbsentPlaneProjectionPresence9() if value is None else HeldPlaneProjectionPresence9(value)


@dataclass(frozen=True)
class AbsentPlaneProjectionPresence9(PlaneProjectionPresence9):
    """Absent `PlaneProjectionPresence9` carrying no value."""

    def for_plane_projection_measurement_source_image_name_for_slice(self, source_metadata: ImagePayloadMetadata, slice_index: int):
        if source_metadata.plane_axis.leads_data:
            raise ValueError(f'Measurement source metadata declares plane axis {source_metadata.plane_axis.name!r} without a runtime projection.')
        if slice_index != 0:
            raise ValueError(f'Scalar measurement source metadata cannot project nonzero slice index {slice_index}.')
        projected_metadata = source_metadata
        return projected_metadata


@dataclass(frozen=True)
class HeldPlaneProjectionPresence9(PlaneProjectionPresence9):
    """Held `PlaneProjectionPresence9` carrying its present value."""

    value: RuntimePlaneAxisValueProjection

    def for_plane_projection_measurement_source_image_name_for_slice(self, source_metadata: ImagePayloadMetadata, slice_index: int):
        if not isinstance(self.value, RuntimePlaneAxisValueProjection):
            raise TypeError(f'Measurement source projection requires RuntimePlaneAxisValueProjection or None, got {type(self.value).__name__}.')
        if self.value.selects_one_plane:
            raise ValueError('Measurement row source projection requires a preserved runtime plane axis, not a preselected plane.')
        if source_metadata.plane_axis is not self.value.axis:
            raise ValueError(f'Measurement source metadata plane axis conflicts with the runtime projection: {source_metadata.plane_axis!r} != {self.value.axis!r}.')
        source_plane_count = source_metadata.source_provenance.source_plane_count
        if source_plane_count != self.value.axis_size:
            raise ValueError(f'Measurement source metadata plane count conflicts with the runtime projection: {source_plane_count} != {self.value.axis_size}.')
        if slice_index >= self.value.axis_size:
            raise ValueError(f'Measurement source projection slice_index exceeds the runtime axis: {slice_index} >= {self.value.axis_size}.')
        projected_metadata = source_metadata.for_source_plane(slice_index)
        return projected_metadata


def measurement_source_image_name_for_slice(
    source_metadata: ImagePayloadMetadata,
    plane_projection: PlaneProjectionPresence9,
    slice_index: int,
) -> str:
    """Project one measurement row's exact source name from runtime metadata."""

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

    projected_metadata = plane_projection.for_plane_projection_measurement_source_image_name_for_slice(source_metadata, slice_index)

    source_names = projected_metadata.source_provenance.represented_source_image_names
    if len(source_names) != 1:
        raise ValueError(
            "Measurement source projection requires exactly one source image name "
            f"for slice {slice_index}, got {source_names!r}."
        )
    return source_names[0]




@dataclass(frozen=True, slots=True)
class CellProfilerResultMeasurementRows(ABC):
    """Project one schema-bearing absorbed function result into measurement rows."""

    results: ColumnarRows

    def __post_init__(self) -> None:
        if not isinstance(self.results, ColumnarRows):
            raise TypeError(
                f"{type(self).__name__} requires ColumnarRows results, got "
                f"{type(self.results).__name__}."
            )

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

    def source_rows(self) -> ColumnarRows:
        return self.results

    def source_field(self, field: Enum | str) -> FieldSpec:
        """Return one exact field declared by the producer-owned row schema."""

        field_name = str(field.value if isinstance(field, Enum) else field)
        matching = tuple(
            field_spec
            for field_spec in self.source_rows().fields
            if field_spec.name == field_name
        )
        if len(matching) != 1:
            raise ValueError(
                f"{type(self).__name__} requires exactly one source field "
                f"{field_name!r}, got {matching!r}."
            )
        return matching[0]

    def source_fields_annotated_with(
        self,
        row_type: type[object],
        annotation_type: type[FieldAnnotationT],
    ) -> tuple[tuple[FieldSpec, FieldAnnotationT], ...]:
        """Return producer fields carrying exactly one annotation of a given type."""

        annotations = self.producer_field_annotations(row_type)
        selected: list[tuple[FieldSpec, FieldAnnotationT]] = []
        for field_spec, metadata in annotations:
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

    def source_field_annotated_by(
        self,
        row_type: type[object],
        annotation: object,
    ) -> FieldSpec:
        """Return the single producer field carrying one exact nominal annotation."""

        matching = tuple(
            field_spec
            for field_spec, metadata in self.producer_field_annotations(row_type)
            if any(declared is annotation for declared in metadata)
        )
        if len(matching) != 1:
            raise TypeError(
                f"{row_type.__name__} must declare exactly one field annotated by "
                f"{annotation!r}, got {matching!r}."
            )
        return matching[0]

    def producer_field_annotations(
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


@dataclass(frozen=True, slots=True)
class ObjectLocationCenterValues:
    """Center coordinate values for one object-label domain."""

    object_ids: tuple[int, ...]
    coordinates: tuple[tuple[CellProfilerObjectCoreMeasurementFeature, np.ndarray], ...]

    def feature_values(
        self,
        object_index: int,
    ) -> tuple[tuple[CellProfilerObjectCoreMeasurementFeature, float], ...]:
        return tuple(
            (feature, float(values[object_index]))
            for feature, values in self.coordinates
        )


@dataclass(frozen=True, slots=True)
class CellProfilerObjectLocationMeasurementRows(ABC):
    """Emit declaration-owned CP locations over an exact object-label domain."""

    label_payload: ObjectLabelValue
    object_name: str
    domain_scope: type[ObjectLabelDomainScope] | None = None

    @abstractmethod
    def coordinate_is_measured(
        self, coordinate: ObjectLocationCoordinateValues
    ) -> bool:
        """Select coordinates emitted by this native measurement producer."""

    def __post_init__(self) -> None:
        if not isinstance(self.label_payload, ObjectLabelValue):
            raise TypeError(
                "ObjectLocationMeasurementRows requires an ObjectLabelValue, "
                f"got {type(self.label_payload).__name__}."
            )
        declared_scope = self.label_payload.object_label_domain().scope
        if self.domain_scope is not None and self.domain_scope is not declared_scope:
            raise ValueError(
                "ObjectLocationMeasurementRows domain_scope must match the "
                f"object-label declaration; got {self.domain_scope.name!r}, "
                f"expected {declared_scope.name!r}."
            )

    def rows(self) -> MeasurementProjectedColumnarRows:
        object_names: list[str] = []
        object_labels: list[int] = []
        slice_indices: list[int] = []
        feature_names: list[str] = []
        values: list[float] = []
        label_plane_domains = self.label_plane_domains()
        for slice_index, (label_plane, domain) in enumerate(label_plane_domains):
            centers = self.centers_for_plane(
                label_plane,
                domain=domain,
            )
            for object_index, object_label in enumerate(centers.object_ids):
                for feature, value in centers.feature_values(object_index):
                    object_names.append(self.object_name)
                    object_labels.append(object_label)
                    slice_indices.append(slice_index)
                    feature_names.append(feature.value)
                    values.append(value)
        columns = MappingProxyType(
            {
                MeasurementRowAxisField.OBJECT_NAME.value: tuple(object_names),
                MeasurementRowAxisField.OBJECT_LABEL.value: tuple(object_labels),
                MeasurementRowAxisField.SLICE_INDEX.value: tuple(slice_indices),
                MeasurementRowAxisField.FEATURE_NAME.value: tuple(feature_names),
                MeasurementRowValueField.RESULT_VALUE.value: tuple(values),
            }
        )
        return MeasurementProjectedColumnarRows(
            columns,
            fields=(
                FieldSpec(MeasurementRowAxisField.OBJECT_NAME.value, str),
                FieldSpec(MeasurementRowAxisField.OBJECT_LABEL.value, int),
                FieldSpec(MeasurementRowAxisField.SLICE_INDEX.value, int),
                FieldSpec(MeasurementRowAxisField.FEATURE_NAME.value, str),
                FieldSpec(MeasurementRowValueField.RESULT_VALUE.value, float),
            ),
        )

    def label_plane_domains(self) -> tuple[tuple[object, tuple[int, ...]], ...]:
        domain = self.label_payload.object_label_domain()
        if domain.scope.ids_span_payload:
            object_ids = domain.explicit_id_domain()
            if object_ids is None:
                raise ValueError(
                    "ObjectLocationMeasurementRows requires an explicit payload "
                    "object-ID domain."
                )
            return ((self.label_payload, object_ids),)

        object_id_domains = domain.declared_object_id_domains
        if not object_id_domains:
            raise ValueError(
                "ObjectLocationMeasurementRows requires one declared object-ID "
                "domain per label plane."
            )
        plane_count = self.label_payload.declared_plane_count()
        if plane_count != len(object_id_domains):
            raise ValueError(
                "ObjectLocationMeasurementRows label-plane cardinality must match "
                f"its declared domains; got {plane_count!r} planes and "
                f"{len(object_id_domains)} domains."
            )
        return tuple(
            (
                object_label_project_plane(
                    self.label_payload.labels,
                    plane_index,
                    plane_count=plane_count,
                ),
                object_ids,
            )
            for plane_index, object_ids in enumerate(object_id_domains)
        )

    def centers_for_plane(
        self,
        label_plane: RuntimeCallableArgument,
        *,
        domain: tuple[int, ...],
    ) -> ObjectLocationCenterValues:
        axis_centers, counts = object_label_axis_centers(
            label_plane,
            domain=domain,
        )
        return ObjectLocationCenterValues(
            object_ids=domain,
            coordinates=tuple(
                (
                    CellProfilerObjectCoreMeasurementFeature[
                        ObjectCoreMeasurementFeature(feature_name).name
                    ],
                    np.asarray(coordinate.values, dtype=np.float64)[
                        np.asarray(domain, dtype=np.int64)
                    ],
                )
                for feature_name, coordinate in object_location_coordinate_arrays(
                    axis_centers,
                    counts,
                )
                if self.coordinate_is_measured(coordinate)
            ),
        )


class ObjectLocationMeasurementRows(CellProfilerObjectLocationMeasurementRows):
    """Native ImageSegmentation coordinates, with zero Z embedding in 2D."""

    def coordinate_is_measured(
        self, coordinate: ObjectLocationCoordinateValues
    ) -> bool:
        return True


class LabelDimensionObjectLocationMeasurementRows(
    CellProfilerObjectLocationMeasurementRows
):
    """Native identify utility coordinates over actual label dimensions."""

    def coordinate_is_measured(
        self, coordinate: ObjectLocationCoordinateValues
    ) -> bool:
        return coordinate.axis_present


def measurement_table_rows(rows: RuntimeCallableArgument) -> ColumnarRows:
    match rows:
        case ColumnarRows():
            return rows
        case RuntimeSliceAlignedValues(slices=slices) if all(
            isinstance(row, ColumnarRows) for row in slices
        ):
            return ConcatenatedColumnarRows(slices)
        case _:
            raise TypeError(
                "CellProfiler measurement outputs must be schema-bearing "
                f"ColumnarRows, got {type(rows).__name__}."
            )
