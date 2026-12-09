"""Nominal runtime measurement table values."""

from __future__ import annotations

from collections.abc import Callable, Iterable
from dataclasses import dataclass, field

from arraypipe.artifacts.payloads import NamedArtifactPayload
from arraypipe.axes.alias_property import AliasProperty
from arraypipe.axes.axis_declarations import AxisFamily
from arraypipe.axes.component_group_scope import RuntimeExecutionAxisScope
from arraypipe.measurements.measurement_declarations import (
    MeasurementFeatureOwner,
    MeasurementScope,
    RuntimeMeasurementFeatureSemanticMarker,
)
from arraypipe.measurements.measurement_dialect import MeasurementDialect
from arraypipe.measurements.measurement_feature_relations import (
    RuntimeMeasurementFeatureRelation,
    RuntimeMeasurementFeatureRelationDeclaration,
)
from arraypipe.payload.runtime_identifier import normalize_runtime_identifier
from arraypipe.payload.runtime_plane_projection import RuntimeSliceProjectionDeclarationError
from arraypipe.payload.runtime_tabular_values import (
    ColumnarRows,
    FilteredColumnarRows,
)
from arraypipe.source.source_image_provenance import (
    SourceImageProvenance,
    SourceImageProvenanceFields,
)
from arraypipe.source.source_spatial_domain import (
    SourceSpatialDomain,
    VolumeSourceSpatialDomain,
)


from abc import ABC
from abc import abstractmethod
from collections.abc import Mapping
from collections.abc import Sequence
from enum import Enum
from metaclass_registry import AutoRegisterMeta
from metaclass_registry.strategies import str_enum_member_with_payload
from typing import Any
from typing import ClassVar
import math
import numpy as np
import re


class DelegatedObjectMeasurementDomainMixin:
    """Columnar measurement views that delegate object-domain coverage to wrapped rows."""

    __slots__ = ()

    @property
    def covers_declared_object_measurement_domain(self) -> bool:
        return self.rows.covers_declared_object_measurement_domain


@dataclass(kw_only=True)
class MeasurementTable(
    SourceImageProvenanceFields,
    NamedArtifactPayload,
    DelegatedObjectMeasurementDomainMixin,
    ColumnarRows,
):
    """Native OpenHCS measurement table value."""

    name: str
    rows: ColumnarRows
    source_image_name: str | None = None
    subject: MeasurementSubject
    measurement_feature_owner: type[RuntimeMeasurementFeatureOwner] | None = None

    @property
    def columns(self) -> Any:
        return self.rows.columns

    @property
    def fields(self) -> tuple[FieldSpec, ...]:
        return self.rows.fields

    @property
    def object_row_identity(self) -> MeasurementObjectRowIdentity | None:
        return self.rows.object_row_identity

    def iter_row_mappings(self) -> Iterable[Mapping[str, object]]:
        return self.rows.iter_row_mappings()

    def __post_init__(self, *source_provenance_values: object) -> None:
        self.absorb_explicit_source_provenance(source_provenance_values)
        self.normalize_source_provenance_fields()
        self.require_name()
        if self.source_image_name == "":
            raise ValueError("MeasurementTable.source_image_name cannot be empty.")
        if self.measurement_feature_owner is not None and (
            not isinstance(self.measurement_feature_owner, type)
            or not issubclass(
                self.measurement_feature_owner,
                RuntimeMeasurementFeatureOwner,
            )
        ):
            raise TypeError(
                "MeasurementTable.measurement_feature_owner requires a "
                "RuntimeMeasurementFeatureOwner type."
            )
        self.rows.validate_fields()
        self.validate_runtime_slice_axis()

    def unowned_feature_names(self, names: Iterable[str]) -> list[str]:
        """Return the names this table's feature owner does not own; none without an owner."""
        if self.measurement_feature_owner is None:
            return []
        return [
            name
            for name in names
            if not self.measurement_feature_owner.owns_measurement_feature_name(name)
        ]

    def runtime_slice_row_domain(self) -> tuple[int, ...] | None:
        """Return the runtime-slice indices these rows carry, if they carry the axis."""
        slice_axis = MeasurementRowAxisField.SLICE_INDEX
        slice_field = slice_axis.value
        if slice_field not in {field.name for field in self.rows.fields}:
            return None
        values = self.rows.column_values(slice_field)
        column = np.asarray(values)
        if column.ndim == 1 and column.dtype.kind in "biu":
            domain = tuple(sorted(int(value) for value in np.unique(column)))
        else:
            domain = tuple(sorted(measurement_axis_integer_domain(values, slice_axis)))
        return domain or None

    def runtime_slice_count(self) -> int | None:
        if self.runtime_slice_row_domain() is None:
            return None
        if self.source_provenance.source_plane_count > 0:
            return self.source_provenance.source_plane_count
        if self.source_provenance.source_identity.addressable:
            return None

        raise RuntimeSliceProjectionDeclarationError(
            "Runtime-slice measurement table requires declared source-plane "
            "provenance; row fields and row ordering cannot declare its axis."
        )

    def project_axis_value(
        self,
        axis: MeasurementRowAxisField,
        value: int,
    ) -> MeasurementTable:
        """Return this table narrowed to rows matching one declared row-axis value."""
        rows = self.rows
        field_name = axis.value
        if field_name not in {field.name for field in rows.fields}:
            return self
        axis_values = rows.column_values(field_name)
        target_value = int(value)
        axis_mask = np.asarray(
            [
                (resolved := measurement_axis_integer_value(cell, axis)) is None
                or resolved == target_value
                for cell in axis_values
            ],
            dtype=bool,
        )
        if bool(np.all(axis_mask)):
            return self
        filtered_columns = {
            str(column): np.asarray(rows.column_values(str(column)))[axis_mask]
            for column in rows.columns
        }
        return self.replace_fields(
            rows=FilteredColumnarRows(
                _fields=rows.fields,
                _columns=filtered_columns,
                object_row_identity=rows.object_row_identity,
            ),
            source_provenance=axis.project_source_provenance(
                self.source_provenance,
                value,
            ),
        )

    def value_for_slice(self, context: Any) -> MeasurementTable:
        """Select the rows of one runtime slice."""

        selects_slice_rows = (
            context.axis.one_plane_per_runtime_slice
            and self.runtime_slice_row_domain() is not None
        )
        if not selects_slice_rows:
            return self
        return self.project_axis_value(
            MeasurementRowAxisField.SLICE_INDEX,
            context.require_plane_index(),
        )

    def validate_runtime_slice_axis(self) -> None:
        """Require non-negative values on the canonical runtime slice axis."""
        axis = MeasurementRowAxisField.SLICE_INDEX
        slice_field = axis.value
        if slice_field not in {field.name for field in self.rows.fields}:
            return
        for slice_index in measurement_axis_integer_domain(
            self.rows.column_values(slice_field),
            axis,
        ):
            if slice_index < 0:
                raise ValueError(
                    f"MeasurementTable {self.name!r} has negative slice_index "
                    f"{slice_index}."
                )

    @property
    def runtime_semantic_id(self) -> str:
        """Return the exact semantic partition represented by this table."""

        feature_owner = self.measurement_feature_owner
        feature_owner_name = (
            None
            if feature_owner is None
            else f"{feature_owner.__module__}.{feature_owner.__qualname__}"
        )
        return repr(
            (
                self.subject.identity_token,
                feature_owner_name,
                self.source_image_name,
            )
        )


@dataclass(frozen=True)
class MeasurementScopeSelection:
    """A closed set of measurement scopes selected for one runtime operation."""

    scopes: frozenset[MeasurementScope]

    def __post_init__(self) -> None:
        scopes = frozenset(
            (
                MeasurementScope(
                    scope,
                )
                for scope in self.scopes
            )
        )
        if not scopes:
            raise ValueError("MeasurementScopeSelection.scopes cannot be empty.")
        object.__setattr__(self, "scopes", scopes)

    @classmethod
    def of(cls, *scopes: MeasurementScope | str) -> MeasurementScopeSelection:
        """Return a selection for one or more measurement scopes."""
        return cls(
            frozenset(
                (
                    MeasurementScope(
                        scope,
                    )
                    for scope in scopes
                )
            )
        )

    def includes(self, scope: MeasurementScope | str) -> bool:
        """Return whether this selection includes one semantic scope."""
        return (
            MeasurementScope(
                scope,
            )
            in self.scopes
        )

    def includes_all(self, *scopes: MeasurementScope | str) -> bool:
        """Return whether this selection includes every supplied semantic scope."""
        return all((self.includes(scope) for scope in scopes))


class RuntimeMeasurementFeatureOwner(MeasurementFeatureOwner):
    """Nominal owner of one runtime measurement feature vocabulary."""

    module_name: ClassVar[str | None] = None

    @classmethod
    @abstractmethod
    def owns_measurement_feature_name(cls, feature_name: str) -> bool:
        """Return whether this owner emits the canonical or accepted feature name."""

    @classmethod
    @abstractmethod
    def owns_primary_measurement_feature_name(cls, feature_name: str) -> bool:
        """Return whether this owner canonically emits the raw feature name."""

    @classmethod
    def handle_feature_has_location_semantics(cls, feature_name: str) -> bool:
        """Dispatch behavior for _feature_has_location_semantics."""
        return False

    @classmethod
    def handle_measurement_projections(cls):
        """Dispatch behavior for measurement_projections."""
        return None


class ObjectShapeDescriptorFeatureMarker(RuntimeMeasurementFeatureSemanticMarker):
    """Generic marker for object shape-descriptor measurement features."""

    family_qualifier = "shape"


class RuntimeMeasurementFeatureDeclaration(ABC, metaclass=AutoRegisterMeta):
    """Registered parser, renderer, and semantic owner for dynamic feature names."""

    __registry_key__ = "declaration_key"
    __skip_if_no_key__ = True
    declaration_key: ClassVar[str | None] = None
    semantic_marker_types: ClassVar[
        tuple[type[RuntimeMeasurementFeatureSemanticMarker], ...]
    ] = ()

    @classmethod
    def require_registered(
        cls,
        declaration_type: type[RuntimeMeasurementFeatureDeclaration],
    ) -> type[RuntimeMeasurementFeatureDeclaration]:
        """Return a declaration registered with the dynamic-feature authority."""
        if not isinstance(declaration_type, type) or not issubclass(
            declaration_type,
            RuntimeMeasurementFeatureDeclaration,
        ):
            raise TypeError(
                "Measurement feature declaration must inherit "
                "RuntimeMeasurementFeatureDeclaration."
            )
        if declaration_type not in cls.__registry__.values():
            raise TypeError(
                f"{declaration_type.__name__} is not registered in {cls.__name__}."
            )
        return declaration_type

    @classmethod
    def matching_declarations(
        cls,
        feature_name: str,
    ) -> tuple[tuple[type[RuntimeMeasurementFeatureDeclaration], object], ...]:
        """Return registered declarations that parse ``feature_name`` exactly."""
        return tuple(
            (declaration_type, identity)
            for declaration_type in cls.__registry__.values()
            for identity in (declaration_type.from_feature_name(feature_name),)
            if identity is not None
        )

    @classmethod
    def semantic_marker_types_for(
        cls,
        feature_name: str,
    ) -> tuple[type[RuntimeMeasurementFeatureSemanticMarker], ...]:
        """Return semantic markers declared by exact dynamic-name owners."""
        return tuple(
            dict.fromkeys(
                marker_type
                for declaration_type, _identity in cls.matching_declarations(
                    feature_name
                )
                for marker_type in declaration_type.semantic_marker_types
            )
        )

    @classmethod
    def feature_has_semantic_marker(
        cls,
        feature_name: str,
        marker_type: type[RuntimeMeasurementFeatureSemanticMarker],
    ) -> bool:
        """Return whether an exact dynamic-name declaration carries ``marker_type``."""
        if not isinstance(marker_type, type) or not issubclass(
            marker_type,
            RuntimeMeasurementFeatureSemanticMarker,
        ):
            raise TypeError(
                "marker_type must inherit RuntimeMeasurementFeatureSemanticMarker."
            )
        return any(
            issubclass(declared_marker_type, marker_type)
            for declared_marker_type in cls.semantic_marker_types_for(feature_name)
        )

    @classmethod
    def indexed_suffix_token_width_for(
        cls,
        feature_tokens: tuple[str, ...],
    ) -> int | None:
        """Return the unique declared trailing descriptor width, when present."""
        suffix_widths = frozenset(
            suffix_width
            for declaration_type in cls.__registry__.values()
            for suffix_width in (
                declaration_type.indexed_suffix_token_width(feature_tokens),
            )
            if suffix_width is not None
        )
        if not suffix_widths:
            return None
        if len(suffix_widths) != 1:
            raise ValueError(
                "Measurement feature declarations disagree on indexed suffix width "
                f"for {feature_tokens!r}: {tuple(sorted(suffix_widths))!r}."
            )
        return next(iter(suffix_widths))

    @classmethod
    @abstractmethod
    def from_feature_name(
        cls,
        feature_name: str,
    ) -> object | None:
        """Parse ``feature_name`` into this declaration's nominal identity."""

    @classmethod
    @abstractmethod
    def feature_name(
        cls,
        identity: object,
    ) -> str:
        """Render one nominal feature identity."""

    @classmethod
    def indexed_suffix_token_width(
        cls,
        feature_tokens: tuple[str, ...],
    ) -> int | None:
        """Return a trailing descriptor width, or none for non-indexed features."""
        del feature_tokens
        return None


class RuntimeMeasurementIndexedDescriptorDeclaration(RuntimeMeasurementFeatureDeclaration):
    """Dynamic feature declaration whose identity contains an indexed descriptor."""

    @classmethod
    def is_declaration_type(
        cls,
        declaration_type: type[RuntimeMeasurementFeatureDeclaration],
    ) -> bool:
        """Return whether a dynamic declaration owns an indexed descriptor."""
        return issubclass(declaration_type, cls)

    @classmethod
    def require_registered(
        cls,
        declaration_type: type[RuntimeMeasurementFeatureDeclaration],
    ) -> type[RuntimeMeasurementIndexedDescriptorDeclaration]:
        """Return a registered indexed-descriptor declaration type."""
        registered = super().require_registered(declaration_type)
        if not cls.is_declaration_type(registered):
            raise TypeError(
                "Indexed descriptor declaration must inherit "
                "RuntimeMeasurementIndexedDescriptorDeclaration."
            )
        return registered

    @classmethod
    def matching_declarations(
        cls,
        feature_name: str,
    ) -> tuple[
        tuple[type[RuntimeMeasurementIndexedDescriptorDeclaration], object], ...
    ]:
        """Return indexed declarations that parse ``feature_name`` exactly."""
        return tuple(
            (declaration_type, identity)
            for declaration_type, identity in super().matching_declarations(
                feature_name
            )
            if cls.is_declaration_type(declaration_type)
        )

    @classmethod
    @abstractmethod
    def indexed_suffix_token_width(
        cls,
        feature_tokens: tuple[str, ...],
    ) -> int | None:
        """Return trailing token width owned by the descriptor index, if any."""


class RuntimeMeasurementFeature(str, Enum):
    """Base for generated runtime measurement feature enums."""

    def __new__(
        cls,
        value: str,
        relations: Iterable[RuntimeMeasurementFeatureRelation] = (),
        semantic_markers: Iterable[type[RuntimeMeasurementFeatureSemanticMarker]] = (),
        indexed_descriptor_declarations: Iterable[
            type[RuntimeMeasurementIndexedDescriptorDeclaration]
        ] = (),
        measurement_row_field_name: str | None = None,
    ):
        descriptor_declarations = tuple(
            RuntimeMeasurementIndexedDescriptorDeclaration.require_registered(
                declaration_type
            )
            for declaration_type in indexed_descriptor_declarations
        )
        member = str_enum_member_with_payload(
            cls, value, payload_attribute="_relations", payload=tuple(relations)
        )
        member.__dict__["_semantic_markers"] = tuple(semantic_markers)
        member.__dict__["_indexed_descriptor_declarations"] = descriptor_declarations
        member.__dict__["_measurement_row_field_name"] = (
            normalize_runtime_identifier(value)
            if measurement_row_field_name is None
            else str(measurement_row_field_name)
        )
        return member

    feature_name = AliasProperty[str]("value")
    relations = AliasProperty[tuple[RuntimeMeasurementFeatureRelation, ...]](
        "_relations"
    )
    semantic_markers = AliasProperty[
        tuple[type[RuntimeMeasurementFeatureSemanticMarker], ...]
    ]("_semantic_markers")
    _indexed_descriptor_declaration_types = AliasProperty[
        tuple[type[RuntimeMeasurementIndexedDescriptorDeclaration], ...]
    ]("_indexed_descriptor_declarations")
    measurement_row_field_name = AliasProperty[str]("_measurement_row_field_name")

    def feature_family(self) -> str:
        """Return this feature's normalized runtime family."""
        return normalize_runtime_identifier(self.value)

    def relation_declarations(
        self,
    ) -> tuple[RuntimeMeasurementFeatureRelationDeclaration, ...]:
        """Return relation declarations owned by this feature member."""
        return tuple(
            (
                RuntimeMeasurementFeatureRelationDeclaration(self, relation)
                for relation in self.relations
            )
        )

    def indexed_descriptor_declarations(
        self,
    ) -> tuple[type[RuntimeMeasurementIndexedDescriptorDeclaration], ...]:
        """Return parser/render declarations owned by this feature member."""
        return self._indexed_descriptor_declaration_types


LOCATION_SPATIAL_DOMAIN = VolumeSourceSpatialDomain
"""The spatial domain object locations are reported in (its axis names)."""


ObjectCoreMeasurementFeature = RuntimeMeasurementFeature(
    "ObjectCoreMeasurementFeature",
    {
        "OBJECT_COUNT": "object_count",
        "OBJECT_NUMBER": "object_number",
        **{
            f"CENTER_{axis_name.upper()}": f"center_{axis_name}"
            for axis_name in reversed(LOCATION_SPATIAL_DOMAIN.axis_names)
        },
    },
    module=__name__,
    qualname="ObjectCoreMeasurementFeature",
)
ObjectCoreMeasurementFeature.__doc__ = (
    "Core object-measurement features; one center per location axis."
)


@dataclass(frozen=True)
class ObjectLocationCoordinateValues:
    """Dense label-indexed values and missing-row policy for one coordinate."""

    values: Any
    include_missing: bool
    axis_present: bool = True


def object_location_features() -> tuple[ObjectCoreMeasurementFeature, ...]:
    """Return the center features, last array axis first."""
    return tuple(
        ObjectCoreMeasurementFeature(f"center_{axis_name}")
        for axis_name in reversed(LOCATION_SPATIAL_DOMAIN.axis_names)
    )


def object_location_coordinate_arrays(
    axis_centers: Sequence[Any], counts: Any
) -> tuple[tuple[str, ObjectLocationCoordinateValues], ...]:
    """Return one dense label-indexed center per location axis.

    ``axis_centers`` holds one center array per label-array axis. A location
    axis the labels do not have reports zero; for a planar axis an unlabeled
    object's center is missing instead.
    """
    import numpy as np

    coordinates: list[tuple[str, ObjectLocationCoordinateValues]] = []
    for offset, feature in enumerate(object_location_features(), start=1):
        if len(axis_centers) >= offset:
            values = ObjectLocationCoordinateValues(
                axis_centers[-offset], include_missing=False
            )
        else:
            absent = np.zeros(len(counts))
            axis_name = LOCATION_SPATIAL_DOMAIN.axis_names[-offset]
            if axis_name in SourceSpatialDomain.axis_names:
                absent = np.asarray(absent, dtype=float).copy()
                absent[counts == 0] = np.nan
            values = ObjectLocationCoordinateValues(
                absent, include_missing=False, axis_present=False
            )
        coordinates.append((feature.value, values))
    return tuple(coordinates)


class MeasurementRowAxisField(str, Enum):
    """Canonical row-axis fields for long/tall measurement tables."""

    SLICE_INDEX = "slice_index"
    FEATURE_NAME = "feature_name"
    MEASUREMENT_NAME = "measurement_name"
    OUTPUT_NAME = "output_name"
    OBJECT_NAME = "object_name"
    OBJECT_LABEL = "object_label"
    OBJECT_NUMBER = "object_number"
    OBJECT_ID = "object_id"
    LABEL = "label"
    OBJECT_ROW_IDENTITY = "openhcs_object_row_identity"
    SOURCE_IMAGE_NAME = "source_image_name"
    BIN_INDEX = "bin_index"
    BIN_COUNT = "bin_count"
    SCALE = "scale"
    DIRECTION = "direction"
    GRAY_LEVELS = "gray_levels"
    ZERNIKE_N = "n"
    ZERNIKE_M = "m"

    @property
    def is_slice_index(self) -> bool:
        return self is MeasurementRowAxisField.SLICE_INDEX

    def project_source_provenance(
        self,
        source_provenance: SourceImageProvenance,
        value: object,
    ) -> SourceImageProvenance:
        """Apply this axis projection to source provenance when it selects a plane."""
        if self is MeasurementRowAxisField.SLICE_INDEX:
            return source_provenance.for_source_plane(value)
        return source_provenance

    @classmethod
    def has_object_label_in_row(
        cls,
        read_field: Callable[[str], object | None],
    ) -> bool:
        """Return whether the row populates the object-label axis field."""
        return read_field(cls.OBJECT_LABEL.value) is not None

    @classmethod
    def field_names(cls) -> frozenset[str]:
        """Return every canonical row-axis field name."""
        return frozenset(
            (
                *(field.value for field in cls),
                *AxisFamily.active().names(),
            )
        )

    @classmethod
    def object_id_fields(cls) -> tuple[MeasurementRowAxisField, ...]:
        """Return axis fields that can identify an object row."""
        return (
            cls.OBJECT_LABEL,
            cls.OBJECT_NUMBER,
            cls.OBJECT_ID,
            cls.LABEL,
        )

    @classmethod
    def object_id_field_names(cls) -> tuple[str, ...]:
        """Return canonical object-row identity field names."""
        return tuple(field.value for field in cls.object_id_fields())

    @classmethod
    def normalized_object_id_field_names(cls) -> frozenset[str]:
        """Return normalized object-row identity field names."""
        return frozenset(
            normalize_runtime_identifier(field_name)
            for field_name in (
                *cls.object_id_field_names(),
                cls.OBJECT_ROW_IDENTITY.value,
            )
        )

    @classmethod
    def object_ownership_fields(cls) -> tuple[MeasurementRowAxisField, ...]:
        """Return row-axis fields that declare row ownership."""
        return (cls.OBJECT_NAME, cls.SOURCE_IMAGE_NAME)

    @classmethod
    def object_ownership_field_names(cls) -> tuple[str, ...]:
        """Return canonical row ownership field names."""
        return tuple(field.value for field in cls.object_ownership_fields())

    @classmethod
    def feature_name_fields(cls) -> tuple[MeasurementRowAxisField, ...]:
        """Return axis fields that name long-form measurement features."""
        return (cls.FEATURE_NAME, cls.MEASUREMENT_NAME, cls.OUTPUT_NAME)

    @classmethod
    def feature_name_field_names_ordered(cls) -> tuple[str, ...]:
        """Return long-form feature-name fields in semantic priority order."""
        return tuple(field.value for field in cls.feature_name_fields())

    @classmethod
    def feature_name_field_names(cls) -> frozenset[str]:
        """Return canonical long-form feature-name field names."""
        return frozenset(cls.feature_name_field_names_ordered())

    @classmethod
    def normalized_feature_name_field_names(cls) -> frozenset[str]:
        """Return normalized long-form feature-name field names."""
        return frozenset(
            normalize_runtime_identifier(field_name)
            for field_name in cls.feature_name_field_names()
        )


class MeasurementRowValueField(str, Enum):
    """Canonical scalar value fields for long/tall measurement rows."""

    RESULT_VALUE = "result_value"
    MEASUREMENT_VALUE = "measurement_value"
    VALUE = "value"
    MEAN_VALUE = "mean_value"

    @classmethod
    def fields(cls) -> tuple[MeasurementRowValueField, ...]:
        """Return scalar measurement value fields in semantic priority order."""
        return (cls.RESULT_VALUE, cls.MEASUREMENT_VALUE, cls.VALUE, cls.MEAN_VALUE)

    @classmethod
    def field_names_ordered(cls) -> tuple[str, ...]:
        """Return scalar measurement value field names in semantic priority order."""
        return tuple(field.value for field in cls.fields())

    @classmethod
    def field_names(cls) -> frozenset[str]:
        """Return every canonical scalar measurement value field name."""
        return frozenset(cls.field_names_ordered())

    @classmethod
    def normalized_field_names(cls) -> frozenset[str]:
        """Return normalized scalar measurement value field names."""
        return frozenset(
            normalize_runtime_identifier(field_name) for field_name in cls.field_names()
        )


@dataclass(frozen=True)
class MeasurementScalarLiteral:
    """Scalar classification shared by measurement row and setting policies."""

    raw_value: object
    _NUMERIC_LITERAL_RE: ClassVar[re.Pattern[str]] = re.compile(
        "^[+-]?(?:(?:\\d+(?:\\.\\d*)?|\\.\\d+)(?:[eE][+-]?\\d+)?|nan|inf|infinity)$",
        re.IGNORECASE,
    )

    @property
    def token(self) -> str | None:
        if self.raw_value in (None, ""):
            return None
        if isinstance(self.raw_value, bool):
            return str(int(self.raw_value))
        if isinstance(self.raw_value, (int, float, np.integer, np.floating)):
            return str(self.raw_value)
        if isinstance(self.raw_value, str):
            stripped = self.raw_value.strip()
            return stripped or None
        return None

    @classmethod
    def is_non_absent(cls, value: object) -> bool:
        """Return whether ``value`` represents a non-absent measurement scalar."""
        return cls(value).token is not None

    @classmethod
    def non_absent_values(cls, values: Sequence[object]) -> np.ndarray:
        """Classify physical cells while retaining explicit nonfinite values."""
        if isinstance(values, np.ndarray) and values.dtype.kind in "iuf":
            return np.ones(values.shape, dtype=bool)
        array = np.asarray(values, dtype=object)
        return np.asarray([cls.is_non_absent(value) for value in array], dtype=bool)

    @property
    def is_numeric(self) -> bool:
        token = self.token
        return token is not None and self._NUMERIC_LITERAL_RE.match(token) is not None

    @property
    def numeric_value(self) -> float | None:
        token = self.token
        if token is None or self._NUMERIC_LITERAL_RE.match(token) is None:
            return None
        return float(token)

    @property
    def is_finite_numeric(self) -> bool:
        value = self.numeric_value
        return value is not None and math.isfinite(value)

    @property
    def is_nonfinite_numeric(self) -> bool:
        value = self.numeric_value
        return value is not None and (not math.isfinite(value))

    @property
    def finite_numeric_value(self) -> float | None:
        value = self.numeric_value
        return value if value is not None and math.isfinite(value) else None

    @property
    def integer_value(self) -> int | None:
        value = self.finite_numeric_value
        if value is None:
            return None
        integer = int(value)
        return integer if float(integer) == value else None

    @property
    def is_present_axis_value(self) -> bool:
        if self.token is None:
            return False
        return self.is_finite_numeric if self.is_numeric else True

    @property
    def is_present_measurement_value(self) -> bool:
        if self.token is None:
            return False
        value = self.numeric_value
        if value is None:
            return True
        return not math.isnan(value)

    @property
    def is_padding_measurement_value(self) -> bool:
        return not self.is_present_measurement_value


def measurement_axis_integer_value(
    value: object, axis: MeasurementRowAxisField
) -> int | None:
    """Return one present integer axis value, or ``None`` for absent values."""
    if value is None:
        return None
    if isinstance(value, str):
        stripped = value.strip()
        if not stripped:
            return None
        literal = MeasurementScalarLiteral(stripped)
        if not literal.is_present_axis_value:
            return None
        integer_value = literal.integer_value
        if integer_value is None:
            raise ValueError(
                f"Measurement axis field {axis.value!r} requires integer-compatible values, got {value!r}."
            )
        return integer_value
    if isinstance(value, (bool, np.bool_)):
        return int(value)
    if isinstance(value, (int, np.integer)):
        return int(value)
    if isinstance(value, (float, np.floating)):
        if not math.isfinite(float(value)):
            return None
        integer = int(value)
        if float(integer) == float(value):
            return integer
        raise ValueError(
            f"Measurement axis field {axis.value!r} requires integer-compatible values, got {value!r}."
        )
    literal = MeasurementScalarLiteral(value)
    if not literal.is_present_axis_value:
        return None
    integer_value = literal.integer_value
    if integer_value is None:
        raise ValueError(
            f"Measurement axis field {axis.value!r} requires integer-compatible values, got {value!r}."
        )
    return integer_value


def measurement_axis_integer_domain(
    values: Sequence[object], axis: MeasurementRowAxisField
) -> tuple[int, ...]:
    """Return the present integer domain for one row-axis value vector."""
    if isinstance(values, np.ndarray) and values.size == 0:
        return ()
    if isinstance(values, np.ndarray) and np.issubdtype(values.dtype, np.bool_):
        return tuple((int(value) for value in np.unique(values)))
    if isinstance(values, np.ndarray) and np.issubdtype(values.dtype, np.integer):
        return tuple((int(value) for value in np.unique(values)))
    if isinstance(values, np.ndarray) and np.issubdtype(values.dtype, np.floating):
        finite_values = values[np.isfinite(values)]
        if finite_values.size == 0:
            return ()
        integer_values = finite_values.astype(np.int64)
        if not bool(np.all(finite_values == integer_values)):
            invalid_value = finite_values[finite_values != integer_values][0]
            raise ValueError(
                f"Measurement axis field {axis.value!r} requires integer-compatible values, got {invalid_value!r}."
            )
        return tuple((int(value) for value in np.unique(integer_values)))
    return tuple(
        dict.fromkeys(
            (
                integer_value
                for value in values
                for integer_value in (measurement_axis_integer_value(value, axis),)
                if integer_value is not None
            )
        )
    )


@dataclass(frozen=True)
class MeasurementSubject:
    """Entity measured by a measurement table."""

    scope: MeasurementScope
    name: str | None = None
    id_field: str | None = None

    def __post_init__(self) -> None:
        scope = MeasurementScope(
            self.scope,
        )
        object.__setattr__(self, "scope", scope)
        if self.name == "":
            raise ValueError("MeasurementSubject.name cannot be empty.")
        if self.id_field == "":
            raise ValueError("MeasurementSubject.id_field cannot be empty.")
        if scope.requires_subject_name and self.name is None:
            raise ValueError(
                f"MeasurementSubject.name is required for {scope.value} scope."
            )

    @property
    def source_image_name(self) -> str | None:
        """Return the concrete source image represented by this subject, if any."""
        if self.name is None:
            return None
        return self.scope.source_image_name(
            self.name,
            MeasurementDialect.unqualified_sample_names(),
        )

    @property
    def row_identity_domain(self) -> tuple[MeasurementScope, str | None, str | None]:
        """Return the row domain independently of an image's source qualifier.

        Named image subjects share image-set row identity. Object and relationship
        names identify different row domains and cannot be combined implicitly.
        """

        name = None if self.scope.is_sample else self.name
        return self.scope, name, self.id_field

    @property
    def object_name(self) -> str | None:
        """Return the concrete object set represented by this subject, if any."""
        return self.name if self.scope.is_object else None

    def resolve_query_object_mask(
        self,
        object_name: str,
        *,
        has_row_object_names: bool,
        mask_for_object: Callable[[str], Any],
    ) -> tuple[bool, Any]:
        """Return ``(matched, optional_row_mask)`` for a query targeting ``object_name``."""
        declared = self.object_name
        if declared is not None:
            return (declared == object_name, None)
        if not has_row_object_names:
            return (False, None)
        return (True, mask_for_object(object_name))

    @property
    def object_id_field(self) -> str | None:
        """Return the object identifier field represented by this subject."""
        return self.id_field if self.scope.is_object else None

    def object_id_field_in(self, columns: Sequence[str]) -> str | None:
        """Return the declared object-ID field when it is present in ``columns``."""
        declared = self.object_id_field
        if declared is not None and declared in columns:
            return declared
        return None

    @property
    def identity_token(self) -> str:
        """Return the stable identity of this measurement subject."""
        return ":".join(
            (
                "measurement_subject",
                self.scope.value,
                self.name or "",
                self.id_field or "",
            )
        )

    def for_subject_build(self, settings) -> bool:
        """Handle table.subject presence for CellProfilerAnalystProjectionBuilder.build."""
        return self.object_name is not None and settings.exports_object(self.object_name)

    def for_subject_collect_image_aggregates(self) -> None:
        """Handle subject presence for CellProfilerAnalystProjectionBuilder._collect_image_aggregates."""
        if self.object_name is None:
            raise ValueError('CPA object aggregate requires an object subject.')

    def for_subject_collect_partition(self) -> None:
        """Handle subject presence for CellProfilerAnalystProjectionBuilder._collect_partition."""
        if self.object_name is None:
            raise ValueError('CPA object table requires an object subject.')

    def for_subject_feature_names(self, excluded) -> None:
        """Handle table.subject presence for ColumnarMeasurementTableSchema.feature_names."""
        if self.object_id_field is not None:
            excluded.add(self.object_id_field)

    def for_subject_measurement_subject_name(self, table: MeasurementTable) -> str:
        """Handle subject presence for _measurement_subject_name."""
        if self.name is None:
            raise ValueError(f'Object measurement table {table.name!r} has no subject.')
        return self.name

    def for_subject_measurement_table_may_declare_object_name(self, table: MeasurementTable) -> bool:
        """Handle table.subject presence for _measurement_table_may_declare_object_name."""
        if self.object_name is not None:
            return True
        return any((field.name == MeasurementRowAxisField.OBJECT_NAME.value for field in table.rows.fields))

    def for_subject_object_names(self, owner) -> tuple[str, ...]:
        """Handle table.subject presence for ColumnarMeasurementTableSchema.object_names."""
        if self.object_name is not None:
            return (self.object_name,)
        return owner.distinct_object_names()

    def for_subject_required_table_subject_name(self, table) -> str:
        """Handle subject presence for _required_table_subject_name."""
        if self.name is None:
            raise ValueError(f'Projected table {table.table_name!r} requires a named subject.')
        return self.name

    def for_subject_tables_for_object_feature(self, table, schema) -> bool:
        """Handle table.subject presence for ColumnarMeasurementTableSchema.tables_for_object_feature."""
        return self.object_id_field is not None and (not schema.object_names(table))

    def for_subject_table_summaries(self, query_object_name, schema, object_mask):
        """Handle table.subject presence for MeasurementFeatureQuery.table_summaries."""
        if self.object_name is None:
            return schema.object_mask(query_object_name)
        return object_mask


@dataclass(frozen=True)
class RuntimeScopedMeasurementTable:
    """Measurement table plus the execution scope and record it came from."""

    table: MeasurementTable
    record_identity: str | None = None
    execution_scope: RuntimeExecutionAxisScope | None = None
    occurrence_identity: object = field(
        default_factory=object,
        repr=False,
        compare=False,
    )

    def projected_rows_for(self, image_set_numbering: Any) -> ColumnarRows:
        """Return rows projected into CPA image-set numbering using this table's scope."""
        if self.table.subject.scope.is_run:
            return self.table.rows
        if self.execution_scope is None:
            raise ValueError(
                f"Measurement table {self.table.name!r} requires an execution scope."
            )
        return image_set_numbering.project_measurement_rows(
            scope=self.execution_scope,
            table=self.table,
        )
