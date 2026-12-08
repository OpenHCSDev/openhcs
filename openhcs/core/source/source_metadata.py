"""Typed source metadata roles shared across source matching and runtime contexts."""

from __future__ import annotations

import re
from abc import ABC, abstractmethod
from collections.abc import Callable, Iterable, Iterator, Mapping, Sequence
from dataclasses import dataclass, field
from enum import StrEnum
from functools import lru_cache
from math import isfinite
from pathlib import Path
from types import MappingProxyType
from typing import (
    Annotated,
    ClassVar,
    NoReturn,
    Self,
    TypeAlias,
    TypeVar,
)

from metaclass_registry import AutoRegisterMeta
from python_introspect import RegisteredClassChoices
from zmqruntime.viewer_protocol import ViewerWireField

from openhcs.core.source.source_path_identity import source_path_identity_key
from openhcs.core.axes.axis_declarations import AxisFamily, ColourAxis, StackAxis
from openhcs.core.source.common_runtime_value import CommonRuntimeValue
from openhcs.core.axes.axis_declarations import Axis

SourceBindingValue = TypeVar("SourceBindingValue")


class MetadataSource(ABC, metaclass=AutoRegisterMeta):
    """Which text of a source path metadata extraction rules search."""

    __registry_key__ = "name"
    __skip_if_no_key__ = True
    __registry__: ClassVar[dict[str, type[MetadataSource]]] = {}

    name: ClassVar[str | None] = None
    """Spelling in forms and on the wire."""

    @staticmethod
    @abstractmethod
    def texts(file_path: str) -> tuple[str, ...]:
        """The texts a rule's pattern is searched in, in order."""


class SourceFilterSubject(ABC, metaclass=AutoRegisterMeta):
    """Which part of a source path one filter clause inspects."""

    __registry_key__ = "name"
    __skip_if_no_key__ = True
    __registry__: ClassVar[dict[str, type[SourceFilterSubject]]] = {}

    name: ClassVar[str | None] = None
    """Spelling in forms and on the wire."""

    @staticmethod
    @abstractmethod
    def text_of(file_path: str) -> str:
        """The text of ``file_path`` this subject names."""

    @classmethod
    def cellprofiler_shorthand_clause(
        cls,
        normalized_operator: str,
        *,
        negated: bool,
    ) -> object | None:
        """Return a shorthand filter clause when this subject declares one."""
        del normalized_operator, negated
        return None


class SourceFilterMatchType(ABC, metaclass=AutoRegisterMeta):
    """How one source filter clause matches a source path."""

    __registry_key__ = "name"
    __skip_if_no_key__ = True
    __registry__: ClassVar[dict[str, type[SourceFilterMatchType]]] = {}

    name: ClassVar[str | None] = None
    """Spelling in forms and on the wire."""

    @classmethod
    def normalize_clause_value(cls, clause: SourceFilterClause) -> None:
        object.__setattr__(clause, "value", None)
    """The clause carries a comparison operand."""

    @classmethod
    @abstractmethod
    def matches(cls, file_path: str, text: str, clause: SourceFilterClause) -> bool:
        """Whether ``file_path``, whose subject text is ``text``, matches."""

    @classmethod
    def handle_images_filters(cls) -> bool:
        """Dispatch behavior for _images_filters."""
        return False


@dataclass(frozen=True)
class SourceFilterClause:
    """Typed filter clause applied before metadata extraction."""

    subject: Annotated[
        type[SourceFilterSubject], RegisteredClassChoices(SourceFilterSubject)
    ]
    """Part of the source path inspected by this clause."""

    match_type: Annotated[
        type[SourceFilterMatchType], RegisteredClassChoices(SourceFilterMatchType)
    ]
    """Comparison applied to the selected path text."""

    value: str | None = None
    """Comparison operand; omitted for path predicates such as ``PathIsImage``."""

    any_group: int | None = None
    """Optional OR-group identifier.

    Clauses without a group must all match. Clauses sharing a non-negative group
    are alternatives, and at least one clause in every declared group must match.
    """

    def __post_init__(self) -> None:
        if self.any_group is not None:
            if not isinstance(self.any_group, int) or self.any_group < 0:
                raise ValueError(
                    "SourceFilterClause.any_group must be a nonnegative integer."
                )
        self.match_type.normalize_clause_value(self)

    def require_value(self, match_type_name: str) -> str:
        """Return the comparison operand required by a text-matching clause."""
        if self.value is None:
            raise ValueError(f"{match_type_name} source filters require a value.")
        return self.value

    def require_no_value(self, match_type_name: str) -> None:
        """Validate that a path-predicate clause carries no comparison operand."""
        if self.value is not None:
            raise ValueError(f"{match_type_name} source filters do not accept a value.")

    def matches(self, file_path: str) -> bool:
        """Whether one source path satisfies this clause."""

        return self.match_type.matches(
            file_path, self.subject.text_of(file_path), self
        )

    def evaluate_into(
        self, file_path: str, any_group_matches: dict[int, bool]
    ) -> bool:
        """Evaluate this clause into ``any_group_matches``; return False if an ungrouped clause fails."""
        matches = self.matches(file_path)
        if self.any_group is None:
            return matches
        any_group_matches[self.any_group] = (
            any_group_matches.get(self.any_group, False) or matches
        )
        return True

    def for_clause_normalize_clause_value(self, owner) -> None:
        """Handle clause presence for TextMatchType.normalize_clause_value."""
        if self.value is None:
            raise ValueError(f'SourceFilterClause.value is required for {owner.name}.')
        object.__setattr__(self, 'value', str(self.value))


def normalize_source_binding_values(
    field_name: str,
    values: tuple[SourceBindingValue, ...],
    value_type: type[SourceBindingValue],
) -> tuple[SourceBindingValue, ...]:
    """Return a typed tuple for one source-binding field."""

    normalized_values = tuple(values)
    for value in normalized_values:
        if not isinstance(value, value_type):
            raise TypeError(
                f"{field_name} must contain {value_type.__name__} "
                f"values, got {type(value).__name__}."
            )
    return normalized_values


@dataclass(frozen=True)
class MetadataExtractionRule:
    """Regex-backed metadata extraction rule for source binding resolution."""

    source: Annotated[type[MetadataSource], RegisteredClassChoices(MetadataSource)]
    """Source-path text searched by the regular expression."""

    pattern: str
    """Regular expression containing one or more named metadata capture groups."""

    filters: tuple[SourceFilterClause, ...] = ()
    """Optional path clauses limiting which sources this extraction rule processes."""

    def __post_init__(self) -> None:
        if not self.pattern:
            raise ValueError("MetadataExtractionRule.pattern cannot be empty.")
        compiled_pattern = re.compile(str(self.pattern))
        if not compiled_pattern.groupindex:
            raise ValueError(
                "MetadataExtractionRule.pattern must define at least one named "
                "capture group."
            )
        object.__setattr__(self, "pattern", str(self.pattern))
        object.__setattr__(
            self,
            "filters",
            normalize_source_binding_values(
                "MetadataExtractionRule.filters",
                self.filters,
                SourceFilterClause,
            ),
        )

    @property
    def capture_fields(self) -> tuple[str, ...]:
        """Return named metadata fields in their regex declaration order."""

        return tuple(re.compile(self.pattern).groupindex)


DECLARED_SOURCE_METADATA_FIELD = "OpenHCSOriginalSourceMetadata"
SOURCE_FILTER_PATHS_METADATA_FIELD = "OpenHCSSourceFilterPaths"
SOURCE_PLANE_INDEX_FIELD = "source_plane_index"
SOURCE_PLANE_COUNT_FIELD = "source_plane_count"
SOURCE_VOXEL_SPACING_FIELD = "OpenHCSSourceVoxelSpacingZYX"
SOURCE_VOXEL_SPACING_UNIT_FIELD = "OpenHCSSourceVoxelSpacingUnit"

SourceMetadataNonNullScalar: TypeAlias = str | int | float | bool
SourceMetadataScalar: TypeAlias = SourceMetadataNonNullScalar | None
SourceMetadataValue: TypeAlias = (
    SourceMetadataScalar | Mapping[str, SourceMetadataScalar]
)
SourceMetadataMapping: TypeAlias = Mapping[str, SourceMetadataValue]
SourceMetadataIdentityValue: TypeAlias = (
    SourceMetadataScalar | tuple[tuple[str, SourceMetadataScalar], ...]
)
SourceMetadataIdentityItems: TypeAlias = tuple[
    tuple[str, SourceMetadataIdentityValue],
    ...,
]


_MetadataViewT = TypeVar("_MetadataViewT")


@dataclass(frozen=True, eq=False)
class SourceMetadataFields(Mapping[str, SourceMetadataValue]):
    """Common field projection algorithms with nominal lifetime-selected views."""

    fields: tuple[tuple[str, SourceMetadataValue], ...]

    @staticmethod
    def canonical_component_value(
        component: type[Axis] | None,
        value: SourceMetadataScalar,
    ) -> str | int:
        """Canonicalize numeric variable coordinates while retaining labels."""
        return str(value) if component is None else component.handle_canonical_component_value(value)

    @classmethod
    def from_mapping(cls, metadata: SourceMetadataMapping) -> Self:
        return cls(tuple(metadata.items()))

    @classmethod
    def normalized_value(cls, value: SourceMetadataValue) -> SourceMetadataValue:
        if isinstance(value, Mapping):
            return MappingProxyType(
                {
                    str(key): cls.normalized_scalar(nested_value)
                    for key, nested_value in value.items()
                }
            )
        return cls.normalized_scalar(value)

    @classmethod
    def normalized_mapping(
        cls, metadata: SourceMetadataMapping
    ) -> SourceMetadataMapping:
        return MappingProxyType(
            {str(key): cls.normalized_value(value) for key, value in metadata.items()}
        )

    @classmethod
    def normalized_scalar(cls, value: SourceMetadataScalar) -> SourceMetadataScalar:
        """Admit the shared scalar grammar before applying the owner's policy."""
        if value is None:
            return None
        if isinstance(value, SourceMetadataNonNullScalar):
            return cls._normalize_accepted_scalar(value)
        return cls._reject_scalar(value)

    @staticmethod
    def _normalize_accepted_scalar(
        value: SourceMetadataNonNullScalar,
    ) -> SourceMetadataNonNullScalar:
        if isinstance(value, str):
            return normalized_path_metadata_value(value)
        return value

    @staticmethod
    def _reject_scalar(value: object) -> NoReturn:
        raise TypeError(
            "Source metadata scalar values must be str, int, float, bool, or None, "
            f"got {type(value).__name__}."
        )

    def __getitem__(self, key: str) -> SourceMetadataValue:
        for field_key, value in self.fields:
            if field_key == key:
                return value
        raise KeyError(key)

    def __iter__(self) -> Iterator[str]:
        return (key for key, _value in self.fields)

    def __len__(self) -> int:
        return len(self.fields)

    @abstractmethod
    def __eq__(self, other: object) -> bool:
        """Compare through the declared record or mapping namespace."""

    def _derived_view(
        self, key: str | type[Axis], derive: Callable[[], _MetadataViewT]
    ) -> _MetadataViewT:
        return derive()

    @classmethod
    def _owned(cls, metadata: SourceMetadataMapping) -> SourceMetadataFields:
        if isinstance(metadata, cls):
            return metadata
        return _RawSourceMetadataFields(metadata)

    @classmethod
    def _view(
        cls,
        metadata: SourceMetadataMapping,
        key: str | type[Axis],
        derive: Callable[[], _MetadataViewT],
    ) -> _MetadataViewT:
        return cls._owned(metadata)._derived_view(key, derive)

    @classmethod
    def scalar_items(
        cls, metadata: SourceMetadataMapping
    ) -> tuple[tuple[str, SourceMetadataScalar], ...]:
        """Read current raw fields or the immutable owner's scalar projection."""
        return cls._view(
            metadata,
            "scalar_items",
            lambda: tuple(
                (str(key), value)
                for key, value in metadata.items()
                if key != DECLARED_SOURCE_METADATA_FIELD
                and not isinstance(value, Mapping)
            ),
        )

    @classmethod
    def scalar_values(
        cls, metadata: SourceMetadataMapping
    ) -> tuple[SourceMetadataScalar, ...]:
        return tuple(value for _key, value in cls.scalar_items(metadata))

    @classmethod
    def declared_items(
        cls, metadata: SourceMetadataMapping
    ) -> tuple[tuple[str, SourceMetadataScalar], ...]:
        def project() -> tuple[tuple[str, SourceMetadataScalar], ...]:
            declared_metadata = metadata.get(DECLARED_SOURCE_METADATA_FIELD)
            if declared_metadata is None:
                return ()
            return DeclaredSourceMetadata.from_reserved_value(
                declared_metadata, path=DECLARED_SOURCE_METADATA_FIELD
            ).fields

        return cls._view(metadata, "declared_items", project)

    @classmethod
    def source_filter_paths(cls, metadata: SourceMetadataMapping) -> tuple[str, ...]:
        def project() -> tuple[str, ...]:
            paths = metadata.get(SOURCE_FILTER_PATHS_METADATA_FIELD)
            if paths is None:
                return ()
            return SourceFilterPathMetadata.from_reserved_value(
                paths, path=SOURCE_FILTER_PATHS_METADATA_FIELD
            ).paths

        return cls._view(metadata, "source_filter_paths", project)

    @classmethod
    def identity_items(
        cls, metadata: SourceMetadataMapping
    ) -> SourceMetadataIdentityItems:
        def project() -> SourceMetadataIdentityItems:
            return tuple(
                sorted(
                    (
                        str(key),
                        (
                            tuple(sorted((str(k), v) for k, v in value.items()))
                            if isinstance(value, Mapping)
                            else value
                        ),
                    )
                    for key, value in metadata.items()
                )
            )

        return cls._view(metadata, "identity_items", project)

    @classmethod
    def provenance_identity_items(
        cls, metadata: SourceMetadataMapping
    ) -> tuple[tuple[str, str], ...]:
        """Derive stable provenance identity from the owner's canonical field view."""
        return cls._view(
            metadata,
            "provenance_identity_items",
            lambda: tuple((key, repr(value)) for key, value in cls.identity_items(metadata)),
        )

    @classmethod
    def literal_value(
        cls,
        metadata: SourceMetadataMapping,
        key: str,
    ) -> SourceMetadataScalar:
        def project() -> dict[str, SourceMetadataScalar]:
            scalars = cls.scalar_items(metadata)
            original = cls.declared_items(metadata)
            values: dict[str, SourceMetadataScalar] = {}
            for fields in (original, scalars):
                for name, value in fields:
                    if value is not None:
                        values.setdefault(str(name), value)
            return values

        return cls._view(metadata, "literal_values", project).get(key)

    @property
    def _accepted_components_complete(self) -> bool:
        """Whether retained, already demanded views cover every component slot."""
        return False

    @classmethod
    def literal_field_types(
        cls, metadata_records: Iterable[SourceMetadataMapping]
    ) -> Mapping[str, type[object] | None]:
        """Infer ordered source literal types for one admitted source cohort."""
        types_by_name: dict[str, set[type[object]]] = {}
        for metadata in metadata_records:
            for name, value in cls.declared_items(metadata):
                value_types = types_by_name.setdefault(name, set())
                if value is not None:
                    value_types.add(type(value))
        return MappingProxyType({
            name: next(iter(value_types)) if len(value_types) == 1 else None
            for name, value_types in types_by_name.items()
        })

    @classmethod
    def component_value(
        cls, metadata: SourceMetadataMapping, component: type[Axis]
    ) -> str | None:
        return cls._view(
            metadata,
            component,
            lambda: SourceAxisProjection.metadata_value(component, metadata),
        )

    @classmethod
    def _ordered_component_fields(
        cls, metadata: SourceMetadataMapping
    ) -> Iterator[tuple[type[Axis], SourceMetadataNonNullScalar]]:
        """Admit component fields once, with canonical spelling before aliases."""
        scalars = cls.scalar_items(metadata)
        cls.declared_items(metadata)
        aliases: list[tuple[type[Axis], SourceMetadataNonNullScalar]] = []
        for name, value in scalars:
            if value is None:
                continue
            name = str(name)
            component = source_metadata_component(name)
            if component is None:
                continue
            item = (component, value)
            if name == component.name:
                yield item
            else:
                aliases.append(item)
        yield from aliases

    @classmethod
    def component_values(
        cls, metadata: SourceMetadataMapping, component: type[Axis]
    ) -> tuple[str, ...]:
        """Read only the requested component from the current field admission."""
        return tuple(dict.fromkeys(
            str(value)
            for owner, value in cls._ordered_component_fields(metadata)
            if owner is component
        ))

    @classmethod
    def component_domains(
        cls, metadata: SourceMetadataMapping
    ) -> Mapping[type[Axis], tuple[str, ...]]:
        """Expand all ordered component domains from one current field admission."""
        domains: dict[type[Axis], list[str]] = {}
        for component, value in cls._ordered_component_fields(metadata):
            domains.setdefault(component, []).append(str(value))
        return {
            component: tuple(dict.fromkeys(values))
            for component, values in domains.items()
        }

    is_owned_metadata: ClassVar[bool] = False

    @classmethod
    def readonly_snapshot(cls, metadata: SourceMetadataMapping) -> SourceMetadataMapping:
        """Preserve the old mapping snapshot while retaining an owned record's lifetime."""
        return cls._owned(metadata)._readonly_snapshot()

    def _readonly_snapshot(self) -> SourceMetadataMapping:
        return MappingProxyType(dict(self))

    @classmethod
    def composition_snapshot(cls, metadata: SourceMetadataMapping) -> SourceMetadataMapping:
        """Capture one composition's raw fields; owned records already hold that snapshot."""
        return cls._owned(metadata)._composition_snapshot()

    def _composition_snapshot(self) -> SourceMetadataMapping:
        return dict(self)

    @classmethod
    def derived_mapping(
        cls,
        metadata: SourceMetadataMapping,
        fields: dict[str, SourceMetadataValue] | None,
    ) -> SourceMetadataMapping:
        """Keep owned lifetime on derived fields; raw callers receive a fresh dict."""
        return cls._owned(metadata)._derive_fields(fields)

    def _derive_fields(
        self, fields: dict[str, SourceMetadataValue] | None
    ) -> SourceMetadataMapping:
        return dict(self) if fields is None else fields

    @classmethod
    def derived_common_snapshot(
        cls,
        metadata_items: Sequence[SourceMetadataMapping],
        values: dict[str, SourceMetadataValue],
    ) -> SourceMetadataMapping:
        """Derive a read-only common snapshot preserving owned lifetime when every input is owned."""
        if metadata_items and all(
            cls._owned(item).is_owned_metadata for item in metadata_items
        ):
            return cls.readonly_snapshot(cls.derived_mapping(metadata_items[0], values))
        return MappingProxyType(dict(values))

    @classmethod
    def with_fields(
        cls,
        metadata: SourceMetadataMapping,
        updates: SourceMetadataMapping,
        *,
        without: Iterable[str] = (),
        components: Iterable[tuple[type[Axis], SourceMetadataScalar]] = (),
        after_components: SourceMetadataMapping | None = None,
    ) -> SourceMetadataMapping:
        excluded = frozenset(without)
        fields = {key: value for key, value in metadata.items() if key not in excluded}
        fields.update(updates)
        for component, value in components:
            fields = {
                key: field_value
                for key, field_value in fields.items()
                if key == DECLARED_SOURCE_METADATA_FIELD
                or source_metadata_component(str(key)) is not component
            }
            fields[component.name] = str(value)
        if after_components is not None:
            fields.update(after_components)
        return cls.derived_mapping(metadata, fields)

    @classmethod
    def with_component(
        cls,
        metadata: SourceMetadataMapping,
        component: type[Axis],
        value: SourceMetadataScalar,
    ) -> SourceMetadataMapping:
        return cls.with_fields(metadata, {}, components=((component, value),))

    @classmethod
    def with_missing_from(
        cls, metadata: SourceMetadataMapping, fallback: SourceMetadataMapping
    ) -> SourceMetadataMapping:
        merged: dict[str, SourceMetadataValue] | None = None
        current = metadata
        components = (
            ()
            if cls._owned(metadata)._accepted_components_complete
            else AxisFamily.active().axes
        )
        for component in components:
            if cls.component_value(current, component) is not None:
                continue
            value = cls.component_value(fallback, component)
            if value is not None:
                if merged is None:
                    merged = dict(metadata)
                merged[component.name] = value
                current = merged
        if cls.literal_value(metadata, "extension") is None:
            extension = cls.literal_value(fallback, "extension")
            if extension is not None:
                if merged is None:
                    merged = dict(metadata)
                merged["extension"] = str(extension)
        if merged is None:
            return cls.derived_mapping(metadata, None)
        return cls.derived_mapping(metadata, merged)


@dataclass(frozen=True, eq=False)
class _RawSourceMetadataFields(SourceMetadataFields):
    """Lightweight adapter over a plain raw metadata mapping."""

    __slots__ = ("_raw",)

    def __init__(self, raw: SourceMetadataMapping) -> None:
        object.__setattr__(self, "_raw", raw)

    def __getitem__(self, key: str) -> SourceMetadataValue:
        return self._raw[key]

    def __iter__(self) -> Iterator[str]:
        return iter(self._raw)

    def __len__(self) -> int:
        return len(self._raw)

    def __eq__(self, other: object) -> bool:
        return self._raw == other

    def _readonly_snapshot(self) -> SourceMetadataMapping:
        return MappingProxyType(dict(self._raw))

    def _composition_snapshot(self) -> SourceMetadataMapping:
        return dict(self._raw)

    def _derive_fields(
        self, fields: dict[str, SourceMetadataValue] | None
    ) -> SourceMetadataMapping:
        return dict(self._raw) if fields is None else fields


class SourceMetadataRecord(SourceMetadataFields):
    """Ordered source metadata carried through declared selector resolution."""

    @abstractmethod
    def resolve(
        self,
        path: str,
        parser: FilenameParser,
        metadata_rules: tuple[MetadataExtractionRule, ...],
    ) -> SourceMetadataRecord | None:
        """Resolve fields through their declared metadata lifetime."""

    @classmethod
    def coerce(
        cls,
        metadata: SourceMetadataMapping,
        *,
        default_cls: type[SourceMetadataRecord],
    ) -> SourceMetadataRecord:
        """Return ``metadata`` unchanged when already a record, else decode with ``default_cls``."""
        if isinstance(metadata, cls):
            return metadata
        return default_cls.from_mapping(metadata)

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, SourceMetadataRecord):
            return NotImplemented
        return self.fields == other.fields

    def __hash__(self) -> int:
        return hash((self.fields,))


@dataclass(frozen=True, eq=False)
class OwnedSourceMetadataFields(SourceMetadataFields):
    """Deep field ownership, indexed lookup, bounded views and local transport lifetime."""

    is_owned_metadata: ClassVar[bool] = True

    _field_index: Mapping[str, SourceMetadataValue] = field(
        init=False, repr=False, compare=False
    )
    _views: dict[str | type[Axis], object] = field(
        default_factory=dict, init=False, repr=False, compare=False
    )
    _cacheable: bool = field(init=False, repr=False, compare=False)

    def __post_init__(self) -> None:
        fields = tuple(
            (str(key), self.normalized_value(value)) for key, value in self.fields
        )
        object.__setattr__(self, "fields", self._normalized_fields(fields))
        self._initialize_derived_views()

    @classmethod
    def coerce(cls, metadata: SourceMetadataMapping) -> Self:
        """Return ``metadata`` unchanged when already an instance of ``cls``."""
        if isinstance(metadata, cls):
            return metadata
        return cls.from_mapping(metadata)

    @staticmethod
    def _normalized_fields(
        fields: tuple[tuple[str, SourceMetadataValue], ...],
    ) -> tuple[tuple[str, SourceMetadataValue], ...]:
        return fields

    def _initialize_derived_views(self) -> None:
        object.__setattr__(self, "_views", {})
        index: dict[str, SourceMetadataValue] = {}
        for key, value in self.fields:
            index.setdefault(key, value)
        object.__setattr__(self, "_field_index", MappingProxyType(index))
        object.__setattr__(
            self,
            "_cacheable",
            all(
                (
                    all(
                        type(v) in (str, int, float, bool, type(None))
                        for v in value.values()
                    )
                    if isinstance(value, Mapping)
                    else type(value) in (str, int, float, bool, type(None))
                )
                for _key, value in self.fields
            ),
        )

    def __reduce__(self):
        fields = tuple(
            (key, dict(value) if isinstance(value, Mapping) else value)
            for key, value in self.fields
        )
        return (type(self)._from_serialized_fields, (fields,))

    @classmethod
    def _from_serialized_fields(
        cls, fields: tuple[tuple[str, SourceMetadataValue], ...]
    ) -> Self:
        """Restore stored spelling and ownership without serializing derived views."""
        record = cls.__new__(cls)
        object.__setattr__(
            record,
            "fields",
            tuple(
                (
                    key,
                    (
                        MappingProxyType(dict(value))
                        if isinstance(value, Mapping)
                        else value
                    ),
                )
                for key, value in fields
            ),
        )
        record._initialize_derived_views()
        return record

    def __getitem__(self, key: str) -> SourceMetadataValue:
        return self._field_index[key]

    @property
    def metadata_contents(self) -> SourceMetadataMapping:
        """Read-only mapping contents, separate from ordered record equality."""
        return self._field_index

    def _derived_view(
        self, key: str | type[Axis], derive: Callable[[], _MetadataViewT]
    ) -> _MetadataViewT:
        if not self._cacheable:
            return derive()
        if key not in self._views:
            self._views[key] = derive()
        return self._views[key]

    @property
    def _accepted_components_complete(self) -> bool:
        return self._cacheable and all(
            self._views.get(component) is not None for component in AxisFamily.active().axes
        )

    def _readonly_snapshot(self) -> SourceMetadataMapping:
        return self

    def _composition_snapshot(self) -> SourceMetadataMapping:
        return self

    def _derive_fields(
        self, fields: dict[str, SourceMetadataValue] | None
    ) -> SourceMetadataMapping:
        return self if fields is None else DurableSourceMetadata.from_mapping(fields)


@dataclass(frozen=True, eq=False)
class ResolvedSourceMetadataRecord(OwnedSourceMetadataFields, SourceMetadataRecord):
    """Owned runtime fields with the existing ordered selector record contract."""

    def _readonly_snapshot(self) -> SourceMetadataMapping:
        return self._derived_view(
            "readonly_snapshot",
            lambda: DurableSourceMetadata.from_mapping(self._field_index),
        )

    def resolve(
        self,
        path: str,
        parser: FilenameParser,
        metadata_rules: tuple[MetadataExtractionRule, ...],
    ) -> SourceMetadataRecord | None:
        return self if self.fields else None


@dataclass(frozen=True, eq=False)
class DurableSourceMetadata(OwnedSourceMetadataFields):
    """Owned literal metadata from durable storage and image field derivation."""

    @staticmethod
    def _normalized_fields(
        fields: tuple[tuple[str, SourceMetadataValue], ...],
    ) -> tuple[tuple[str, SourceMetadataValue], ...]:
        return tuple(dict(fields).items())

    def __eq__(self, other: object) -> bool:
        if isinstance(other, SourceMetadataRecord):
            return NotImplemented
        return Mapping.__eq__(self, other)

    __hash__ = None

    @staticmethod
    def _normalize_accepted_scalar(
        value: SourceMetadataNonNullScalar,
    ) -> SourceMetadataNonNullScalar:
        return value

    @staticmethod
    def _reject_scalar(value: object) -> NoReturn:
        if isinstance(value, Mapping) or (
            isinstance(value, Sequence) and not isinstance(value, str)
        ):
            raise RuntimeError(
                "virtual_workspace source metadata supports scalar values and "
                "one-level scalar mappings only."
            )
        raise RuntimeError(
            "virtual_workspace source metadata scalar values must be strings, "
            "numbers, booleans, or null."
        )


def source_metadata_dict(
    metadata: SourceMetadataMapping,
) -> dict[str, SourceMetadataValue]:
    """Return a detached JSON-compatible source-metadata mapping."""

    detached: dict[str, SourceMetadataValue] = {}
    for key, value in metadata.items():
        field = str(key)
        if field == DECLARED_SOURCE_METADATA_FIELD:
            detached[field] = DeclaredSourceMetadata.from_reserved_value(
                value,
                path=field,
            ).as_dict()
        elif field == SOURCE_FILTER_PATHS_METADATA_FIELD:
            detached[field] = SourceFilterPathMetadata.from_reserved_value(
                value,
                path=field,
            ).as_dict()
        elif isinstance(value, Mapping):
            detached[field] = {
                str(nested_key): source_metadata_scalar(nested_value)
                for nested_key, nested_value in value.items()
            }
        else:
            detached[field] = source_metadata_scalar(value)
    return detached


def source_metadata_scalar(value: SourceMetadataScalar) -> SourceMetadataScalar:
    """Return the canonical scalar representation stored in source metadata."""

    return SourceMetadataFields.normalized_scalar(value)


def normalized_path_metadata_value(value: str) -> str:
    """Normalize absolute path values while leaving ordinary labels unchanged."""

    return _cached_normalized_path_metadata_value(value)


@lru_cache(maxsize=65536)
def _cached_normalized_path_metadata_value(value: str) -> str:
    """Spell an absolute path-like value by its source-path identity."""

    if Path(value).is_absolute():
        return source_path_identity_key(value)
    return value


@dataclass(frozen=True)
class DeclaredSourceMetadata:
    """Source-literal metadata preserved separately from canonical axis fields."""

    fields: tuple[tuple[str, SourceMetadataScalar], ...]

    @classmethod
    def from_mapping(
        cls,
        metadata: Mapping[str, SourceMetadataScalar],
    ) -> DeclaredSourceMetadata:
        return cls(
            tuple(
                (str(key), source_metadata_scalar(value))
                for key, value in metadata.items()
            )
        )

    @classmethod
    def from_reserved_value(
        cls,
        value: SourceMetadataValue,
        *,
        path: str,
    ) -> DeclaredSourceMetadata:
        if not isinstance(value, Mapping):
            raise RuntimeError(
                f"{DECLARED_SOURCE_METADATA_FIELD} for {path!r} must be a mapping, "
                f"got {type(value).__name__}: {value!r}."
            )
        return cls.from_mapping(value)

    def as_dict(self) -> dict[str, SourceMetadataScalar]:
        return dict(self.fields)

    def merge_into(
        self,
        target: dict[str, SourceMetadataValue],
        *,
        path: str,
    ) -> None:
        existing = target.get(DECLARED_SOURCE_METADATA_FIELD)
        merged = (
            {}
            if existing is None
            else DeclaredSourceMetadata.from_reserved_value(
                existing,
                path=path,
            ).as_dict()
        )
        for key, value in self.fields:
            existing_value = merged.get(key)
            if (
                existing_value is not None
                and existing_value != value
                and not (
                    isinstance(existing_value, str)
                    and isinstance(value, str)
                    and normalized_path_metadata_value(existing_value)
                    == normalized_path_metadata_value(value)
                )
            ):
                raise RuntimeError(
                    f"Conflicting original source metadata field {key!r} "
                    f"while parsing source candidate {path!r}: "
                    f"{existing_value!r} != {value!r}."
                )
            merged[key] = value
        target[DECLARED_SOURCE_METADATA_FIELD] = merged

    def overlay_into(
        self,
        target: dict[str, SourceMetadataValue],
        *,
        path: str,
    ) -> None:
        """Apply one later declared metadata stage over earlier literal fields."""

        existing = target.get(DECLARED_SOURCE_METADATA_FIELD)
        merged = (
            {}
            if existing is None
            else DeclaredSourceMetadata.from_reserved_value(
                existing,
                path=path,
            ).as_dict()
        )
        merged.update(self.fields)
        target[DECLARED_SOURCE_METADATA_FIELD] = merged


@dataclass(frozen=True)
class SourceFilterPathMetadata:
    """Source path identities that file selector clauses may target."""

    paths: tuple[str, ...]

    @classmethod
    def from_paths(
        cls,
        paths: tuple[str, ...],
    ) -> SourceFilterPathMetadata:
        return cls(tuple(dict.fromkeys(str(path) for path in paths if str(path))))

    @classmethod
    def from_reserved_value(
        cls,
        value: SourceMetadataValue,
        *,
        path: str,
    ) -> SourceFilterPathMetadata:
        if not isinstance(value, Mapping):
            raise RuntimeError(
                f"{SOURCE_FILTER_PATHS_METADATA_FIELD} for {path!r} must be a mapping, "
                f"got {type(value).__name__}."
            )
        return cls.from_paths(
            tuple(str(path_value) for _key, path_value in sorted(value.items()))
        )

    def as_dict(self) -> dict[str, str]:
        return {str(index): path for index, path in enumerate(self.paths)}

    def merge_into(
        self,
        target: dict[str, SourceMetadataValue],
        *,
        path: str,
    ) -> None:
        existing = target.get(SOURCE_FILTER_PATHS_METADATA_FIELD)
        merged = (
            ()
            if existing is None
            else SourceFilterPathMetadata.from_reserved_value(
                existing,
                path=path,
            ).paths
        )
        target[SOURCE_FILTER_PATHS_METADATA_FIELD] = (
            SourceFilterPathMetadata.from_paths((*merged, *self.paths)).as_dict()
        )


class SourceVoxelSpacingUnit(StrEnum):
    """Coordinate units own their projection into physical scalar calibration."""

    native_unit: str

    MICROMETERS = (
        "micrometers",
        lambda spacing: spacing.isotropic_xy_spacing,
        "micrometer",
        lambda spacing: spacing.values_zyx,
    )
    RELATIVE = "relative", lambda spacing: None, "dimensionless", lambda spacing: None
    PIXELS = "pixels", lambda spacing: None, "pixel", lambda spacing: None

    def __new__(
        cls,
        name: str,
        physical_projection: Callable[[SourceVoxelSpacing], float | None],
        native_unit: str,
        physical_coordinates: Callable[[SourceVoxelSpacing], tuple[float, ...] | None],
    ):
        member = str.__new__(cls, name)
        member._value_ = name
        member._physical_projection = physical_projection
        member.native_unit = native_unit
        member._physical_coordinates = physical_coordinates
        return member

    def physical_pixel_size(self, spacing: SourceVoxelSpacing) -> float | None:
        return self._physical_projection(spacing)

    def physical_coordinates(self, spacing: SourceVoxelSpacing) -> tuple[float, ...] | None:
        """Project coordinates only when this declaration establishes physical units."""
        return self._physical_coordinates(spacing)


@dataclass(frozen=True)
class SourceVoxelSpacing:
    """Source-pixel coordinates, ordered like arrays, with explicit unit semantics.

    Configured values are micrometers. CellProfiler NamesAndTypes coordinates are
    dimensionless ratios normalized by Y, not absolute physical calibration.
    """

    values_zyx: tuple[float, ...] = ()
    """Positive y/x or z/y/x spacing values; an empty tuple means unspecified spacing."""

    unit: SourceVoxelSpacingUnit = SourceVoxelSpacingUnit.MICROMETERS
    """Units of the configured spacing values.

    MICROMETERS specifies physical micrometers per pixel. Physical scalar
    measurements require equal X and Y spacing and consistent calibration across
    their image sources; Z spacing may differ. RELATIVE specifies dimensionless
    coordinate ratios, including CellProfiler spacing normalized by Y. Relative
    spacing and legacy spacing metadata without recorded units do not provide
    physical scalar calibration. An empty values tuple leaves spacing unspecified.
    PIXELS explicitly measures source-pixel coordinates; it does not establish
    physical calibration or authorize physical coordinate exports.
    """

    def __post_init__(self) -> None:
        normalized = tuple(float(value) for value in self.values_zyx)
        if any(not isfinite(value) or value <= 0 for value in normalized):
            raise ValueError("SourceVoxelSpacing values must be finite and positive.")
        if len(normalized) not in (0, 2, 3):
            raise ValueError(
                "SourceVoxelSpacing requires 2-D or 3-D spacing, got "
                f"{len(normalized)} values."
            )
        object.__setattr__(self, "values_zyx", normalized)

    @classmethod
    def coerce(
        cls, value: SourceVoxelSpacing | Sequence[float]
    ) -> SourceVoxelSpacing:
        """Retain nominal spacing or validate authored coordinate values."""
        return value if isinstance(value, cls) else cls(tuple(value))

    @classmethod
    def unit_pixels(cls, ndim: int = 2) -> SourceVoxelSpacing:
        """Return unit pixel spacing for ``ndim`` spatial axes."""
        return cls((1.0,) * ndim, unit=SourceVoxelSpacingUnit.PIXELS)

    @property
    def has_values(self) -> bool:
        return bool(self.values_zyx)

    @classmethod
    def from_source_metadata(
        cls,
        metadata: SourceMetadataMapping | None,
    ) -> SourceVoxelSpacing:
        if metadata is not None:
            present_metadata = metadata
            value = present_metadata.get(SOURCE_VOXEL_SPACING_FIELD)
            if value is None:
                return cls()
            if isinstance(value, Mapping):
                values = tuple(
                    float(value[axis])
                    for axis in ("z", "y", "x")
                    if axis in value and value[axis] is not None
                )
            else:
                values = tuple(
                    float(part) for part in str(value).split(",") if part.strip()
                )
            unit = SourceVoxelSpacingUnit(
                present_metadata.get(
                    SOURCE_VOXEL_SPACING_UNIT_FIELD,
                    SourceVoxelSpacingUnit.RELATIVE.value,
                )
            )
            return cls(values, unit=unit)
        return cls()

    @property
    def isotropic_xy_spacing(self) -> float | None:
        if not self.has_values:
            return None
        y, x = self.values_zyx[-2:]
        return x if x == y else None

    @classmethod
    def common_physical_pixel_size(
        cls, spacings: Iterable[SourceVoxelSpacing]
    ) -> float | None:
        """Project a uniformly calibrated source set; Z need not equal X/Y."""
        values = tuple(
            spacing.unit.physical_pixel_size(spacing) for spacing in spacings
        )
        unique = set(values)
        return values[0] if len(unique) == 1 and None not in unique else None

    @classmethod
    def common(cls, spacings: Iterable[SourceVoxelSpacing]) -> SourceVoxelSpacing:
        """Return a shared declared frame; absent/conflicting sources imply none.

        Numeric metadata compatibility values never establish a source frame.
        Individual payload declarations remain authoritative when frames differ.
        """

        spacing = CommonRuntimeValue.from_values(spacings).single
        return cls() if spacing is None else spacing

    @classmethod
    def metadata_pixel_size(cls, spacings: Iterable[SourceVoxelSpacing]) -> float:
        """Numeric legacy metadata view; physical artifacts validate coordinates.

        The existing uncalibrated compatibility value remains 1.0 where no
        uniform physical scalar exists. It does not establish micrometer units.
        """
        value = cls.common_physical_pixel_size(spacings)
        return 1.0 if value is None else value

    @classmethod
    def require_physical_pixel_size(
        cls, spacings: Iterable[SourceVoxelSpacing]
    ) -> float:
        value = cls.common_physical_pixel_size(spacings)
        if value is None:
            raise ValueError(
                "Physical scalar pixel size requires micrometer calibration, "
                "isotropic X/Y spacing, and agreement across every source. "
                "Relative coordinates and mixed or conflicting calibrations "
                "cannot provide this artifact."
            )
        return value

    def require_physical_coordinates(self) -> tuple[float, ...]:
        """Admit physical exports without treating pixel or relative units as micrometers."""
        coordinates = self.unit.physical_coordinates(self)
        if not coordinates:
            raise ValueError(
                "Physical coordinate export requires explicit micrometer spacing; "
                "pixel and relative analysis coordinates cannot provide it."
            )
        return coordinates

    def as_source_metadata_value(self) -> str:
        return ",".join(f"{value:.17g}" for value in self.values_zyx)

    def merge_into(
        self,
        target: dict[str, SourceMetadataValue],
        *,
        path: str,
    ) -> None:
        if not self.has_values:
            return
        existing = SourceVoxelSpacing.from_source_metadata(target)
        if existing.has_values and existing != self:
            raise RuntimeError(
                f"Conflicting source voxel spacing while parsing source candidate "
                f"{path!r}: {existing.values_zyx!r} != {self.values_zyx!r}."
            )
        target[SOURCE_VOXEL_SPACING_FIELD] = self.as_source_metadata_value()
        target[SOURCE_VOXEL_SPACING_UNIT_FIELD] = self.unit.value

    def with_missing_from(
        self,
        fallback: SourceVoxelSpacing,
    ) -> SourceVoxelSpacing:
        if self.has_values:
            return self
        return fallback

    def spacing_for_ndim(self, ndim: int) -> tuple[float, ...]:
        if ndim <= 0:
            raise ValueError("SourceVoxelSpacing ndim must be positive.")
        if not self.has_values:
            return (1.0,) * ndim
        if ndim > len(self.values_zyx):
            raise ValueError(
                f"Cannot project {len(self.values_zyx)}-D source voxel spacing "
                f"onto {ndim}-D data."
            )
        return self.values_zyx[-ndim:]

    def layer_coordinate_kwargs(
        self, axis_labels: Sequence[str]
    ) -> dict[str, tuple[float, ...] | tuple[str, ...]]:
        """Project source calibration onto semantic layer axes and payload bands."""
        labels = tuple(axis_labels)
        if (
            len(labels) < 2
            or labels[-2:] != ("y", "x")
            or len(set(labels)) != len(labels)
        ):
            raise ValueError(
                "Source calibration requires unique semantic axes ending in Y/X."
            )
        scale = [1.0] * len(labels)
        units = ["dimensionless"] * len(labels)
        scale[-2:] = self.spacing_for_ndim(2)
        units[-2:] = (self.native_coordinate_unit,) * 2
        stack_labels = tuple(
            axis.name
            for axis in AxisFamily.active().with_role(StackAxis)
            if axis.name in labels
        )
        if len(self.values_zyx) == 3 and stack_labels:
            z_axis = labels.index(stack_labels[0])
            scale[z_axis] = self.spacing_for_ndim(3)[0]
            units[z_axis] = self.native_coordinate_unit
        return {"scale": tuple(scale), "units": tuple(units)}

    @property
    def native_coordinate_unit(self) -> str:
        """Unknown calibration is pixels, never an inferred physical unit."""
        return self.unit.native_unit if self.has_values else "pixel"


@dataclass(kw_only=True)
class SourceVoxelSpacingFields:
    """Source-image voxel spacing carried by runtime payload metadata."""

    source_voxel_spacing: SourceVoxelSpacing = field(
        default_factory=SourceVoxelSpacing,
        metadata={ViewerWireField.IMAGE_METADATA: True},
    )

    def normalize_source_voxel_spacing_fields(self) -> None:
        self.source_voxel_spacing = SourceVoxelSpacing.coerce(self.source_voxel_spacing)


@lru_cache(maxsize=4096)
def source_metadata_field_identity(field: str) -> str:
    """Return the canonical semantic identity of one source metadata field."""

    normalized = "".join(
        character for character in field.lower() if character.isalnum()
    )
    return (
        normalized.removeprefix("metadata")
        if normalized.startswith("metadata")
        else normalized
    )


def source_metadata_component(field: str) -> type[Axis] | None:
    """Return the declared axis that owns a source metadata field."""
    return _axis_for_metadata_field(AxisFamily.active(), field)


@lru_cache(maxsize=1024)
def _axis_for_metadata_field(
    family: type[AxisFamily], field: str
) -> type[Axis] | None:
    normalized = source_metadata_field_identity(field)
    owners = tuple(
        axis
        for axis in family.axes
        if any(
            normalized == source_metadata_field_identity(alias)
            for alias in axis.metadata_aliases
        )
    )
    if len(owners) > 1:
        raise RuntimeError(
            f"Source metadata field {field!r} has multiple axis owners: {owners!r}."
        )
    return owners[0] if owners else None


class SourceAxisProjection:
    """Project source metadata onto declared axes through their declarations.

    Each axis declares the metadata aliases that carry it, how it reads them
    (:meth:`Axis.metadata_value`) and its fallback; this class only supplies
    the metadata lookup.
    """

    @staticmethod
    def lookup(metadata: SourceMetadataMapping) -> Callable[[str], str | None]:
        """Alias lookup over one metadata record's scalar fields."""
        scalar_items = SourceMetadataFields.scalar_items(metadata)

        def find(alias: str) -> str | None:
            alias_identity = source_metadata_field_identity(alias)
            for field_name, value in scalar_items:
                if (
                    value is not None
                    and source_metadata_field_identity(field_name) == alias_identity
                ):
                    return str(value)
            return None

        return find

    @classmethod
    def metadata_value(
        cls, axis: type[Axis], metadata: SourceMetadataMapping
    ) -> str | None:
        return axis.metadata_value(cls.lookup(metadata))

    @classmethod
    def project(
        cls,
        axis: type[Axis],
        metadata: SourceMetadataMapping,
        image_set_index: int,
    ) -> str:
        """One value for ``axis``: from metadata, else from its fallback."""
        value = cls.metadata_value(axis, metadata)
        if value:
            return value
        return axis.metadata_fallback.value(
            image_set_index=image_set_index,
            has_value=lambda other: SourceMetadataFields.component_value(
                metadata, other
            )
            is not None,
        )

    @classmethod
    def project_bound(
        cls,
        axis: type[Axis],
        *,
        set_metadata: SourceMetadataMapping,
        set_index: int,
        candidate_metadata: SourceMetadataMapping,
        candidate_index: int,
    ) -> str:
        """Project one axis of a bound source set.

        Each bound candidate is one colour; colour axes read the candidate and
        every other axis reads the shared source set.
        """

        if axis.has_role(ColourAxis):
            return cls.project(axis, candidate_metadata, candidate_index)
        return cls.project(axis, set_metadata, set_index)
