"""Durable and resolved source-metadata record carriers."""

from __future__ import annotations

from abc import abstractmethod
from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass, field
from types import MappingProxyType
from typing import ClassVar, NoReturn, Self

from openhcs.core.axes.axis_declarations import Axis, AxisFamily
from openhcs.core.source.source_metadata import (
    DECLARED_SOURCE_METADATA_FIELD,
    SOURCE_FILTER_PATHS_METADATA_FIELD,
    DeclaredSourceMetadata,
    SourceFilterPathMetadata,
    SourceMetadataFields,
    SourceMetadataMapping,
    SourceMetadataNonNullScalar,
    SourceMetadataValue,
    _MetadataViewT,
    source_metadata_scalar,
)
from openhcs.core.source.source_metadata_filters import MetadataExtractionRule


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
