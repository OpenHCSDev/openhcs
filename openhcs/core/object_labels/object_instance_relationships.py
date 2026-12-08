"""Object instance key, relationship, and label-domain models."""

from __future__ import annotations

from collections.abc import Iterable, Mapping
from dataclasses import dataclass
from typing import Any, Self

from openhcs.core.measurements.runtime_measurements import MeasurementRowAxisField


@dataclass(frozen=True)
class ObjectInstanceKey:
    """Typed identity for one object label inside an optional measurement plane."""

    object_id: int
    slice_index: int | None = None

    def __post_init__(self) -> None:
        object_id = int(self.object_id)
        if object_id <= 0:
            raise ValueError("ObjectInstanceKey.object_id must be positive.")
        slice_index = None if self.slice_index is None else int(self.slice_index)
        if slice_index is not None and slice_index < 0:
            raise ValueError("ObjectInstanceKey.slice_index cannot be negative.")
        object.__setattr__(self, "object_id", object_id)
        object.__setattr__(self, "slice_index", slice_index)

    def required_slice_index(self) -> int:
        """Admit this object identity for a comparison requiring an explicit plane."""
        if self.slice_index is None:
            raise ValueError("Object instance requires an explicit image or slice identity.")
        return self.slice_index

    @classmethod
    def from_measurement_row(
        cls,
        row: Mapping[str, Any],
        object_id: int,
        *,
        slice_index_field: MeasurementRowAxisField = MeasurementRowAxisField.SLICE_INDEX,
    ) -> ObjectInstanceKey:
        """Build object identity from the row's runtime slice axis."""
        raw_slice_index = row.get(slice_index_field.value)
        if raw_slice_index is not None and str(raw_slice_index).strip() != "":
            return cls(object_id, slice_index=int(raw_slice_index))
        return cls(object_id)

    @property
    def sort_key(self) -> tuple[bool, int, int]:
        """Deterministic sort key placing indexed planes before unindexed objects."""
        return (self.slice_index is None, self.slice_index or -1, self.object_id)

    def slice_index_tuple(self) -> tuple[int, ...]:
        """Return this key's populated slice index as a 0- or 1-element tuple."""
        return () if self.slice_index is None else (self.slice_index,)

    @classmethod
    def slice_indexes_of(cls, keys: Iterable[ObjectInstanceKey]) -> tuple[int, ...]:
        """Return distinct populated slice indexes across object keys, in order."""
        return tuple(
            dict.fromkeys(
                slice_index
                for key in keys
                for slice_index in key.slice_index_tuple()
            )
        )

    @classmethod
    def domain(
        cls, object_ids: Iterable[int], *, slice_index: int | None = None
    ) -> tuple[ObjectInstanceKey, ...]:
        """Return typed object identities for one optional measurement plane."""
        return tuple(
            (cls(object_id, slice_index=slice_index) for object_id in object_ids)
        )


@dataclass(frozen=True)
class ObjectInstanceRelationship:
    """Parent-child relationships keyed by typed object instance identity."""

    source_keys: tuple[ObjectInstanceKey, ...]
    target_keys: tuple[ObjectInstanceKey, ...]
    slice_count: int | None = None

    @classmethod
    def from_id_columns(
        cls,
        source_ids: Iterable[int],
        target_ids: Iterable[int],
        *,
        slice_indices: Iterable[int] = (),
        slice_count: int | None = None,
    ) -> ObjectInstanceRelationship:
        """Build typed relationship identity from id columns plus optional slices."""
        source_id_tuple = tuple((int(value) for value in source_ids))
        target_id_tuple = tuple((int(value) for value in target_ids))
        if len(source_id_tuple) != len(target_id_tuple):
            raise ValueError(
                f"ObjectInstanceRelationship source_ids and target_ids must have equal length, got {len(source_id_tuple)} and {len(target_id_tuple)}."
            )
        slice_index_tuple = tuple((int(value) for value in slice_indices))
        if slice_index_tuple and len(slice_index_tuple) != len(source_id_tuple):
            raise ValueError(
                f"ObjectInstanceRelationship slice_indices must be empty or match id columns, got {len(slice_index_tuple)} for {len(source_id_tuple)}."
            )
        resolved_slice_count = None if slice_count is None else int(slice_count)
        if resolved_slice_count is not None and resolved_slice_count < 0:
            raise ValueError(
                "ObjectInstanceRelationship.slice_count cannot be negative."
            )
        source_keys: list[ObjectInstanceKey] = []
        target_keys: list[ObjectInstanceKey] = []
        for index, (source_id, target_id) in enumerate(
            zip(source_id_tuple, target_id_tuple, strict=True)
        ):
            slice_index = slice_index_tuple[index] if slice_index_tuple else None
            if source_id > 0 and target_id > 0:
                source_keys.append(ObjectInstanceKey(source_id, slice_index))
                target_keys.append(ObjectInstanceKey(target_id, slice_index))
        return cls(
            source_keys=tuple(source_keys),
            target_keys=tuple(target_keys),
            slice_count=resolved_slice_count,
        )

    def source_domain(
        self, object_count: int = 0, *, declared_keys: Iterable[ObjectInstanceKey] = ()
    ) -> tuple[ObjectInstanceKey, ...]:
        """Return all source identities represented by this relationship domain."""
        return self._domain(
            self.source_keys,
            object_count=object_count,
            slice_count=self.slice_count or 0,
            declared_keys=declared_keys,
        )

    def target_domain(
        self, object_count: int = 0, *, declared_keys: Iterable[ObjectInstanceKey] = ()
    ) -> tuple[ObjectInstanceKey, ...]:
        """Return all target identities represented by this relationship domain."""
        return self._domain(
            self.target_keys,
            object_count=object_count,
            slice_count=self.slice_count or 0,
            declared_keys=declared_keys,
        )

    def child_keys_by_parent(
        self,
        *,
        source_object_count: int = 0,
        declared_source_keys: Iterable[ObjectInstanceKey] = (),
    ) -> dict[ObjectInstanceKey, tuple[ObjectInstanceKey, ...]]:
        """Return target identities grouped by source identity."""
        children: dict[ObjectInstanceKey, list[ObjectInstanceKey]] = {
            source_key: []
            for source_key in self.source_domain(
                source_object_count, declared_keys=declared_source_keys
            )
        }
        for source_key, target_key in zip(
            self.source_keys, self.target_keys, strict=True
        ):
            children.setdefault(source_key, []).append(target_key)
        return {
            source_key: tuple(sorted(child_keys, key=lambda key: key.sort_key))
            for source_key, child_keys in sorted(
                children.items(),
                key=lambda item: item[0].sort_key,
            )
        }

    def reverse_endpoints(self) -> Self:
        """Transpose the same directed instance pairs without losing their axes."""
        return type(self)(self.target_keys, self.source_keys, self.slice_count)

    def parent_key_by_child(self) -> dict[ObjectInstanceKey, ObjectInstanceKey]:
        """Return source identity for each target identity."""
        return dict(zip(self.target_keys, self.source_keys, strict=True))

    @staticmethod
    def _domain(
        keys: tuple[ObjectInstanceKey, ...],
        *,
        object_count: int,
        slice_count: int,
        declared_keys: Iterable[ObjectInstanceKey],
    ) -> tuple[ObjectInstanceKey, ...]:
        declared_key_tuple = tuple(declared_keys)
        if declared_key_tuple:
            merged = {key: None for key in declared_key_tuple}
            merged.update({key: None for key in keys})
            return tuple(sorted(merged, key=lambda key: key.sort_key))
        if object_count <= 0 and keys:
            return tuple(sorted(dict.fromkeys(keys), key=lambda key: key.sort_key))
        max_object_id = max((key.object_id for key in keys), default=0)
        max_object_id = max(max_object_id, int(object_count))
        if max_object_id <= 0:
            return ()
        slice_indexes = (
            tuple(range(slice_count)) if slice_count > 1 else ()
        ) or ObjectInstanceKey.slice_indexes_of(keys)
        if not slice_indexes:
            return ObjectInstanceKey.domain(range(1, max_object_id + 1))
        return tuple(
            (
                key
                for slice_index in slice_indexes
                for key in ObjectInstanceKey.domain(
                    range(1, max_object_id + 1), slice_index=slice_index
                )
            )
        )


@dataclass(frozen=True)
class ObjectLabelInstanceDomains:
    """Typed object-instance domains keyed by object-label artifact name."""

    domains_by_name: Mapping[str, tuple[ObjectInstanceKey, ...]]

    @classmethod
    def from_named_plane_domains(
        cls, named_plane_domains: Iterable[tuple[str, tuple[tuple[int, ...], ...]]]
    ) -> ObjectLabelInstanceDomains:
        """Build domains from per-plane object-id domains."""
        domains: dict[str, dict[ObjectInstanceKey, None]] = {}
        for object_name, plane_domains in named_plane_domains:
            slice_indexes = (
                (None,) if len(plane_domains) <= 1 else tuple(range(len(plane_domains)))
            )
            domain = domains.setdefault(str(object_name), {})
            for slice_index, object_ids in zip(
                slice_indexes, plane_domains, strict=True
            ):
                for object_id in object_ids:
                    domain[ObjectInstanceKey(object_id, slice_index=slice_index)] = None
        return cls(
            {
                object_name: cls._ordered_keys(domain)
                for object_name, domain in domains.items()
            }
        )

    def for_name(self, object_name: str) -> tuple[ObjectInstanceKey, ...]:
        """Return the typed object-instance domain for one object-label name."""
        return self.domains_by_name.get(object_name, ())

    @staticmethod
    def _ordered_keys(
        keys: Mapping[ObjectInstanceKey, None],
    ) -> tuple[ObjectInstanceKey, ...]:
        return tuple(sorted(keys, key=lambda key: key.sort_key))
