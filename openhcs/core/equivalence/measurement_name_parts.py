from __future__ import annotations

from dataclasses import dataclass
from functools import lru_cache

from openhcs.core.measurements.measurement_declarations import MeasurementStatistic
from openhcs.core.measurements.measurement_dialect import MeasurementDialect
from openhcs.core.payload.runtime_identifier import (
    normalize_runtime_identifier,
    normalize_runtime_source_name,
    runtime_source_name_tokens,
)

_RuntimeMeasurementNameParts = tuple[tuple[str, ...], tuple[str, ...]]


_RuntimeSourceTokenGroups = tuple[tuple[str, tuple[str, ...]], ...]


_MEASUREMENT_AGGREGATE_PREFIXES = frozenset({MeasurementStatistic.MEAN.value})


@dataclass(frozen=True)
class RuntimeMeasurementNamePartsProjection:
    """Dialect-aware semantic projection for runtime measurement feature parts."""

    parts: tuple[str, ...]
    dialect: MeasurementDialect
    known_source_names: tuple[str, ...] = ()

    @classmethod
    def from_feature_name(
        cls,
        feature_name: str,
        dialect: MeasurementDialect,
        *,
        known_source_names: tuple[str, ...] = (),
    ) -> RuntimeMeasurementNamePartsProjection:
        return cls(
            normalized_measurement_feature_name_parts(feature_name),
            dialect,
            known_source_names,
        )

    def category_prefix(self) -> tuple[str, ...]:
        """Return the longest dialect category prefix matched by these parts."""
        return _category_prefix_for_parts(
            self.parts,
            self.dialect,
        )

    def strip_category_prefix_for_core(self) -> RuntimeMeasurementNamePartsProjection:
        prefix = _core_strip_category_prefix_for_parts(
            self.parts,
            self.dialect,
        )
        if prefix:
            return RuntimeMeasurementNamePartsProjection(
                self.parts[len(prefix) :],
                self.dialect,
                self.known_source_names,
            )
        return self

    def should_strip_category_prefix(self, prefix: tuple[str, ...]) -> bool:
        return _should_strip_category_prefix(
            self.parts,
            prefix,
            self.dialect,
        )

    def source_qualifier_tokens(self) -> _RuntimeMeasurementNameParts:
        source_token_groups = _source_name_token_groups(self.known_source_names)
        stripped: list[str] = []
        source_names: list[str] = []
        index = 0
        while index < len(self.parts):
            matched_source_name = _matching_source_name_at(
                self.parts,
                index,
                source_token_groups,
            )
            if matched_source_name is not None:
                source_names.append(matched_source_name)
                index += len(matched_source_name.split("_"))
                continue
            if (
                index + 1 < len(self.parts)
                and self.parts[index] in self.dialect.source_qualifier_prefix_tokens
                and self.parts[index + 1] in self.dialect.source_qualifier_suffix_tokens
            ):
                source_names.append(f"{self.parts[index]}_{self.parts[index + 1]}")
                index += 2
                continue
            stripped.append(self.parts[index])
            index += 1
        return tuple(stripped), tuple(source_names)

    def semantic_core_parts(self) -> tuple[str, ...]:
        aliased = self.dialect.feature_part_aliases().get(self.parts)
        if aliased is not None:
            return aliased
        numbered_alias = _numbered_feature_parts_alias(self.parts, self.dialect)
        if numbered_alias is not None:
            return numbered_alias
        for prefix in self.dialect.scale_qualified_feature_prefixes():
            if (
                len(self.parts) == len(prefix) + 1
                and self.parts[: len(prefix)] == prefix
                and self.parts[-1].isdigit()
            ):
                return prefix
        if (
            len(self.parts) > 2
            and self.parts[:2] == ("threshold", "otsu")
            and all(
                part.isdigit() or part in self.dialect.threshold_qualifier_tokens
                for part in self.parts[2:]
            )
        ):
            return self.parts[:2]
        if len(self.parts) == 3 and self.parts[:2] == ("center", "mass"):
            return ("center", "mass", "intensity", self.parts[2])
        if (
            len(self.parts) == 2
            and self.parts[0] == "center"
            and self.parts[1] in {"x", "y", "z"}
        ):
            return ("center", self.parts[1])
        return self.parts

    def source_feature_name_and_source(self) -> tuple[str, str | None] | None:
        """Protect dialect-defined source feature phrases from source-name extraction."""
        for prefix in self.dialect.source_feature_prefixes():
            if self.parts[: len(prefix)] != prefix:
                continue
            source_parts = self.parts[len(prefix) :]
            source_name = "_".join(source_parts) if source_parts else None
            return "_".join(prefix), source_name
        return None


@dataclass(frozen=True)
class RuntimeAggregateFeatureIdentity:
    """Parsed aggregate measurement feature identity."""

    aggregate: str
    object_name_parts: tuple[str, ...]
    feature_parts: tuple[str, ...]

    @classmethod
    def from_parts(
        cls,
        parts: tuple[str, ...],
        dialect: MeasurementDialect,
    ) -> RuntimeAggregateFeatureIdentity | None:
        """Parse an aggregate feature using the runtime measurement dialect."""
        if len(parts) < 3 or parts[0] not in _MEASUREMENT_AGGREGATE_PREFIXES:
            return None
        object_name_parts, feature_parts = _aggregate_object_and_feature_parts(
            parts[1:],
            dialect,
        )
        if not object_name_parts or not feature_parts:
            return None
        return cls(
            aggregate=parts[0],
            object_name_parts=object_name_parts,
            feature_parts=feature_parts,
        )

    @classmethod
    def candidates_from_parts(
        cls,
        parts: tuple[str, ...],
    ) -> tuple[RuntimeAggregateFeatureIdentity, ...]:
        """Return all aggregate object/feature splits for family-owned suffixes."""
        if len(parts) < 3 or parts[0] not in _MEASUREMENT_AGGREGATE_PREFIXES:
            return ()
        return tuple(
            cls(
                aggregate=parts[0],
                object_name_parts=parts[1:feature_start_index],
                feature_parts=parts[feature_start_index:],
            )
            for feature_start_index in range(2, len(parts))
        )

    @property
    def object_name(self) -> str:
        return "_".join(self.object_name_parts)

    @property
    def feature_name(self) -> str:
        return "_".join(self.feature_parts)


def _measurement_qualifier_parts_only(parts: tuple[str, ...]) -> bool:
    return bool(parts) and all(part.isdigit() for part in parts)


@lru_cache(maxsize=65536)
def normalized_measurement_feature_name_parts(feature_name: str) -> tuple[str, ...]:
    """Return normalized runtime feature-name parts for semantic projection."""
    return tuple(
        part for part in normalize_runtime_identifier(feature_name).split("_") if part
    )


def _numbered_feature_parts_alias(
    parts: tuple[str, ...],
    dialect: MeasurementDialect,
) -> tuple[str, ...] | None:
    if len(parts) != 2 or not parts[1].isdigit():
        return None
    prefix_alias = dialect.numbered_feature_prefix_aliases().get(parts[0])
    if prefix_alias is None:
        return None
    return (*prefix_alias, str(int(parts[1])))


@lru_cache(maxsize=1024)
def _source_name_token_groups(
    known_source_names: tuple[str, ...],
) -> _RuntimeSourceTokenGroups:
    groups = tuple(
        (normalized, runtime_source_name_tokens(normalized))
        for normalized in (
            normalize_runtime_source_name(source_name)
            for source_name in known_source_names
        )
        if normalized
    )
    return tuple(sorted(groups, key=lambda group: (-len(group[1]), group[0])))


def _matching_source_name_at(
    parts: tuple[str, ...],
    index: int,
    source_token_groups: _RuntimeSourceTokenGroups,
) -> str | None:
    for source_name, source_parts in source_token_groups:
        if parts[index : index + len(source_parts)] == source_parts:
            return source_name
    return None


def _aggregate_object_and_feature_parts(
    parts: tuple[str, ...],
    dialect: MeasurementDialect,
) -> _RuntimeMeasurementNameParts:
    for index in range(1, len(parts)):
        if _starts_aggregate_feature_parts(parts[index:], dialect):
            return parts[:index], parts[index:]
    return parts[:1], parts[1:]


def _starts_aggregate_feature_parts(
    parts: tuple[str, ...],
    dialect: MeasurementDialect,
) -> bool:
    return (
        _starts_with_measurement_category(parts, dialect)
        or parts in dialect.feature_part_aliases()
    )


def _starts_with_measurement_category(
    parts: tuple[str, ...],
    dialect: MeasurementDialect,
) -> bool:
    return bool(
        _category_prefix_for_parts(
            parts,
            dialect,
        )
    )


@lru_cache(maxsize=16384)
def _category_prefix_for_parts(
    parts: tuple[str, ...],
    dialect: MeasurementDialect,
) -> tuple[str, ...]:
    """Return the longest dialect-declared category prefix for ``parts``."""
    matches = tuple(
        prefix
        for prefix in dialect.category_prefixes()
        if len(parts) >= len(prefix) and parts[: len(prefix)] == prefix
    )
    if not matches:
        return ()
    return max(matches, key=len)


@lru_cache(maxsize=16384)
def _core_strip_category_prefix_for_parts(
    parts: tuple[str, ...],
    dialect: MeasurementDialect,
) -> tuple[str, ...]:
    """Return the longest category prefix stripped from core feature identity."""
    calculated_prefixes = frozenset(dialect.calculated_feature_prefixes())
    matching_prefixes = tuple(
        prefix
        for prefix in dialect.category_prefixes()
        if prefix not in calculated_prefixes
        and _should_strip_category_prefix(parts, prefix, dialect)
    )
    if not matching_prefixes:
        return ()
    return max(matching_prefixes, key=len)


def _should_strip_category_prefix(
    parts: tuple[str, ...],
    prefix: tuple[str, ...],
    dialect: MeasurementDialect,
) -> bool:
    if parts[: len(prefix)] != prefix or len(parts) <= len(prefix):
        return False
    suffix = parts[len(prefix) :]
    pair_correlation_feature_name = dialect.pair_correlation_feature_name()
    if pair_correlation_feature_name is not None and prefix == (
        pair_correlation_feature_name,
    ):
        return not _measurement_qualifier_parts_only(suffix)
    return True
