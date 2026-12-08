"""Canonical runtime equivalence identity keys."""

from __future__ import annotations

from collections import Counter
from collections.abc import Iterable
from dataclasses import dataclass, field

from openhcs.core.measurements.measurement_dialect import MeasurementDialect
from openhcs.core.payload.runtime_identifier import (
    normalize_runtime_identifier,
    normalize_runtime_source_name,
    runtime_source_name_tokens,
)
from openhcs.core.measurements.measurement_declarations import MeasurementStatistic
from openhcs.core.measurements.runtime_measurements import MeasurementScope
from openhcs.core.equivalence.policy import RuntimeEquivalencePolicy


@dataclass(frozen=True)
class RuntimeMeasurementSubjectKey:
    """Canonical measured subject for semantic measurement comparison."""

    scope: MeasurementScope
    name: str | None = None
    _hash_value: int = field(init=False, repr=False, compare=False)

    def __post_init__(self) -> None:
        scope = MeasurementScope(self.scope)
        name = (
            normalize_runtime_identifier(self.name) if self.name is not None else None
        )
        if name == "":
            raise ValueError("RuntimeMeasurementSubjectKey.name cannot be empty.")
        object.__setattr__(self, "scope", scope)
        object.__setattr__(self, "name", name)
        object.__setattr__(self, "_hash_value", hash((scope, name)))

    def __hash__(self) -> int:
        return self._hash_value

    @classmethod
    def from_subject(
        cls, subject: MeasurementSubject
    ) -> RuntimeMeasurementSubjectKey:
        """Build a comparison subject key from typed runtime semantics."""
        return cls(scope=subject.scope, name=subject.name)

    @classmethod
    def from_table_subject(
        cls,
        subject: MeasurementSubject,
    ) -> RuntimeMeasurementSubjectKey:
        """Build the measured table subject, keeping image sources as qualifiers."""
        subject_key = cls.from_subject(subject)
        return cls(
            subject_key.scope,
            subject_key.scope.table_subject_name(subject_key.name),
        )

    @property
    def sort_key(self) -> tuple[str, str]:
        return (self.scope.value, self.name or "")

    def to_cache_payload(self) -> tuple[str, str | None]:
        """Return a pickle/JSON-stable semantic cache payload."""
        return (self.scope.value, self.name)

    @classmethod
    def from_cache_payload(cls, payload: object) -> RuntimeMeasurementSubjectKey:
        """Rebuild a measurement subject from a semantic cache payload."""
        scope, name = payload  # type: ignore[misc]
        return cls(MeasurementScope(str(scope)), None if name is None else str(name))

    def bind_row_source_identity(
        self,
        source_name: str | None,
    ) -> RuntimeMeasurementSourceQualification:
        """Bind row source identity to this subject before feature-key encoding."""
        return RuntimeMeasurementSourceQualification(self, source_name)

    def for_subject_strip_subject_suffix_feature_name(self, feature_name: str) -> str:
        """Handle subject presence for _strip_subject_suffix_feature_name."""
        if self.name is None:
            return feature_name
        subject_parts = tuple((part for part in self.name.split('_') if part))
        feature_parts = tuple((part for part in feature_name.split('_') if part))
        if subject_parts and len(feature_parts) > len(subject_parts) and (feature_parts[-len(subject_parts):] == subject_parts):
            return '_'.join(feature_parts[:-len(subject_parts)])
        return feature_name


@dataclass(frozen=True)
class RuntimeMeasurementSourceQualification:
    """Resolved relationship between a measurement subject and row source identity."""

    subject: RuntimeMeasurementSubjectKey
    row_source_name: str | None = None

    def __post_init__(self) -> None:
        object.__setattr__(
            self,
            "row_source_name",
            None
            if self.row_source_name is None
            else normalize_runtime_source_name(self.row_source_name),
        )

    @property
    def feature_source_name(self) -> str | None:
        """Return the source qualifier still available to the feature identity."""
        return self.subject.scope.normalize_row_source_name(
            self.row_source_name,
            self.subject.name,
            MeasurementDialect.unqualified_sample_names(),
        )


@dataclass(frozen=True)
class RuntimeMeasurementSourcePair:
    """Ordered pair of source-image identities encoded by measurement dialects."""

    first: str
    second: str

    def __post_init__(self) -> None:
        first = normalize_runtime_source_name(self.first)
        second = normalize_runtime_source_name(self.second)
        if first is None or second is None:
            raise ValueError("RuntimeMeasurementSourcePair sources cannot be empty.")
        object.__setattr__(self, "first", first)
        object.__setattr__(self, "second", second)

    @classmethod
    def from_source_name(
        cls,
        source_name: str | None = None,
    ) -> RuntimeMeasurementSourcePair | None:
        """Decode the canonical ordered source-pair identity."""
        if source_name is None:
            return None
        normalized = normalize_runtime_source_name(source_name)
        if normalized is None:
            return None
        direct_parts = tuple(part for part in normalized.split("__") if part)
        if len(direct_parts) == 2:
            return cls(direct_parts[0], direct_parts[1])
        return None

    @property
    def source_name(self) -> str:
        """Return the ordered source-pair identity."""
        return self.source_pair_name(self.first, self.second)

    @property
    def reversed_source_name(self) -> str:
        """Return the reversed ordered source-pair identity."""
        return self.source_pair_name(self.second, self.first)

    @staticmethod
    def source_pair_name(first: str, second: str) -> str:
        """Return the ordered source-pair table identity."""
        return f"{first}__{second}"

    @property
    def source_token_counter(self) -> Counter[str]:
        """Return order-insensitive tokens for pair companion matching."""
        return Counter(runtime_source_name_tokens(self.source_name))


@dataclass(frozen=True)
class RuntimeMeasurementFeatureKey:
    """Canonical measured feature on one semantic subject."""

    subject: RuntimeMeasurementSubjectKey
    feature_name: str
    statistic: str = "value"
    source_name: str | None = None
    _hash_value: int = field(init=False, repr=False, compare=False)

    def __post_init__(self) -> None:
        feature_name = self.feature_name.strip()
        if not feature_name:
            raise ValueError(
                "RuntimeMeasurementFeatureKey.feature_name cannot be empty."
            )
        statistic = normalize_runtime_identifier(self.statistic)
        if not statistic:
            raise ValueError("RuntimeMeasurementFeatureKey.statistic cannot be empty.")
        source_name = (
            normalize_runtime_source_name(self.source_name)
            if self.source_name is not None
            else None
        )
        if source_name == "":
            raise ValueError(
                "RuntimeMeasurementFeatureKey.source_name cannot be empty."
            )
        object.__setattr__(self, "feature_name", feature_name)
        object.__setattr__(self, "statistic", statistic)
        object.__setattr__(self, "source_name", source_name)
        object.__setattr__(
            self,
            "_hash_value",
            hash((self.subject, feature_name, statistic, source_name)),
        )

    def matches_unqualified_subject_value(
        self,
        expected_subject: RuntimeMeasurementSubjectKey,
        *,
        statistic_owner: object,
    ) -> bool:
        """Whether this key targets ``expected_subject`` with no source qualifier and a value statistic."""
        return (
            self.subject == expected_subject
            and self.source_name is None
            and statistic_owner.is_value_label(self.statistic)
        )

    def __hash__(self) -> int:
        return self._hash_value

    @classmethod
    def from_source_qualified_feature(
        cls,
        subject: RuntimeMeasurementSubjectKey,
        feature_name: str,
        source_name: str | None,
        measurement_dialect: MeasurementDialect,
        statistic: str = "value",
        qualifiers: tuple[str, ...] = (),
    ) -> RuntimeMeasurementFeatureKey:
        """Build a key through the dialect's declared source-name encoding."""
        source_qualified_feature = measurement_dialect.encode_source_qualified_feature(
            feature_name,
            subject.scope,
            source_name=source_name,
            qualifiers=qualifiers,
        )
        resolved_subject = subject
        resolved_source = source_qualified_feature.source_name
        if resolved_source is not None:
            resolved_subject, resolved_source = subject.scope.bind_source_subject(
                subject,
                resolved_source,
                lambda name: RuntimeMeasurementSubjectKey(MeasurementScope.SAMPLE, name),
            )
        return cls(
            resolved_subject,
            source_qualified_feature.feature_name,
            statistic,
            resolved_source,
        )

    @classmethod
    def from_subject_feature(
        cls,
        subject: RuntimeMeasurementSubjectKey,
        feature_name: str,
        statistic: str = MeasurementStatistic.VALUE.value,
        source_name: str | None = None,
    ) -> RuntimeMeasurementFeatureKey:
        """Build a key, folding image source identity into the image subject."""
        resolved_subject = subject
        resolved_source = source_name
        if resolved_source is not None:
            resolved_subject, resolved_source = subject.scope.bind_source_subject(
                subject,
                resolved_source,
                lambda name: RuntimeMeasurementSubjectKey(MeasurementScope.SAMPLE, name),
            )
        return cls(resolved_subject, feature_name, statistic, resolved_source)

    @property
    def sort_key(self) -> tuple[tuple[str, str], str, str, str]:
        return (
            self.subject.sort_key,
            self.statistic,
            self.feature_name,
            self.source_name or "",
        )

    def source_qualified_feature_family(
        self,
        measurement_dialect: MeasurementDialect,
        feature_families: Iterable[str],
    ) -> RuntimeMeasurementSourceQualifiedFeature | None:
        """Bind this key to a source-qualified semantic feature family."""
        return measurement_dialect.source_qualified_feature_family(
            self.feature_name,
            self.subject.scope,
            feature_families,
            source_name=self.source_name,
        )

    def belongs_to_source_qualified_feature_family(
        self,
        measurement_dialect: MeasurementDialect,
        feature_families: Iterable[str],
    ) -> bool:
        """Return whether this key belongs to a source-qualified family."""
        return (
            self.source_qualified_feature_family(
                measurement_dialect,
                feature_families,
            )
            is not None
        )

    def source_qualified_feature_source_name(
        self,
        measurement_dialect: MeasurementDialect,
        feature_families: Iterable[str],
    ) -> str | None:
        """Return source identity encoded in this key for declared families."""
        feature_family = self.source_qualified_feature_family(
            measurement_dialect,
            feature_families,
        )
        if feature_family is not None and feature_family.has_source_name():
            return feature_family.source_name
        if self.source_name is not None:
            return self.source_name
        return self.subject.scope.fallback_source_name(self.subject.name)

    def source_pair(
        self,
        measurement_dialect: MeasurementDialect,
        feature_families: Iterable[str],
    ) -> RuntimeMeasurementSourcePair | None:
        """Return the ordered source-pair identity carried by this key."""
        return RuntimeMeasurementSourcePair.from_source_name(
            self.source_qualified_feature_source_name(
                measurement_dialect,
                feature_families,
            ),
        )

    def source_token_counter(
        self,
        measurement_dialect: MeasurementDialect,
        feature_families: Iterable[str],
    ) -> Counter[str] | None:
        """Return order-insensitive source tokens carried by this feature key."""
        source_name = self.source_qualified_feature_source_name(
            measurement_dialect,
            feature_families,
        )
        if source_name is None:
            return None
        tokens = runtime_source_name_tokens(source_name)
        if len(tokens) < 2:
            return None
        return Counter(tokens)

    def source_pair_feature_key(
        self,
        source_name: str,
        measurement_dialect: MeasurementDialect,
        feature_families: Iterable[str],
    ) -> RuntimeMeasurementFeatureKey:
        """Return this semantic feature encoded for ``source_name``."""
        feature_family = self.source_qualified_feature_family(
            measurement_dialect,
            feature_families,
        )
        return type(self).from_source_qualified_feature(
            self.subject,
            (
                self.feature_name
                if feature_family is None
                else feature_family.feature_name
            ),
            source_name,
            measurement_dialect,
            self.statistic,
        )

    def reversed_source_pair_feature_key(
        self,
        measurement_dialect: MeasurementDialect,
        feature_families: Iterable[str],
    ) -> RuntimeMeasurementFeatureKey | None:
        """Return this feature key with source-pair orientation reversed."""
        pair = self.source_pair(
            measurement_dialect,
            feature_families,
        )
        if pair is None:
            return None
        return self.source_pair_feature_key(
            pair.reversed_source_name,
            measurement_dialect,
            feature_families,
        )

    def to_cache_payload(
        self,
    ) -> tuple[tuple[str, str | None], str, str, str | None]:
        """Return a pickle/JSON-stable semantic cache payload."""
        return (
            self.subject.to_cache_payload(),
            self.feature_name,
            self.statistic,
            self.source_name,
        )

    @classmethod
    def from_cache_payload(cls, payload: object) -> RuntimeMeasurementFeatureKey:
        """Rebuild a measurement feature key from a semantic cache payload."""
        subject, feature_name, statistic, source_name = payload  # type: ignore[misc]
        return cls(
            RuntimeMeasurementSubjectKey.from_cache_payload(subject),
            str(feature_name),
            str(statistic),
            None if source_name is None else str(source_name),
        )

    def for_key_matches(self):
        """Handle key presence for MarkerRuntimeMeasurementFeatureSemanticProfile.matches."""
        if self.source_name is not None:
            return False
        return None


@dataclass(frozen=True)
class RuntimeMeasurementFeatureKeySourceContext:
    """Source context for deriving a runtime measurement feature key."""

    field_name: str
    subject: RuntimeMeasurementSubjectKey
    policy: RuntimeEquivalencePolicy
    qualifiers: tuple[str, ...]
    source_name: str | None
    known_source_names: tuple[str, ...]
