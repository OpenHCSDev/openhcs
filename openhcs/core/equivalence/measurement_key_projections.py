from __future__ import annotations

from collections.abc import Mapping
from dataclasses import dataclass
from functools import lru_cache
from types import MappingProxyType

from openhcs.core.equivalence.keys import (
    RuntimeMeasurementFeatureKey,
    RuntimeMeasurementFeatureKeySourceContext,
    RuntimeMeasurementSourcePair,
    RuntimeMeasurementSubjectKey,
)
from openhcs.core.equivalence.measurement_name_parts import (
    RuntimeAggregateFeatureIdentity,
    RuntimeMeasurementNamePartsProjection,
)
from openhcs.core.equivalence.policy import (
    RuntimeEquivalencePolicy,
    RuntimeMeasurementFeatureNameMode,
)
from openhcs.core.measurements.measurement_declarations import MeasurementStatistic
from openhcs.core.measurements.measurement_dialect import MeasurementDialect
from openhcs.core.measurements.runtime_measurements import (
    MeasurementScope,
    ObjectCoreMeasurementFeature,
)
from openhcs.core.payload.runtime_identifier import (
    normalize_runtime_identifier,
    normalize_runtime_source_name,
)


@dataclass(frozen=True)
class SemanticAggregatePrefixedFeatureProjection:
    """Projection of an aggregate-prefixed feature into semantic core form."""

    parts: tuple[str, ...]
    dialect: MeasurementDialect
    known_source_names: tuple[str, ...]

    def project(self) -> tuple[str, str | None] | None:
        aggregate_identity = RuntimeAggregateFeatureIdentity.from_parts(
            self.parts,
            self.dialect,
        )
        if aggregate_identity is None:
            return None
        projected_child = SemanticCoreFeatureAndSourceNameProjection(
            aggregate_identity.feature_name,
            self.dialect,
            self.known_source_names,
        ).project()
        return SemanticAggregateFeatureProjection(
            aggregate_identity,
            projected_child,
        ).feature_name_and_source()


@dataclass(frozen=True)
class SemanticAggregateFeatureProjection:
    """Resolved aggregate identity and projected child feature."""

    aggregate_identity: RuntimeAggregateFeatureIdentity
    projected_child: tuple[str, str | None]

    def feature_name_and_source(self) -> tuple[str, str | None] | None:
        feature_name, source_name = self.projected_child
        feature_name_parts = tuple(part for part in feature_name.split("_") if part)
        if not feature_name_parts:
            return None
        return (
            "_".join(
                (
                    self.aggregate_identity.aggregate,
                    *self.aggregate_identity.object_name_parts,
                    *feature_name_parts,
                )
            ),
            source_name,
        )


@dataclass(frozen=True)
class SemanticCoreFeatureAndSourceNameProjection:
    """Project a runtime feature name to its semantic core and source qualifier."""

    feature_name: str
    dialect: MeasurementDialect
    known_source_names: tuple[str, ...] = ()

    def project(self) -> tuple[str, str | None]:
        return semantic_core_feature_and_source_name_projection(
            self.feature_name,
            self.dialect,
            self.known_source_names,
        )

    def project_uncached(self) -> tuple[str, str | None]:
        parts_projection = RuntimeMeasurementNamePartsProjection.from_feature_name(
            self.feature_name,
            self.dialect,
            known_source_names=self.known_source_names,
        )
        aggregate_feature = SemanticAggregatePrefixedFeatureProjection(
            parts_projection.parts,
            self.dialect,
            self.known_source_names,
        ).project()
        if aggregate_feature is not None:
            return aggregate_feature
        parts_projection = parts_projection.strip_category_prefix_for_core()

        direct_alias = self.dialect.feature_part_aliases().get(
            parts_projection.parts
        )
        if direct_alias is not None:
            return "_".join(direct_alias), None

        source_feature = parts_projection.source_feature_name_and_source()
        if source_feature is not None:
            return source_feature

        parts, source_names = parts_projection.source_qualifier_tokens()
        core_parts = RuntimeMeasurementNamePartsProjection(
            parts,
            self.dialect,
            self.known_source_names,
        ).semantic_core_parts()
        source_name = "__".join(source_names) if source_names else None
        return "_".join(core_parts), source_name


@lru_cache(maxsize=65536)
def semantic_core_feature_and_source_name_projection(
    feature_name: str,
    dialect: MeasurementDialect,
    known_source_names: tuple[str, ...],
) -> tuple[str, str | None]:
    """Return cached semantic core/source projection for one dialect feature."""
    return SemanticCoreFeatureAndSourceNameProjection(
        feature_name,
        dialect,
        known_source_names,
    ).project_uncached()


@dataclass(frozen=True)
class RuntimeMeasurementFeatureNameProjection:
    """Canonical feature/source projection under runtime equivalence policy."""

    policy: RuntimeEquivalencePolicy
    source_name: str | None
    semantic_projection: SemanticCoreFeatureAndSourceNameProjection

    @classmethod
    def from_feature_name(
        cls,
        feature_name: str,
        policy: RuntimeEquivalencePolicy,
        source_name: str | None,
        known_source_names: tuple[str, ...],
    ) -> RuntimeMeasurementFeatureNameProjection:
        return cls(
            policy,
            source_name,
            SemanticCoreFeatureAndSourceNameProjection(
                normalize_runtime_identifier(feature_name),
                policy.measurement_dialect,
                known_source_names,
            ),
        )

    def project(self) -> tuple[str, str | None]:
        normalized = self.semantic_projection.feature_name
        normalized_source_name = (
            None
            if self.source_name is None
            else normalize_runtime_source_name(self.source_name)
        )
        if (
            self.policy.measurement_feature_name_mode
            is RuntimeMeasurementFeatureNameMode.FULL
        ):
            return normalized, normalized_source_name
        core_feature_name, field_source_name = self.semantic_projection.project()
        resolved_source_name = field_source_name or normalized_source_name
        if resolved_source_name is None:
            return core_feature_name, None
        return _directional_pair_feature_name_and_source(
            core_feature_name,
            resolved_source_name,
            self.policy.measurement_dialect,
        )


@dataclass(frozen=True)
class _MeasurementScopeAggregatePolicy:
    """Aggregate-feature parsing policy for one closed measurement scope."""

    scope: MeasurementScope
    accepts_aggregate_feature_key: bool


def _measurement_scope_aggregate_policy_by_scope(
    rows: tuple[_MeasurementScopeAggregatePolicy, ...],
) -> Mapping[MeasurementScope, _MeasurementScopeAggregatePolicy]:
    by_scope = {row.scope: row for row in rows}
    if set(by_scope) != set(MeasurementScope):
        missing = tuple(
            sorted(scope.value for scope in set(MeasurementScope) - set(by_scope))
        )
        extra = tuple(
            sorted(scope.value for scope in set(by_scope) - set(MeasurementScope))
        )
        raise ValueError(
            "Measurement scope aggregate policy must cover MeasurementScope "
            f"exactly: missing={missing!r}, extra={extra!r}."
        )
    return MappingProxyType(by_scope)


_MEASUREMENT_SCOPE_AGGREGATE_POLICY_BY_SCOPE = (
    _measurement_scope_aggregate_policy_by_scope(
        (
            _MeasurementScopeAggregatePolicy(MeasurementScope.ARTIFACT, False),
            _MeasurementScopeAggregatePolicy(MeasurementScope.SAMPLE, True),
            _MeasurementScopeAggregatePolicy(MeasurementScope.OBJECT, False),
            _MeasurementScopeAggregatePolicy(MeasurementScope.RELATIONSHIP, False),
            _MeasurementScopeAggregatePolicy(MeasurementScope.RUN, True),
        )
    )
)


@dataclass(frozen=True)
class RuntimeMeasurementFeatureKeyProjection:
    """Project a runtime measurement field into its semantic feature key."""

    context: RuntimeMeasurementFeatureKeySourceContext
    strip_subject_suffix: bool = True

    def key(self) -> RuntimeMeasurementFeatureKey | None:
        aggregate_key = self.aggregate_key()
        if aggregate_key is not None:
            return aggregate_key
        feature_name, feature_source_name = (
            RuntimeMeasurementFeatureNameProjection.from_feature_name(
                self.context.field_name,
                self.context.policy,
                self.context.source_name,
                self.context.known_source_names,
            ).project()
        )
        if self.context.qualifiers:
            qualified_feature_name, feature_source_name = (
                RuntimeMeasurementFeatureNameProjection.from_feature_name(
                    "_".join((feature_name, *self.context.qualifiers)),
                    self.context.policy,
                    feature_source_name,
                    self.context.known_source_names,
                ).project()
            )
            feature_name = qualified_feature_name
        if self.strip_subject_suffix:
            feature_name = _strip_subject_suffix_feature_name(
                feature_name,
                self.context.subject,
            )
        if not feature_name:
            return None
        return RuntimeMeasurementFeatureKey.from_source_qualified_feature(
            self.context.subject,
            feature_name,
            feature_source_name,
            self.context.policy.measurement_dialect,
            qualifiers=self.context.qualifiers,
        )

    def aggregate_key(self) -> RuntimeMeasurementFeatureKey | None:
        subject = self.context.subject
        scope_policy = _MEASUREMENT_SCOPE_AGGREGATE_POLICY_BY_SCOPE[subject.scope]
        if not scope_policy.accepts_aggregate_feature_key:
            return None
        parts = tuple(
            part
            for part in normalize_runtime_identifier(self.context.field_name).split("_")
            if part
        )
        if MeasurementStatistic.is_count_prefix(parts):
            return RuntimeMeasurementFeatureKey.from_subject_feature(
                RuntimeMeasurementSubjectKey(
                    MeasurementScope.OBJECT,
                    "_".join(parts[1:]),
                ),
                ObjectCoreMeasurementFeature.OBJECT_COUNT.value,
                MeasurementStatistic.COUNT.value,
            )
        aggregate_identity = RuntimeAggregateFeatureIdentity.from_parts(
            parts,
            self.context.policy.measurement_dialect,
        )
        if aggregate_identity is None:
            return None
        feature_name, source_name = (
            RuntimeMeasurementFeatureNameProjection.from_feature_name(
                aggregate_identity.feature_name,
                self.context.policy,
                None,
                self.context.known_source_names,
            ).project()
        )
        return RuntimeMeasurementFeatureKey.from_source_qualified_feature(
            RuntimeMeasurementSubjectKey(
                MeasurementScope.OBJECT,
                aggregate_identity.object_name,
            ),
            feature_name,
            source_name,
            self.context.policy.measurement_dialect,
            aggregate_identity.aggregate,
        )


def canonical_measurement_feature_name(
    feature_name: str,
    policy: RuntimeEquivalencePolicy,
) -> str:
    return RuntimeMeasurementFeatureNameProjection.from_feature_name(
        feature_name,
        policy,
        None,
        (),
    ).project()[0]


def _directional_pair_feature_name_and_source(
    feature_name: str,
    source_name: str,
    dialect: MeasurementDialect,
) -> tuple[str, str]:
    alias = dialect.directional_pair_feature_aliases().get(feature_name)
    if feature_name in dialect.undirected_pair_feature_names():
        return feature_name, _canonical_pair_source_name(source_name)
    if alias is None:
        return feature_name, source_name

    source_pair = RuntimeMeasurementSourcePair.from_source_name(source_name)
    if source_pair is None:
        return feature_name, source_name

    canonical_feature_name, direction_index = alias
    directed_source_name = (
        source_pair.reversed_source_name
        if direction_index == 2
        else source_pair.source_name
    )
    return canonical_feature_name, directed_source_name


def _canonical_pair_source_name(source_name: str) -> str:
    source_pair = RuntimeMeasurementSourcePair.from_source_name(source_name)
    if source_pair is None:
        return source_name
    return RuntimeMeasurementSourcePair(
        *sorted((source_pair.first, source_pair.second))
    ).source_name


def _strip_subject_suffix_feature_name(
    feature_name: str,
    subject: RuntimeMeasurementSubjectKey,
) -> str:
    """Remove redundant object-table suffixes from object-scoped features."""
    if not subject.scope.is_object:
        return feature_name
    return subject.for_subject_strip_subject_suffix_feature_name(feature_name)
