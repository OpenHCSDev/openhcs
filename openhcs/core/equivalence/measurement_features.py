"""Nominal feature-role semantics for runtime measurement equivalence."""

from __future__ import annotations

import math
from abc import ABC, abstractmethod
from collections import Counter
from collections.abc import Mapping
from dataclasses import dataclass
from functools import lru_cache
from typing import ClassVar

from metaclass_registry import AutoRegisterMeta, RegistryFamily, RegistryKeyAttribute

from openhcs.core.equivalence.cell_numeric_equivalence import (
    finite_signature_number,
    runtime_cell_signature_counters_equivalent,
)
from openhcs.core.equivalence.cells import (
    RuntimeCellSignature,
    RuntimeCellValueKind,
)
from openhcs.core.equivalence.keys import (
    RuntimeMeasurementFeatureKey,
)
from openhcs.core.equivalence.measurement_feature_semantics import RuntimeMeasurementFeatureSemanticProfile
from openhcs.core.equivalence.policy import RuntimeEquivalencePolicy
from openhcs.core.equivalence.sparse_numeric_tolerances import (
    BinarySparseNumericTolerance,
    ObjectBoundarySparseNumericTolerance,
)
from openhcs.core.measurements.measurement_dialect import MeasurementDialect
from openhcs.core.payload.runtime_identifier import normalize_runtime_identifier
from metaclass_registry.strategies import EnumKeyedStrategyMixin
from openhcs.core.measurements.measurement_declarations import MeasurementStatistic
from openhcs.core.measurements.runtime_measurements import (
    ObjectCoreMeasurementFeature,
    ObjectShapeDescriptorFeatureMarker,
    RuntimeMeasurementFeatureRelation,
    RuntimeMeasurementFeatureSemanticMarker,
)
from openhcs.core.measurements.measurement_declarations import (
    ObjectCalculatedFeatureMarker,
    ObjectCountFeatureMarker,
    ObjectIdentifierFeatureMarker,
    ObjectIntensityFeatureMarker,
    ObjectLocationFeatureMarker,
)
from openhcs.core.measurements.runtime_measurements import RuntimeMeasurementFeature

RuntimeMeasurementFactCounterMapping = Mapping[
    RuntimeMeasurementFeatureKey,
    Counter[RuntimeCellSignature],
]


@dataclass(frozen=True)
class TieSensitiveLocationValueFeatureRelation(RuntimeMeasurementFeatureRelation):
    """Location-feature relation gated by a stable value feature."""

    target_feature: RuntimeMeasurementFeature
    source_marker: type[RuntimeMeasurementFeatureSemanticMarker]
    target_marker: type[RuntimeMeasurementFeatureSemanticMarker]

    def __post_init__(self) -> None:
        if not self.target_marker.matches_feature(self.target_feature):
            raise ValueError(
                f"{self.target_feature!r} must carry {self.target_marker.__name__}."
            )

    def source_family_names(
        self,
        source_feature: RuntimeMeasurementFeature,
    ) -> tuple[str, ...]:
        """Return bare and marker-qualified source-family names."""
        if not self.source_marker.matches_feature(source_feature):
            raise ValueError(
                f"{source_feature!r} must carry {self.source_marker.__name__}."
            )
        return (
            source_feature.feature_family(),
            self.source_marker.qualified_family(source_feature),
        )

    def target_family_name(
        self,
        source_feature: RuntimeMeasurementFeature,
        source_family_name: str,
        feature_type: type[RuntimeMeasurementFeature],
    ) -> str | None:
        """Return the matching bare or marker-qualified target family."""
        del feature_type
        normalized_source_family = normalize_runtime_identifier(source_family_name)
        if normalized_source_family == source_feature.feature_family():
            return self.target_feature.feature_family()
        if normalized_source_family == self.source_marker.qualified_family(
            source_feature
        ):
            return self.target_marker.qualified_family(self.target_feature)
        return None


def object_measurement_feature_matches_marker(
    key: RuntimeMeasurementFeatureKey,
    marker_type: type[RuntimeMeasurementFeatureSemanticMarker],
    policy: RuntimeEquivalencePolicy,
) -> bool:
    """Return whether a runtime measurement key carries ``marker_type`` semantics."""
    if not issubclass(marker_type, RuntimeMeasurementFeatureSemanticMarker):
        raise TypeError(
            "marker_type must inherit RuntimeMeasurementFeatureSemanticMarker."
        )
    return _object_measurement_feature_matches_marker_cached(
        key.to_cache_payload(),
        marker_type,
        policy.measurement_dialect,
    )


@lru_cache(maxsize=65536)
def _object_measurement_feature_matches_marker_cached(
    key_payload: object,
    marker_type: type[RuntimeMeasurementFeatureSemanticMarker],
    dialect: MeasurementDialect,
) -> bool:
    key = RuntimeMeasurementFeatureKey.from_cache_payload(key_payload)
    policy = RuntimeEquivalencePolicy(
        measurement_dialect=dialect
    )
    provider_marker_types = policy.measurement_dialect.measurement_feature_marker_types(
        key
    )
    if any(
        issubclass(provider_marker_type, marker_type)
        for provider_marker_type in provider_marker_types
    ):
        return True
    profile = RuntimeMeasurementFeatureSemanticProfile.for_feature_key(key, policy)
    return profile.matches_marker(key, marker_type, policy)


def object_measurement_feature_requires_sparse_boundary_object_count_stability(
    key: RuntimeMeasurementFeatureKey,
    policy: RuntimeEquivalencePolicy | MeasurementDialect,
) -> bool:
    """Return whether sparse-boundary equivalence for ``key`` is gated by object count."""
    policy = policy.handle_object_measurement_feature_requires_sparse_boundary_object_count_stability(RuntimeEquivalencePolicy)
    provider_marker_types = policy.measurement_dialect.measurement_feature_marker_types(
        key
    )
    if provider_marker_types and any(
        marker_type.requires_sparse_boundary_object_count_stability()
        for marker_type in provider_marker_types
    ):
        return True
    profile = RuntimeMeasurementFeatureSemanticProfile.for_feature_key(key, policy)
    return profile.requires_sparse_boundary_object_count_stability(key, policy)


@dataclass(frozen=True)
class FeatureReferenceMixin:
    """Shared feature, reference, candidate declarations."""

    feature: RuntimeMeasurementFeatureKey
    reference: RuntimeMeasurementFactCounterMapping
    candidate: RuntimeMeasurementFactCounterMapping
    policy: RuntimeEquivalencePolicy


@dataclass(frozen=True)
class SparseObjectBoundaryEquivalence(FeatureReferenceMixin):
    """Sparse object-boundary equivalence for object measurement features."""

    def values_equivalent(self) -> bool:
        if not self.policy.allow_sparse_object_boundary_jitter:
            return False
        if not self.feature.subject.scope.is_object:
            return False
        if self.feature.statistic not in MeasurementStatistic._value2member_map_:
            return False
        statistic = MeasurementStatistic(self.feature.statistic)
        return SparseObjectBoundaryStatisticEquivalence.for_enum_member(
            statistic
        ).values_equivalent(self)

    def boundary_numeric_counters_equivalent(self) -> bool:
        return ObjectBoundarySparseNumericTolerance.equivalent(
            self.reference[self.feature],
            self.candidate[self.feature],
            self.policy,
        )

    def shape_descriptor_values_equivalent(self) -> bool:
        if _numeric_counters_are_binary(
            self.reference[self.feature],
            self.candidate[self.feature],
        ):
            return BinarySparseNumericTolerance.equivalent(
                self.reference[self.feature],
                self.candidate[self.feature],
                self.policy,
            )
        return self.boundary_numeric_counters_equivalent()

    def identifier_counters_equivalent(
        self,
        reference: Counter[RuntimeCellSignature],
        candidate: Counter[RuntimeCellSignature],
    ) -> bool:
        if reference == candidate:
            return True
        if any(
            signature.kind is not RuntimeCellValueKind.NUMBER for signature in reference
        ):
            return False
        if any(
            signature.kind is not RuntimeCellValueKind.NUMBER for signature in candidate
        ):
            return False

        unstable_cap = max(
            self.policy.object_boundary_jitter_max_unstable_values,
            math.ceil(
                sum(reference.values())
                * self.policy.object_boundary_jitter_max_unstable_fraction
            ),
        )
        missing = sum((reference - candidate).values())
        extra = sum((candidate - reference).values())
        return max(missing, extra) <= unstable_cap


class SparseObjectBoundaryStatisticEquivalence(
    EnumKeyedStrategyMixin[MeasurementStatistic],
    ABC,
    metaclass=AutoRegisterMeta,
):
    """Statistic-specific sparse object-boundary equivalence."""

    __registry_family__ = RegistryFamily(RegistryKeyAttribute.STRATEGY_LABEL)
    __enum_member_attr__ = "statistic"

    statistic: ClassVar[MeasurementStatistic]

    @abstractmethod
    def values_equivalent(
        self,
        context: SparseObjectBoundaryEquivalence,
    ) -> bool:
        """Return whether the statistic-specific sparse boundary values match."""


class SparseObjectBoundaryCountEquivalence(SparseObjectBoundaryStatisticEquivalence):
    """Sparse boundary equivalence for object count facts."""

    statistic = MeasurementStatistic.COUNT

    def values_equivalent(
        self,
        context: SparseObjectBoundaryEquivalence,
    ) -> bool:
        return object_measurement_feature_matches_marker(
            context.feature,
            ObjectCountFeatureMarker,
            context.policy,
        ) and _object_count_counters_sparse_equivalent(
            context.reference[context.feature],
            context.candidate[context.feature],
            context.policy,
        )


class SparseObjectBoundaryValueEquivalence(SparseObjectBoundaryStatisticEquivalence):
    """Sparse boundary equivalence for object value facts."""

    statistic = MeasurementStatistic.VALUE

    def values_equivalent(
        self,
        context: SparseObjectBoundaryEquivalence,
    ) -> bool:
        if (
            object_measurement_feature_requires_sparse_boundary_object_count_stability(
                context.feature,
                context.policy,
            )
            and not MeasurementFeatureStabilityPolicy(
                context.feature,
                context.reference,
                context.candidate,
                context.policy,
            ).object_count_values_stable()
        ):
            return False
        if object_measurement_feature_matches_marker(
            context.feature,
            ObjectIdentifierFeatureMarker,
            context.policy,
        ):
            return context.identifier_counters_equivalent(
                context.reference[context.feature],
                context.candidate[context.feature],
            )
        if any(
            object_measurement_feature_matches_marker(
                context.feature,
                marker_type,
                context.policy,
            )
            for marker_type in (
                ObjectLocationFeatureMarker,
                ObjectIntensityFeatureMarker,
                ObjectCalculatedFeatureMarker,
            )
        ):
            return context.boundary_numeric_counters_equivalent()
        if not object_measurement_feature_matches_marker(
            context.feature,
            ObjectShapeDescriptorFeatureMarker,
            context.policy,
        ):
            return False
        return context.shape_descriptor_values_equivalent()


class SparseObjectBoundaryMeanEquivalence(SparseObjectBoundaryStatisticEquivalence):
    """Sparse boundary equivalence for object mean facts."""

    statistic = MeasurementStatistic.MEAN

    def values_equivalent(
        self,
        context: SparseObjectBoundaryEquivalence,
    ) -> bool:
        value_feature = RuntimeMeasurementFeatureKey(
            subject=context.feature.subject,
            feature_name=context.feature.feature_name,
            statistic=MeasurementStatistic.VALUE.value,
            source_name=context.feature.source_name,
        )
        if value_feature not in context.reference:
            return False
        if value_feature not in context.candidate:
            return False
        if not SparseObjectBoundaryStatisticEquivalence.for_enum_member(
            MeasurementStatistic.VALUE
        ).values_equivalent(
            SparseObjectBoundaryEquivalence(
                value_feature,
                context.reference,
                context.candidate,
                context.policy,
            )
        ):
            return False

        mean_policy = RuntimeEquivalencePolicy(
            numeric_decimal_places=context.policy.numeric_decimal_places,
            numeric_abs_tolerance=context.policy.object_boundary_jitter_aggregate_abs_tolerance,
            numeric_rel_tolerance=context.policy.object_boundary_jitter_aggregate_rel_tolerance,
            measurement_feature_name_mode=context.policy.measurement_feature_name_mode,
        )
        return runtime_cell_signature_counters_equivalent(
            context.reference[context.feature],
            context.candidate[context.feature],
            mean_policy,
        )


@dataclass(frozen=True)
class MeasurementFeatureStabilityPolicy(FeatureReferenceMixin):
    """Evaluate supporting measurement stability for feature equivalence."""

    def object_count_values_stable(self) -> bool:
        count_feature = RuntimeMeasurementFeatureKey(
            subject=self.feature.subject,
            feature_name=ObjectCoreMeasurementFeature.OBJECT_COUNT.value,
            statistic=MeasurementStatistic.COUNT.value,
        )
        shared_keys = self.reference.keys() & self.candidate.keys()
        if count_feature not in shared_keys:
            return self.feature in shared_keys and sum(
                self.reference[self.feature].values()
            ) == sum(self.candidate[self.feature].values())
        return runtime_cell_signature_counters_equivalent(
            self.reference[count_feature],
            self.candidate[count_feature],
            self.policy,
        )

    def shape_descriptor_geometry_is_stable(self) -> bool:
        stable_features = self.object_measurement_marker_stable_features(
            ObjectLocationFeatureMarker,
        ) | self.object_measurement_marker_exactly_stable_features(
            ObjectShapeDescriptorFeatureMarker,
        )
        return len(stable_features) >= 3

    def object_measurement_marker_stable_features(
        self,
        marker_type: type[RuntimeMeasurementFeatureSemanticMarker],
    ) -> frozenset[RuntimeMeasurementFeatureKey]:
        stable_features: set[RuntimeMeasurementFeatureKey] = set()
        candidate_keys = self.reference.keys() & self.candidate.keys()
        for candidate_key in candidate_keys:
            if not self._candidate_key_matches_marker(candidate_key, marker_type):
                continue
            reference_values = self.reference[candidate_key]
            candidate_values = self.candidate[candidate_key]
            if not self._feature_values_stable(
                candidate_key,
                reference_values,
                candidate_values,
            ):
                continue
            stable_features.add(candidate_key)
        return frozenset(stable_features)

    def object_measurement_marker_exactly_stable_features(
        self,
        marker_type: type[RuntimeMeasurementFeatureSemanticMarker],
    ) -> frozenset[RuntimeMeasurementFeatureKey]:
        stable_features: set[RuntimeMeasurementFeatureKey] = set()
        candidate_keys = self.reference.keys() & self.candidate.keys()
        for candidate_key in candidate_keys:
            if candidate_key == self.feature:
                continue
            if not self._candidate_key_matches_marker(candidate_key, marker_type):
                continue
            reference_values = self.reference[candidate_key]
            candidate_values = self.candidate[candidate_key]
            if not runtime_cell_signature_counters_equivalent(
                reference_values,
                candidate_values,
                self.policy,
            ):
                continue
            stable_features.add(candidate_key)
        return frozenset(stable_features)

    def _feature_values_stable(
        self,
        feature: RuntimeMeasurementFeatureKey,
        reference_values: Counter[RuntimeCellSignature],
        candidate_values: Counter[RuntimeCellSignature],
    ) -> bool:
        if runtime_cell_signature_counters_equivalent(
            reference_values,
            candidate_values,
            self.policy,
        ):
            return True
        if not self.policy.allow_sparse_object_boundary_jitter:
            return False
        if not feature.subject.scope.is_object:
            return False
        if feature.statistic not in MeasurementStatistic._value2member_map_:
            return False
        return SparseObjectBoundaryStatisticEquivalence.for_enum_member(
            MeasurementStatistic(feature.statistic)
        ).values_equivalent(
            SparseObjectBoundaryEquivalence(
                feature, self.reference, self.candidate, self.policy
            )
        )

    def _candidate_key_matches_marker(
        self,
        candidate_key: RuntimeMeasurementFeatureKey,
        marker_type: type[RuntimeMeasurementFeatureSemanticMarker],
    ) -> bool:
        if not candidate_key.matches_unqualified_subject_value(
            self.feature.subject,
            statistic_owner=MeasurementStatistic,
        ):
            return False
        return object_measurement_feature_matches_marker(
            candidate_key,
            marker_type,
            self.policy,
        )


def _object_count_counters_sparse_equivalent(
    reference: Counter[RuntimeCellSignature],
    candidate: Counter[RuntimeCellSignature],
    policy: RuntimeEquivalencePolicy,
) -> bool:
    if reference == candidate:
        return True
    if any(
        signature.kind is not RuntimeCellValueKind.NUMBER for signature in reference
    ):
        return False
    if any(
        signature.kind is not RuntimeCellValueKind.NUMBER for signature in candidate
    ):
        return False

    unstable_cap = max(
        policy.object_boundary_jitter_max_unstable_values,
        math.ceil(
            sum(reference.values())
            * policy.object_boundary_jitter_max_unstable_fraction
        ),
    )
    missing = sum((reference - candidate).values())
    extra = sum((candidate - reference).values())
    return max(missing, extra) <= unstable_cap


def _numeric_counters_are_binary(
    reference: Counter[RuntimeCellSignature],
    candidate: Counter[RuntimeCellSignature],
) -> bool:
    numbers: set[float] = set()
    for counter in (reference, candidate):
        for signature in counter:
            numeric = finite_signature_number(signature)
            if numeric is None:
                return False
            numbers.add(numeric)
    return numbers.issubset({0.0, 1.0})
