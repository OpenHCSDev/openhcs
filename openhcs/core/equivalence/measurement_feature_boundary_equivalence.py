"""Sparse object-boundary measurement equivalence strategies."""

from __future__ import annotations

import math
from collections import Counter

from openhcs.core.equivalence.cell_numeric_equivalence import runtime_cell_signature_counters_equivalent
from openhcs.core.equivalence.cells import RuntimeCellSignature, RuntimeCellValueKind
from openhcs.core.equivalence.keys import RuntimeMeasurementFeatureKey
from openhcs.core.equivalence.measurement_feature_semantics import RuntimeMeasurementFeatureSemanticProfile
from openhcs.core.equivalence.measurement_features import (
    MeasurementFeatureStabilityPolicy,
    SparseObjectBoundaryEquivalence,
    SparseObjectBoundaryStatisticEquivalence,
    object_measurement_feature_matches_marker,
)
from openhcs.core.equivalence.policy import RuntimeEquivalencePolicy
from openhcs.core.measurements.measurement_declarations import (
    MeasurementStatistic,
    ObjectCalculatedFeatureMarker,
    ObjectCountFeatureMarker,
    ObjectIdentifierFeatureMarker,
    ObjectIntensityFeatureMarker,
    ObjectLocationFeatureMarker,
)
from openhcs.core.measurements.measurement_dialect import MeasurementDialect
from openhcs.core.measurements.runtime_measurements import ObjectShapeDescriptorFeatureMarker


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
