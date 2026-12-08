from __future__ import annotations

from abc import ABC, abstractmethod
from dataclasses import dataclass
from functools import lru_cache
from typing import ClassVar

from metaclass_registry import RegistryFamily, RegistryKeyAttribute
from metaclass_registry.strategies import MostDerivedContextStrategyMixin

from openhcs.core.equivalence.keys import RuntimeMeasurementFeatureKey
from openhcs.core.equivalence.policy import RuntimeEquivalencePolicy
from openhcs.core.measurements.measurement_declarations import (
    MeasurementStatistic,
    ObjectCalculatedFeatureMarker,
    ObjectCountFeatureMarker,
    ObjectIdentifierFeatureMarker,
    ObjectLocationFeatureMarker,
)
from openhcs.core.measurements.measurement_dialect import MeasurementDialect
from openhcs.core.measurements.runtime_measurements import (
    MeasurementScope,
    ObjectCoreMeasurementFeature,
    RuntimeMeasurementFeatureSemanticMarker,
    object_location_features,
)

RuntimeMeasurementRowIdentity = tuple[tuple[str, object], ...]


@dataclass(frozen=True)
class RuntimeMeasurementFeatureSemanticContext:
    """Selection context for runtime measurement feature semantic profiles."""

    key: RuntimeMeasurementFeatureKey
    policy: RuntimeEquivalencePolicy


class RuntimeMeasurementFeatureSemanticProfile(MostDerivedContextStrategyMixin[RuntimeMeasurementFeatureSemanticContext]):
    """Registered semantic behavior for runtime measurement features."""

    __registry_family__ = RegistryFamily(RegistryKeyAttribute.STRATEGY_KEY)
    strategy_key: ClassVar[str | None] = None

    @classmethod
    def for_feature_key(
        cls,
        key: RuntimeMeasurementFeatureKey,
        policy: RuntimeEquivalencePolicy,
    ) -> RuntimeMeasurementFeatureSemanticProfile:
        """Return the most-derived semantic profile for ``key``."""
        return cls._for_feature_key_payload(
            key.to_cache_payload(),
            policy.measurement_dialect,
        )

    @classmethod
    @lru_cache(maxsize=32768)
    def _for_feature_key_payload(
        cls,
        key_payload: object,
        dialect: MeasurementDialect,
    ) -> RuntimeMeasurementFeatureSemanticProfile:
        """Return cached most-derived semantic profile for one key/dialect pair."""
        key = RuntimeMeasurementFeatureKey.from_cache_payload(key_payload)
        context = RuntimeMeasurementFeatureSemanticContext(
            key,
            RuntimeEquivalencePolicy(
                measurement_dialect=dialect
            ),
        )
        strategy = cls.for_context(
            context,
            required=False,
            error_subject=(
                "Runtime measurement feature semantic profile for " f"{key!r}"
            ),
        )
        if strategy is None:
            return DefaultRuntimeMeasurementFeatureSemanticProfile()
        return strategy

    @abstractmethod
    def values_equivalent(
        self,
        key: RuntimeMeasurementFeatureKey,
        left: object,
        right: object,
        policy: RuntimeEquivalencePolicy,
    ) -> bool:
        """Return semantic value equivalence for this feature."""

    def row_identity_stable(
        self,
        key: RuntimeMeasurementFeatureKey,
        row_identity: RuntimeMeasurementRowIdentity,
        policy: RuntimeEquivalencePolicy,
    ) -> bool:
        """Return whether this feature's row identity is stable under policy."""
        del key, row_identity, policy
        return True

    def current_object_vector(
        self,
        key: RuntimeMeasurementFeatureKey,
        label_array: object,
    ) -> object | None:
        """Return a current-object vector for ``key`` when this profile owns one."""
        del key, label_array
        return None

    def matches_marker(
        self,
        key: RuntimeMeasurementFeatureKey,
        marker_type: type[RuntimeMeasurementFeatureSemanticMarker],
        policy: RuntimeEquivalencePolicy,
    ) -> bool:
        """Return whether ``key`` carries ``marker_type`` semantics."""
        del key, marker_type, policy
        return False

    def requires_sparse_boundary_object_count_stability(
        self,
        key: RuntimeMeasurementFeatureKey,
        policy: RuntimeEquivalencePolicy,
    ) -> bool:
        """Return whether sparse-boundary comparison is gated by object count."""
        del key, policy
        return True


class ValuesEquivalentRuntimeMeasurementFeatureSemanticProfile(RuntimeMeasurementFeatureSemanticProfile):
    """Shared values_equivalent override beneath RuntimeMeasurementFeatureSemanticProfile."""

    def values_equivalent(
        self,
        key: RuntimeMeasurementFeatureKey,
        left: object,
        right: object,
        policy: RuntimeEquivalencePolicy,
    ) -> bool:
        del key, policy
        return left == right


class MarkerRuntimeMeasurementFeatureSemanticProfile(ValuesEquivalentRuntimeMeasurementFeatureSemanticProfile):
    """Registered semantic profile for one nominal feature marker."""

    marker_type: ClassVar[type[RuntimeMeasurementFeatureSemanticMarker]]
    subject_scope: ClassVar[MeasurementScope] = MeasurementScope.OBJECT
    statistic: ClassVar[MeasurementStatistic] = MeasurementStatistic.VALUE
    source_name_allowed: ClassVar[bool] = False

    @classmethod
    def declared_marker_types(
        cls,
    ) -> tuple[type[RuntimeMeasurementFeatureSemanticMarker], ...]:
        """Return marker declarations inherited by this semantic profile."""
        return tuple(
            dict.fromkeys(
                marker_type
                for profile_type in cls.__mro__
                if issubclass(
                    profile_type, MarkerRuntimeMeasurementFeatureSemanticProfile
                )
                and "marker_type" in profile_type.__dict__
                for marker_type in (profile_type.__dict__["marker_type"],)
            )
        )

    def matches_marker(
        self,
        key: RuntimeMeasurementFeatureKey,
        marker_type: type[RuntimeMeasurementFeatureSemanticMarker],
        policy: RuntimeEquivalencePolicy,
    ) -> bool:
        """Return whether this profile's marker is compatible with ``marker_type``."""
        del key, policy
        if not issubclass(marker_type, RuntimeMeasurementFeatureSemanticMarker):
            raise TypeError(
                "marker_type must inherit RuntimeMeasurementFeatureSemanticMarker."
            )
        return any(
            issubclass(declared_marker_type, marker_type)
            for declared_marker_type in type(self).declared_marker_types()
        )

    def requires_sparse_boundary_object_count_stability(
        self,
        key: RuntimeMeasurementFeatureKey,
        policy: RuntimeEquivalencePolicy,
    ) -> bool:
        """Delegate sparse-boundary gating to the owned marker declaration."""
        del key, policy
        marker_types = type(self).declared_marker_types()
        if not marker_types:
            raise TypeError(
                f"{type(self).__name__} must inherit at least one marker profile."
            )
        return all(
            marker_type.requires_sparse_boundary_object_count_stability()
            for marker_type in marker_types
        )

    def matches(self, context: RuntimeMeasurementFeatureSemanticContext) -> bool:
        """Return whether ``context.key`` carries this marker profile."""
        key = context.key
        if key.subject.scope is not type(self).subject_scope:
            return False
        if key.statistic != type(self).statistic.value:
            return False
        if not type(self).source_name_allowed and (_found := key.for_key_matches()) is not None:
            return _found
        return self.matches_feature(context)

    @abstractmethod
    def matches_feature(
        self, context: RuntimeMeasurementFeatureSemanticContext
    ) -> bool:
        """Return whether the already-shaped key is this marker's feature."""


class RuntimeMeasurementDescriptorSemantics(RuntimeMeasurementFeatureSemanticProfile):
    """Registered equivalence profile for indexed descriptor-like features."""

    @abstractmethod
    def descriptor_identity(
        self,
        key: RuntimeMeasurementFeatureKey,
        dialect: MeasurementDialect,
    ) -> object:
        """Return an opaque descriptor identity owned by this profile."""

    def descriptor_snapshots_comparable(
        self,
        key: RuntimeMeasurementFeatureKey,
        reference: object,
        candidate: object,
        policy: RuntimeEquivalencePolicy,
    ) -> bool:
        """Return whether two measurement snapshots can compare this descriptor."""
        del key, reference, candidate, policy
        return True


class RuntimeMeasurementIndexedDescriptorEquivalence(ABC):
    """Equivalence behavior for an indexed descriptor declaration."""

    @classmethod
    @abstractmethod
    def descriptor_values_equivalent(
        cls,
        descriptor: object,
        key: RuntimeMeasurementFeatureKey,
        left: object,
        right: object,
        policy: RuntimeEquivalencePolicy,
    ) -> bool:
        """Return value equivalence for this descriptor."""

    @classmethod
    def descriptor_row_identity_stable(
        cls,
        descriptor: object,
        key: RuntimeMeasurementFeatureKey,
        row_identity: RuntimeMeasurementRowIdentity,
        policy: RuntimeEquivalencePolicy,
    ) -> bool:
        """Return whether descriptor row identity is stable under policy."""
        del descriptor, key, row_identity, policy
        return True

    @classmethod
    def descriptor_snapshots_comparable(
        cls,
        descriptor: object,
        key: RuntimeMeasurementFeatureKey,
        reference: object,
        candidate: object,
        policy: RuntimeEquivalencePolicy,
    ) -> bool:
        """Return whether two measurement snapshots can compare this descriptor."""
        del descriptor, key, reference, candidate, policy
        return True


class DefaultRuntimeMeasurementFeatureSemanticProfile(
    ValuesEquivalentRuntimeMeasurementFeatureSemanticProfile,
):
    """Fallback semantic profile for ordinary measurement features."""

    strategy_key = "default"

    def matches(self, context: RuntimeMeasurementFeatureSemanticContext) -> bool:
        del context
        return False


class ObjectCountFeatureSemanticProfile(MarkerRuntimeMeasurementFeatureSemanticProfile):
    """Core object-count feature semantics."""

    strategy_key = "object_count"
    marker_type = ObjectCountFeatureMarker
    statistic = MeasurementStatistic.COUNT

    def matches_feature(
        self, context: RuntimeMeasurementFeatureSemanticContext
    ) -> bool:
        key = context.key
        return key.feature_name == ObjectCoreMeasurementFeature.OBJECT_COUNT.value


class ObjectIdentifierFeatureSemanticProfile(
    MarkerRuntimeMeasurementFeatureSemanticProfile
):
    """Core object-identifier feature semantics."""

    strategy_key = "object_identifier"
    marker_type = ObjectIdentifierFeatureMarker

    def matches_feature(
        self, context: RuntimeMeasurementFeatureSemanticContext
    ) -> bool:
        key = context.key
        return (
            key.feature_name == ObjectCoreMeasurementFeature.OBJECT_NUMBER.value
            or key.feature_name.endswith(
                f"_{ObjectCoreMeasurementFeature.OBJECT_NUMBER.value}"
            )
        )


class ObjectLocationFeatureSemanticProfile(
    MarkerRuntimeMeasurementFeatureSemanticProfile
):
    """Core object-location feature semantics."""

    strategy_key = "object_location"
    marker_type = ObjectLocationFeatureMarker

    def matches_feature(
        self, context: RuntimeMeasurementFeatureSemanticContext
    ) -> bool:
        return context.key.feature_name in {
            feature.value for feature in object_location_features()
        }


class ObjectCalculatedFeatureSemanticProfile(
    MarkerRuntimeMeasurementFeatureSemanticProfile
):
    """Core calculated object-feature namespace semantics."""

    strategy_key = "object_calculated"
    marker_type = ObjectCalculatedFeatureMarker

    def matches_feature(
        self, context: RuntimeMeasurementFeatureSemanticContext
    ) -> bool:
        key = context.key
        feature_parts = tuple(part for part in key.feature_name.split("_") if part)
        return any(
            len(feature_parts) > len(prefix) and feature_parts[: len(prefix)] == prefix
            for prefix in (
                context.policy.measurement_dialect.calculated_feature_prefixes()
            )
        )


class ObjectCalculatedIdentifierFeatureSemanticProfile(
    ObjectIdentifierFeatureSemanticProfile,
    ObjectCalculatedFeatureSemanticProfile,
):
    """Identifier semantics for calculated object-identifier features."""

    strategy_key = "object_calculated_identifier"

    def matches_feature(
        self, context: RuntimeMeasurementFeatureSemanticContext
    ) -> bool:
        return ObjectIdentifierFeatureSemanticProfile.matches_feature(
            self, context
        ) and ObjectCalculatedFeatureSemanticProfile.matches_feature(self, context)
