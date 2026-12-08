from __future__ import annotations

from abc import ABC, abstractmethod
from collections import Counter
from typing import ClassVar

from metaclass_registry import AutoRegisterMeta, RegistryFamily, RegistryKeyAttribute

from openhcs.core.equivalence.cell_numeric_equivalence import sparse_numeric_counters_equivalent
from openhcs.core.equivalence.cells import RuntimeCellSignature
from openhcs.core.equivalence.policy import RuntimeEquivalencePolicy


class SparseNumericCounterToleranceProfile(ABC, metaclass=AutoRegisterMeta):
    """Registered sparse numeric comparison tolerance profile."""

    __registry_family__ = RegistryFamily(RegistryKeyAttribute.STRATEGY_LABEL)
    __registry_key__ = "profile_key"
    __skip_if_no_key__ = True

    profile_key: ClassVar[str | None] = None

    @classmethod
    def profile_type(
        cls, profile_key: str
    ) -> type[SparseNumericCounterToleranceProfile]:
        """Return the registered sparse numeric profile for ``profile_key``."""
        try:
            return cls.__registry__[profile_key]
        except KeyError as exc:
            registered = tuple(cls.__registry__)
            raise ValueError(
                f"Unknown sparse numeric tolerance profile {profile_key!r}; "
                f"registered profiles: {registered!r}."
            ) from exc

    @classmethod
    def profile_type_for_descriptor(
        cls,
        descriptor: object,
    ) -> type[SparseNumericCounterToleranceProfile]:
        """Return the registered sparse numeric profile that owns ``descriptor``."""
        matches = tuple(
            profile_type
            for profile_type in cls.__registry__.values()
            if profile_type.matches_descriptor(descriptor)
        )
        if len(matches) != 1:
            names = tuple(profile_type.__name__ for profile_type in matches)
            raise ValueError(
                "Sparse numeric descriptor tolerance requires exactly one "
                f"matching profile for {descriptor!r}, got {names!r}."
            )
        return matches[0]

    @classmethod
    def matches_descriptor(cls, descriptor: object) -> bool:
        """Return whether this profile owns sparse tolerance for ``descriptor``."""
        del descriptor
        return False

    @classmethod
    def equivalent(
        cls,
        reference_values: Counter[RuntimeCellSignature],
        candidate_values: Counter[RuntimeCellSignature],
        policy: RuntimeEquivalencePolicy,
        *,
        descriptor: object | None = None,
    ) -> bool:
        """Return whether sparse numeric counters match under this profile."""
        tolerance = cls().tolerance(policy, descriptor=descriptor)
        return sparse_numeric_counters_equivalent(
            reference_values,
            candidate_values,
            policy,
            abs_tolerance=tolerance[0],
            rel_tolerance=tolerance[1],
            max_unstable_values=tolerance[2],
            max_unstable_fraction=tolerance[3],
        )

    @abstractmethod
    def tolerance(
        self,
        policy: RuntimeEquivalencePolicy,
        *,
        descriptor: object | None,
    ) -> tuple[float, float, int, float]:
        """Return sparse numeric tolerance settings."""


class ObjectBoundarySparseNumericTolerance(SparseNumericCounterToleranceProfile):
    """Object-boundary sparse jitter tolerance."""

    profile_key = "object_boundary"

    def tolerance(
        self,
        policy: RuntimeEquivalencePolicy,
        *,
        descriptor: object | None,
    ) -> tuple[float, float, int, float]:
        del descriptor
        return (
            policy.object_boundary_jitter_abs_tolerance,
            policy.object_boundary_jitter_rel_tolerance,
            policy.object_boundary_jitter_max_unstable_values,
            policy.object_boundary_jitter_max_unstable_fraction,
        )


class ShapeDescriptorSparseNumericTolerance(SparseNumericCounterToleranceProfile):
    """Shape-descriptor sparse tolerance."""

    profile_key = "shape_descriptor"

    def tolerance(
        self,
        policy: RuntimeEquivalencePolicy,
        *,
        descriptor: object | None,
    ) -> tuple[float, float, int, float]:
        del descriptor
        return (
            policy.shape_descriptor_abs_tolerance,
            policy.shape_descriptor_rel_tolerance,
            policy.shape_descriptor_max_unstable_values,
            policy.shape_descriptor_max_unstable_fraction,
        )


class BinarySparseNumericTolerance(SparseNumericCounterToleranceProfile):
    """Binary numeric sparse tolerance."""

    profile_key = "binary_numeric"

    def tolerance(
        self,
        policy: RuntimeEquivalencePolicy,
        *,
        descriptor: object | None,
    ) -> tuple[float, float, int, float]:
        del descriptor
        return (
            policy.numeric_abs_tolerance,
            policy.numeric_rel_tolerance,
            policy.object_boundary_jitter_max_unstable_values,
            policy.object_boundary_jitter_max_unstable_fraction,
        )
