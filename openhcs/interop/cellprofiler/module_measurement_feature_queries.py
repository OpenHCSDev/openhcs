"""Registry-aggregation feature query mixin for CellProfilerMeasurementFeatureOwner."""

from __future__ import annotations

from collections.abc import Mapping
from functools import lru_cache
from typing import Any, ClassVar

from arraypipe.measurements.runtime_measurements import RuntimeMeasurementFeature
from arraypipe.payload.runtime_identifier import normalize_runtime_identifier


class CellProfilerMeasurementFeatureRegistryMixin:
    """Registry-wide aggregation queries for CellProfiler measurement feature declarations."""

    __registry__: ClassVar[Any]
    measurement_feature_part_rewrites: ClassVar[
        Mapping[tuple[str, ...], tuple[str, ...]]
    ]
    pair_correlation_feature_name: ClassVar[str | None]
    pair_regression_slope_feature_name: ClassVar[str | None]

    @classmethod
    @lru_cache(maxsize=None)
    def measurement_feature_types(
        cls,
    ) -> tuple[type[RuntimeMeasurementFeature], ...]:
        """Return measurement feature enums declared on this module's MRO."""
        return tuple(
            dict.fromkeys(
                feature_type
                for owner_type in cls.__mro__
                for feature_type in owner_type.__dict__.values()
                if isinstance(feature_type, type)
                and issubclass(feature_type, RuntimeMeasurementFeature)
                and feature_type is not RuntimeMeasurementFeature
            )
        )

    @classmethod
    @lru_cache(maxsize=1)
    def alternative_measurement_feature_part_aliases(
        cls,
    ) -> Mapping[tuple[str, ...], tuple[tuple[str, ...], ...]]:
        """Return module-owned alternative feature-family aliases."""
        aliases: dict[tuple[str, ...], tuple[tuple[str, ...], ...]] = {}
        for module_type in cls.__registry__.values():
            for (
                source,
                alternatives,
            ) in module_type.measurement_feature_part_aliases.items():
                aliases[tuple(source)] = tuple((tuple(alias) for alias in alternatives))
        return aliases

    @classmethod
    def declared_measurement_feature_part_rewrites(
        cls,
    ) -> Mapping[tuple[str, ...], tuple[str, ...]]:
        """Return direct and feature-derived rewrites owned by this declaration."""
        aliases: dict[tuple[str, ...], tuple[str, ...]] = {
            tuple(source): tuple(target)
            for source, target in cls.measurement_feature_part_rewrites.items()
        }
        for feature_type in cls.measurement_feature_types():
            for feature in feature_type:
                if feature.relations:
                    continue
                source = tuple(
                    part
                    for part in normalize_runtime_identifier(
                        feature.measurement_row_field_name
                    ).split("_")
                    if part
                )
                target = tuple(
                    part for part in feature.feature_family().split("_") if part
                )
                if source == target:
                    continue
                existing = aliases.get(source)
                if existing is not None and existing != target:
                    raise ValueError(
                        "CellProfiler measurement feature declarations disagree for "
                        f"{source!r}: {existing!r} versus {target!r} on "
                        f"{cls.__name__}."
                    )
                aliases[source] = target
        return aliases

    @classmethod
    @lru_cache(maxsize=1)
    def measurement_feature_part_rewrite_declarations(
        cls,
    ) -> Mapping[tuple[str, ...], tuple[str, ...]]:
        """Return module-owned direct feature-family rewrites."""
        aliases: dict[tuple[str, ...], tuple[str, ...]] = {}
        for module_type in cls.__registry__.values():
            for (
                source,
                target,
            ) in module_type.declared_measurement_feature_part_rewrites().items():
                existing = aliases.get(source)
                if existing is not None and existing != target:
                    raise ValueError(
                        "CellProfiler measurement feature declarations disagree for "
                        f"{source!r}: {existing!r} versus {target!r} on "
                        f"{module_type.__name__}."
                    )
                aliases[source] = target
        return aliases

    @classmethod
    @lru_cache(maxsize=1)
    def measurement_category_prefix_declarations(cls) -> tuple[tuple[str, ...], ...]:
        """Return module-owned CellProfiler measurement category prefixes."""
        return tuple(
            dict.fromkeys(
                prefix
                for module_type in cls.__registry__.values()
                for prefix in module_type.measurement_category_prefixes
            )
        )

    @classmethod
    @lru_cache(maxsize=1)
    def primary_measurement_category_prefix_declarations(
        cls,
    ) -> tuple[tuple[str, ...], ...]:
        """Return each module's canonical measurement category prefix."""
        return tuple(
            dict.fromkeys(
                module_type.measurement_category_prefixes[0]
                for module_type in cls.__registry__.values()
                if module_type.measurement_category_prefixes
            )
        )

    @classmethod
    @lru_cache(maxsize=1)
    def measurement_source_feature_prefix_declarations(
        cls,
    ) -> tuple[tuple[str, ...], ...]:
        """Return module-owned source-qualified feature prefixes."""
        return tuple(
            dict.fromkeys(
                prefix
                for module_type in cls.__registry__.values()
                for prefix in module_type.measurement_source_feature_prefixes
            )
        )

    @classmethod
    @lru_cache(maxsize=1)
    def calculated_measurement_feature_prefix_declarations(
        cls,
    ) -> tuple[tuple[str, ...], ...]:
        """Return module-owned calculated feature prefixes."""
        return tuple(
            dict.fromkeys(
                prefix
                for module_type in cls.__registry__.values()
                for prefix in module_type.calculated_measurement_feature_prefixes
            )
        )

    @classmethod
    @lru_cache(maxsize=1)
    def numbered_measurement_feature_prefix_alias_declarations(
        cls,
    ) -> Mapping[str, tuple[str, ...]]:
        """Return module-owned numbered feature-prefix aliases."""
        aliases: dict[str, tuple[str, ...]] = {}
        for module_type in cls.__registry__.values():
            aliases.update(module_type.numbered_measurement_feature_prefix_aliases)
        return aliases

    @classmethod
    @lru_cache(maxsize=1)
    def scale_qualified_measurement_feature_prefix_declarations(
        cls,
    ) -> tuple[tuple[str, ...], ...]:
        """Return module-owned scale-qualified feature prefixes."""
        return tuple(
            dict.fromkeys(
                prefix
                for module_type in cls.__registry__.values()
                for prefix in module_type.scale_qualified_measurement_feature_prefixes
            )
        )

    @classmethod
    def directional_pair_feature_alias_declarations(
        cls,
    ) -> Mapping[str, tuple[str, int]]:
        """Return module-owned directional pair aliases."""
        aliases: dict[str, tuple[str, int]] = {}
        for module_type in cls.__registry__.values():
            aliases.update(module_type.directional_pair_feature_aliases)
        return aliases

    @classmethod
    def _declared_pair_correlation_feature_names(cls) -> tuple[str, ...]:
        """Return this owner's declared pair correlation feature name, if any."""
        return (
            ()
            if cls.pair_correlation_feature_name is None
            else (cls.pair_correlation_feature_name,)
        )

    @classmethod
    def _declared_pair_regression_slope_feature_names(cls) -> tuple[str, ...]:
        """Return this owner's declared pair regression-slope feature name, if any."""
        return (
            ()
            if cls.pair_regression_slope_feature_name is None
            else (cls.pair_regression_slope_feature_name,)
        )

    @classmethod
    def pair_correlation_feature_name_declaration(cls) -> str | None:
        """Return the module-owned pair correlation feature name."""
        names = tuple(
            name
            for module_type in cls.__registry__.values()
            for name in module_type._declared_pair_correlation_feature_names()
        )
        if len(set(names)) > 1:
            raise ValueError(f"Conflicting pair correlation feature names: {names!r}.")
        return names[0] if names else None

    @classmethod
    def pair_regression_slope_feature_name_declaration(cls) -> str | None:
        """Return the module-owned pair regression-slope feature name."""
        names = tuple(
            name
            for module_type in cls.__registry__.values()
            for name in module_type._declared_pair_regression_slope_feature_names()
        )
        if len(set(names)) > 1:
            raise ValueError(f"Conflicting pair regression feature names: {names!r}.")
        return names[0] if names else None

    @classmethod
    def undirected_pair_feature_name_declarations(cls) -> frozenset[str]:
        """Return module-owned pair features that have no direction."""
        return frozenset(
            feature_name
            for module_type in cls.__registry__.values()
            for feature_name in module_type.undirected_pair_feature_names
        )

    @classmethod
    def threshold_sensitive_pair_feature_name_declarations(cls) -> frozenset[str]:
        """Return module-owned threshold-sensitive pair feature names."""
        return frozenset(
            feature_name
            for module_type in cls.__registry__.values()
            for feature_name in module_type.threshold_sensitive_pair_feature_names
        )
