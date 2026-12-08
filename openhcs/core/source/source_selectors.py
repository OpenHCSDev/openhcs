from __future__ import annotations

from collections.abc import Iterable, Mapping
from dataclasses import dataclass
from types import MappingProxyType
from typing import Annotated, Any

from python_introspect import FieldLabel

from openhcs.core.axes.axis_boundaries import AxisChoices
from openhcs.core.axes.axis_declarations import Axis, AxisFamily
from openhcs.core.source.source_matching import (
    semantic_source_metadata_value,
    source_component_metadata_values,
    source_filters_match,
    source_metadata_values_equal,
)
from openhcs.core.source.source_metadata import (
    SourceMetadataMapping,
    SourceMetadataScalar,
    source_metadata_scalar,
)
from openhcs.core.source.source_metadata_filters import (
    SourceFilterClause,
    normalize_source_binding_values,
)
from openhcs.core.source.source_metadata_records import (
    ResolvedSourceMetadataRecord,
    source_metadata_dict,
)


@dataclass(frozen=True)
class ComponentSelector:
    """Component-axis key/value pair used either to select sources or assign identity."""

    component: Annotated[type[Axis], AxisChoices()]
    """Declared axis of the active family, such as channel, site, Z index, or timepoint."""

    value: str
    """Exact semantic value selected or assigned for ``component``."""

    def __post_init__(self) -> None:
        object.__setattr__(
            self,
            "component",
            _coerce_component(self.component, "ComponentSelector.component"),
        )
        if self.value == "":
            raise ValueError("ComponentSelector.value cannot be empty.")
        object.__setattr__(self, "value", str(self.value))


@dataclass(frozen=True)
class MetadataSelector:
    """Metadata field/value filter used to select source candidates for one alias."""

    field: str
    """Source metadata field compared during selector resolution."""

    value: SourceMetadataScalar
    """Exact scalar value required in the selected metadata field."""

    def __post_init__(self) -> None:
        _require_name(self.field, "MetadataSelector.field")
        if self.value is None or self.value == "":
            raise ValueError("MetadataSelector.value cannot be empty.")
        object.__setattr__(self, "field", str(self.field))
        object.__setattr__(self, "value", source_metadata_scalar(self.value))


@dataclass(frozen=True)
class SourceSelector:
    """Choose store-emitted image planes for one named pipeline input.

    Component and metadata selectors use declared plane identity. Path filters use
    source provenance supplied by the owning image store; they never decode a
    storage format or infer its axes.
    """

    components: Annotated[tuple[ComponentSelector, ...], FieldLabel("Select Axes")] = ()
    """Component constraints used to choose sources, for example channel=1.

    This filters candidates; it does not assign the output identity.
    """

    metadata: Annotated[tuple[MetadataSelector, ...], FieldLabel("Select Metadata")] = ()
    """Exact metadata field/value pairs required on selected sources, e.g. Well=A01.

    This filters candidates; pairing sources into sets uses the match plan.
    """

    filters: Annotated[tuple[SourceFilterClause, ...], FieldLabel("Select Files")] = ()
    """Path-based clauses applied to source provenance before selection."""

    inherit_current_scope: bool = True
    """Retain the current execution-scope coordinates while resolving this selector."""

    def __post_init__(self) -> None:
        object.__setattr__(
            self,
            "components",
            normalize_source_binding_values(
                "SourceSelector.components",
                self.components,
                ComponentSelector,
            ),
        )
        object.__setattr__(
            self,
            "metadata",
            normalize_source_binding_values(
                "SourceSelector.metadata",
                self.metadata,
                MetadataSelector,
            ),
        )
        object.__setattr__(
            self,
            "filters",
            normalize_source_binding_values(
                "SourceSelector.filters",
                self.filters,
                SourceFilterClause,
            ),
        )

    def path_filters_match(self, identities: tuple[str, ...]) -> bool:
        """Match store-owned path provenance, without guessing decoded identity."""

        return any(source_filters_match(path, self.filters) for path in identities)

    def metadata_candidates_match(
        self,
        candidates: Iterable[SourceMetadataMapping],
    ) -> bool:
        """Match declared coordinates in store or current-payload metadata."""

        candidates = tuple(candidates)
        return all(
            any(
                source_metadata_values_equal(value, selector.value)
                for metadata in candidates
                for value in source_component_metadata_values(metadata, selector.component)
            )
            for selector in self.components
        ) and all(
            any(
                value is not None and source_metadata_values_equal(value, selector.value)
                for metadata in candidates
                for value in (semantic_source_metadata_value(metadata, selector.field),)
            )
            for selector in self.metadata
        )

    def matches_provenance(self, provenance: SourceImageProvenance) -> bool:
        """Apply the same selectors to identities carried by current pixels."""
        identities = provenance.represented_source_identities
        return (
            (not self.filters or self.path_filters_match(
                tuple(path for identity in identities for path in identity.filter_paths)
            ))
            and self.metadata_candidates_match(
                tuple(identity.component_metadata or {} for identity in identities)
            )
        )


@dataclass(frozen=True)
class SourceBindingRuntimeMetadataNormalizer:
    """Normalize source metadata carried by a runtime source-binding context."""

    source_metadata_by_path: Mapping[str, SourceMetadataMapping]

    def normalized(self) -> Mapping[str, SourceMetadataMapping]:
        return MappingProxyType(
            {
                str(path): ResolvedSourceMetadataRecord.normalized_mapping(
                    source_metadata_dict(metadata)
                )
                for path, metadata in self.source_metadata_by_path.items()
            }
        )


def _coerce_component(value: Any, field_name: str) -> type[Axis]:
    try:
        return AxisFamily.active().require(value)
    except TypeError as error:
        raise TypeError(f"{field_name}: {error}") from error


def _require_name(value: str, field_name: str) -> None:
    if not value:
        raise ValueError(f"{field_name} cannot be empty.")
