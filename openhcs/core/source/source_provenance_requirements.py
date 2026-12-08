from __future__ import annotations

from abc import ABC, abstractmethod
from collections.abc import Iterable, Sequence
from dataclasses import dataclass
from typing import ClassVar

from metaclass_registry import AutoRegisterMeta

from openhcs.core.axes.axis_declarations import AxisFamily
from openhcs.core.source.source_image_identity import SourceComponentMetadata
from openhcs.core.source.source_image_provenance import (
    SourceImageProvenance,
    SourceImageProvenancePlanes,
)
from openhcs.core.source.source_matching import (
    source_component_metadata_raw_value,
    with_source_component_metadata,
)
from openhcs.core.source.source_plane_indexed_metadata import SourcePlaneIndexedMetadata


@dataclass(frozen=True, slots=True)
class SourcePlaneIndexedProvenanceExpansion:
    """Expand scalar indexed source metadata into per-plane source provenance."""

    provenance: SourceImageProvenance
    expected_plane_count: int | None

    def expanded(self) -> SourceImageProvenance:
        if self.provenance.source_image_provenance_planes.has_values:
            return self.provenance
        metadata = self.provenance.source_component_metadata
        if metadata is None:
            return self.provenance
        indexed_metadata = (
            SourcePlaneIndexedMetadata.from_declared_source_metadata(metadata)
            if self.expected_plane_count is None
            else SourcePlaneIndexedMetadata.from_metadata(
                metadata,
                expected_plane_count=self.expected_plane_count,
            )
        )
        if indexed_metadata is None:
            return self.provenance
        plane_count = indexed_metadata.source_plane_count
        return SourceImageProvenance(
            source_path=self.provenance.source_path,
            source_component_metadata=indexed_metadata.common_component_metadata(),
            source_image_provenance_planes=SourceImageProvenancePlanes.from_components(
                paths=(self.provenance.source_path,) * plane_count,
                component_metadata=indexed_metadata.component_metadata(),
            ),
            source_image_names=self.provenance.source_image_names,
        )


@dataclass(frozen=True, slots=True)
class SourceImageProvenanceRequirement(ABC, metaclass=AutoRegisterMeta):
    """Nominal source-provenance invariant with policy-selected failure behavior."""

    __registry_key__ = "requirement_name"
    __skip_if_no_key__ = True
    requirement_name: ClassVar[str | None] = None

    provenance: SourceImageProvenance
    label_name: str

    @property
    @abstractmethod
    def satisfied(self) -> bool:
        """Return whether this source-provenance invariant is satisfied."""

    @abstractmethod
    def error(self) -> ValueError:
        """Return the fail-loud error for an unsatisfied invariant."""

    def validate(self) -> None:
        SourceImageProvenanceRequirementPolicy.for_requirement(self).validate(self)


class SourceImageProvenanceRequirementPolicy(ABC, metaclass=AutoRegisterMeta):
    """Registered satisfied/unsatisfied handling for provenance requirements."""

    __registry_key__ = "satisfied"
    __skip_if_no_key__ = True
    satisfied: ClassVar[bool | None] = None

    @classmethod
    def for_requirement(
        cls,
        requirement: SourceImageProvenanceRequirement,
    ) -> SourceImageProvenanceRequirementPolicy:
        return cls.__registry__[requirement.satisfied]()

    def validate(self, requirement: SourceImageProvenanceRequirement) -> None:
        """Validate one source-provenance requirement."""
        return None


class SatisfiedSourceImageProvenanceRequirementPolicy(
    SourceImageProvenanceRequirementPolicy
):
    """Accept source-provenance requirements that are already satisfied."""

    satisfied = True


class UnsatisfiedSourceImageProvenanceRequirementPolicy(
    SourceImageProvenanceRequirementPolicy
):
    """Raise the requirement-specific error for failed provenance invariants."""

    satisfied = False

    def validate(self, requirement: SourceImageProvenanceRequirement) -> None:
        raise requirement.error()


@dataclass(frozen=True, slots=True)
class SourceImageProvenancePlaneCountRequirement(SourceImageProvenanceRequirement):
    """Require per-plane source identities to match source-aligned label planes."""

    requirement_name = "plane_count"
    expected_count: int

    @property
    def satisfied(self) -> bool:
        return self.provenance.source_plane_count == self.expected_count

    def error(self) -> ValueError:
        return ValueError(
            f"Object-label artifact {self.label_name!r} has {self.expected_count} "
            "source-aligned label planes but "
            f"{self.provenance.source_plane_count} per-plane source identities "
            "after source-image contextualization."
        )


@dataclass(frozen=True, slots=True)
class SourceImageProvenanceAddressRequirement(SourceImageProvenanceRequirement):
    """Require one plane source identity to be addressable."""

    requirement_name = "address"
    plane_index: int

    @property
    def satisfied(self) -> bool:
        return self.provenance.source_identity.addressable

    def error(self) -> ValueError:
        return ValueError(
            f"Object-label artifact {self.label_name!r} plane {self.plane_index} "
            "has neither source_path nor source_component_metadata after "
            "source-image contextualization."
        )


@dataclass(frozen=True, slots=True)
class VariableComponentAxisProjection:
    """Project scalar source identity over variable component runtime planes."""

    axes: frozenset[str]

    @classmethod
    def empty(cls) -> VariableComponentAxisProjection:
        return cls(frozenset())

    @classmethod
    def from_axes(
        cls,
        axes: Iterable[str],
    ) -> VariableComponentAxisProjection:
        return cls(frozenset(axes))

    @property
    def is_empty(self) -> bool:
        return not self.axes

    def ordered_axes(self) -> tuple[str, ...]:
        component_order = AxisFamily.active().names()
        ordered_known = tuple(axis for axis in component_order if axis in self.axes)
        ordered_unknown = tuple(sorted(self.axes.difference(ordered_known)))
        return ordered_known + ordered_unknown

    def project_component_metadata(
        self,
        metadata: SourceComponentMetadata,
        plane_indices: Sequence[int],
    ) -> SourceComponentMetadata:
        axes = self.ordered_axes()
        if len(axes) != len(plane_indices):
            raise ValueError(
                "Variable component axis projection cannot map "
                f"{len(plane_indices)} runtime coordinate(s) onto declared axes "
                f"{axes!r}."
            )
        projected_metadata = metadata
        for axis, plane_index in zip(axes, plane_indices, strict=True):
            component = self.component_for_axis(axis)
            projected_metadata = with_source_component_metadata(
                projected_metadata,
                component,
                self.projected_axis_value(
                    projected_metadata,
                    component,
                    plane_index,
                ),
            )
        return projected_metadata

    @staticmethod
    def component_for_axis(axis: str) -> type[Axis]:
        if axis not in AxisFamily.active().names():
            raise ValueError(
                "Variable component axis is not an OpenHCS component: " f"{axis!r}."
            )
        component = AxisFamily.active().named(axis)
        return component

    @staticmethod
    def projected_axis_value(
        metadata: SourceComponentMetadata,
        component: type[Axis],
        plane_index: int,
    ) -> int:
        current = source_component_metadata_raw_value(metadata, component)
        if current is None:
            raise ValueError(
                "Variable component axis projection requires scalar "
                f"{component.name!r} metadata."
            )
        if isinstance(current, bool):
            raise ValueError(
                "Variable component axis "
                f"{component.name!r} must be numeric, got bool."
            )
        try:
            base_value = int(current)
        except (TypeError, ValueError) as exc:
            raise ValueError(
                "Variable component axis "
                f"{component.name!r} must be numeric, got {current!r}."
            ) from exc
        return base_value + plane_index
