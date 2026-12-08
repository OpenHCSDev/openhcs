from __future__ import annotations

from collections.abc import Hashable, Sequence
from dataclasses import dataclass
from threading import Lock
from types import MappingProxyType
from typing import Any, Self

import numpy as np
from arraybridge.types import MemoryType

from openhcs.core.artifacts.payloads import NamedArtifactPayload
from openhcs.core.object_labels.label_declarations import (
    ObjectLabelRepresentation,
    ObjectLabelVariant,
)
from openhcs.core.object_labels.object_label_storage import (
    ObjectLabelData,
    ObjectLabelStorageStrategy,
    object_label_project_plane,
    object_label_project_planes,
    object_label_stack_planes,
)
from openhcs.core.object_labels.runtime_object_labels import (
    FinalLabels,
    ObjectLabelMetadataFields,
    ObjectLabelValue,
    ObjectLabelVariantData,
    ObjectLabelVariants,
    object_label_source_context_provenance,
)
from openhcs.core.payload.runtime_plane_projection import RuntimePlaneAxis
from openhcs.core.payload.runtime_slice_memory import runtime_slice_stack_geometry


@dataclass(frozen=True, slots=True)
class _PlaneStackVariantState:
    variants: dict[type[ObjectLabelVariant], np.ndarray | tuple[ObjectLabelData, ...]]
    memory_type: MemoryType
    shape: tuple[int, ...]


class PlaneStackObjectLabelVariantData(ObjectLabelVariantData):
    """Ordered produced label planes with independent dense variant storage."""

    __slots__ = ("_planes", "_dense_variants", "_memory_type", "_shape", "_lock")

    def __init__(
        self, variants: Sequence[ObjectLabelVariantData], memory_type: str,
    ) -> None:

        target = MemoryType(memory_type)
        if target is not MemoryType.NUMPY:
            raise ValueError("Produced label planes require NumPy storage.")
        values = tuple(variants)
        if not values:
            raise ValueError("Object-label slice aggregation requires values.")
        present = (
            FinalLabels,
            *sorted(
                {variant for value in values for variant in value.present_variants[1:]},
                key=lambda variant: variant.name,
            ),
        )
        planes = {
            variant: tuple(value.labels_for_variant(variant) for value in values)
            for variant in present
        }
        geometry = runtime_slice_stack_geometry(planes[FinalLabels])
        for variant_planes in planes.values():
            ObjectLabelStorageStrategy.for_planes(variant_planes)
            if runtime_slice_stack_geometry(variant_planes).shape != geometry.shape:
                raise ValueError("Object-label variants must match final labels shape.")
        object.__setattr__(self, "_planes", planes)
        object.__setattr__(self, "_dense_variants", {})
        object.__setattr__(self, "_memory_type", memory_type)
        object.__setattr__(self, "_shape", geometry.shape)
        object.__setattr__(self, "_lock", Lock())

    def __repr__(self) -> str:
        return f"{type(self).__name__}(shape={self.shape!r}, variants={self.present_variants!r})"

    __hash__ = None

    def _dense_variant(self, variant: type[ObjectLabelVariant]) -> ObjectLabelData:
        with self._lock:
            if variant not in self._dense_variants:
                dense = object_label_stack_planes(self._planes[variant], self._memory_type)
                self._dense_variants[variant] = dense
                self._planes[variant] = tuple(dense[index] for index in range(len(dense)))
            return self._dense_variants[variant]

    @property
    def labels(self) -> ObjectLabelData:
        return self._dense_variant(FinalLabels)

    @property
    def variants(self) -> ObjectLabelVariants:
        return MappingProxyType(
            {variant: self._dense_variant(variant) for variant in self.present_variants[1:]}
        )

    def variant_labels(
        self, variant: type[ObjectLabelVariant],
    ) -> ObjectLabelData | None:
        if variant not in self.present_variants:
            return None
        return self._dense_variant(variant)

    @property
    def shape(self) -> tuple[int, ...]:
        return self._shape

    @property
    def dtype(self) -> Any:
        return np.result_type(*(plane.dtype for plane in self._planes[FinalLabels]))

    @property
    def present_variants(self) -> tuple[type[ObjectLabelVariant], ...]:
        return tuple(self._planes)

    def validate_plane_count(self, plane_count: int, context: str) -> None:
        if len(self.shape) < 3 or self.shape[0] != plane_count:
            raise ValueError(
                f"{context} declares {plane_count} plane(s), but dense label "
                f"storage has shape {self.shape!r}."
            )

    def validate_representation(
        self, *, representation: ObjectLabelRepresentation, value_label: str,
    ) -> None:
        for planes in self._planes.values():
            for plane in planes:
                ObjectLabelStorageStrategy.for_value(plane).validate_representation(
                    plane, representation=representation, value_label=value_label,
                )

    def in_representation(self, representation: ObjectLabelRepresentation) -> ObjectLabelVariantData:
        if representation.is_dense:
            self.validate_representation(representation=representation, value_label=type(self).__name__)
            return self
        return super().in_representation(representation)

    def project_plane(
        self, *, plane_axis: type[RuntimePlaneAxis], plane_index: int, plane_count: int,
    ) -> ObjectLabelVariantData:
        self.validate_plane_count(plane_count, "Object-label data plane projection")
        if plane_index < 0 or plane_index >= plane_count:
            raise IndexError(plane_index)
        return ObjectLabelPlaneVariantData(self, plane_index)

    def project_planes(
        self, plane_indices: tuple[int, ...], *, plane_count: int,
    ) -> ObjectLabelVariantData:
        self.validate_plane_count(plane_count, "Object-label data plane projection")
        if any(index < 0 or index >= plane_count for index in plane_indices):
            raise IndexError(plane_indices)
        return ProjectedObjectLabelVariantData(self, plane_indices)

    def __getstate__(self) -> _PlaneStackVariantState:
        with self._lock:
            return _PlaneStackVariantState(
                variants={
                    variant: self._dense_variants[variant]
                    if variant in self._dense_variants else planes
                    for variant, planes in self._planes.items()
                },
                memory_type=self._memory_type,
                shape=self.shape,
            )

    def __setstate__(self, state: _PlaneStackVariantState) -> None:
        object.__setattr__(self, "_dense_variants", {
            variant: data for variant, data in state.variants.items()
            if isinstance(data, np.ndarray)
        })
        object.__setattr__(self, "_planes", {
            variant: tuple(data[index] for index in range(len(data)))
            if isinstance(data, np.ndarray) else data
            for variant, data in state.variants.items()
        })
        object.__setattr__(self, "_memory_type", state.memory_type)
        object.__setattr__(self, "_shape", state.shape)
        object.__setattr__(self, "_lock", Lock())


class ProjectedObjectLabelVariantData(PlaneStackObjectLabelVariantData):
    """A declared plane view of the canonical produced variant storage."""

    __slots__ = ("_source", "_indices")

    def __init__(
        self, source: PlaneStackObjectLabelVariantData, indices: tuple[int, ...],
    ) -> None:
        object.__setattr__(self, "_source", source)
        object.__setattr__(self, "_indices", indices)
        object.__setattr__(self, "_dense_variants", {})
        object.__setattr__(self, "_lock", Lock())
        object.__setattr__(self, "_shape", (len(indices), *source.shape[1:]))

    @property
    def present_variants(self) -> tuple[type[ObjectLabelVariant], ...]:
        return self._source.present_variants

    @property
    def dtype(self) -> Any:
        return self._source.dtype

    def _dense_variant(self, variant: type[ObjectLabelVariant]) -> ObjectLabelData:
        with self._lock:
            if variant not in self._dense_variants:
                source = self._source._dense_variant(variant)
                self._dense_variants[variant] = self._project_variant(source)
            return self._dense_variants[variant]

    def _project_variant(self, source: ObjectLabelData) -> ObjectLabelData:
        return object_label_project_planes(
            source, self._indices, plane_count=self._source.shape[0],
        )

    def validate_representation(
        self, *, representation: ObjectLabelRepresentation, value_label: str,
    ) -> None:
        self._source.validate_representation(
            representation=representation, value_label=value_label,
        )

    def __reduce__(self):
        # A transported scalar/subset owns only its selected canonical buffers.
        return (ObjectLabelVariantData, (self.labels, dict(self.variants)))


class ObjectLabelPlaneVariantData(ProjectedObjectLabelVariantData):
    """A scalar plane view retaining canonical per-variant write ownership."""

    __slots__ = ()

    def __init__(self, source: PlaneStackObjectLabelVariantData, index: int) -> None:
        super().__init__(source, (index,))
        object.__setattr__(self, "_shape", source.shape[1:])

    def _project_variant(self, source: ObjectLabelData) -> ObjectLabelData:
        return object_label_project_plane(
            source, self._indices[0], plane_count=self._source.shape[0],
        )


@dataclass(kw_only=True)
class ObjectLabelSet(ObjectLabelMetadataFields, ObjectLabelValue, NamedArtifactPayload):
    """Native OpenHCS object-label value."""

    def validate_admitted(self) -> None:
        self.require_name()
        if self.source_image_name == "":
            raise ValueError("ObjectLabelSet.source_image_name cannot be empty.")

    name: str
    dimensions: tuple[str, ...] = ()
    source_image_name: str | None = None

    def project_declared_source(self, source_image_name: str) -> ObjectLabelSet:
        """A named label set resolves only its own declared source name."""
        if self.name != source_image_name:
            raise ValueError(
                f"Object-label payload {self.name!r} cannot resolve declared "
                f"source {source_image_name!r}."
            )
        return self

    @classmethod
    def named(cls, name: str, payload: ObjectLabelValue) -> Self:
        """Return labels named ``name``: a named set must already carry it."""
        if isinstance(payload, cls):
            payload.validate_artifact_name(name)
            return payload
        return cls.from_payload(name, payload)

    @classmethod
    def from_payload(
        cls,
        name: str,
        payload: ObjectLabelValue,
        *,
        dimensions: tuple[str, ...] = (),
        source_image_name: str | None = None,
        source_image_payload: runtime_array_values.RuntimeArrayData | None = None,
        parent_image_payload: runtime_array_values.RuntimeArrayData | None = None,
        source_image_names: tuple[str, ...] = (),
    ) -> Self:
        """Admit a named label value with its resolved source and parent context."""
        variants = payload.variant_data
        provenance = payload.source_provenance
        spatial_domain = payload.source_spatial_domain
        plane_axis = payload.plane_axis
        if source_image_payload is not None:
            metadata = source_image_payload.metadata
            provenance = object_label_source_context_provenance(
                payload, source_image_payload
            )
            spatial_domain = (
                payload.object_label_source_spatial_domain().with_missing_from(
                    metadata.object_label_source_spatial_domain()
                )
            )
            plane_axis = payload.domain.scope.value_plane_axis(payload.plane_axis)
            variants = variants.in_representation(payload.representation)
            payload.validate_admitted()
            variants.validate_representation(
                representation=ObjectLabelRepresentation(payload.representation),
                value_label=type(payload).__name__,
            )
        spacing = payload.parent_image_source_voxel_spacing
        if parent_image_payload is not None:
            spacing = spacing.with_missing_from(
                parent_image_payload.metadata.source_voxel_spacing
            )
        fallback_names = source_image_names
        if not fallback_names and source_image_payload is not None:
            fallback_names = source_image_payload.metadata.source_image_names
        if fallback_names:
            provenance = provenance.with_source_image_names(
                provenance.source_image_names or fallback_names
            )
        return cls(
            name=name,
            dimensions=dimensions,
            source_image_name=source_image_name,
            variant_data=variants,
            representation=payload.representation,
            domain=payload.domain,
            plane_axis=plane_axis,
            source_spatial_domain=spatial_domain,
            parent_image_source_voxel_spacing=spacing,
            source_provenance=provenance,
        )

    def __post_init__(self, *source_provenance_values: object) -> None:
        self.absorb_explicit_source_provenance(source_provenance_values)
        self.require_name()
        if self.source_image_name == "":
            raise ValueError("ObjectLabelSet.source_image_name cannot be empty.")
        self.normalize_object_label_metadata(f"ObjectLabelSet '{self.name}'")

    def source_alias_plane_index(
        self,
        source_aliases: tuple[str, ...],
        axis_size: int,
    ) -> int | None:
        """Resolve source aliases only when this label set declares that axis."""
        return self.plane_axis.source_alias_plane_index(source_aliases, axis_size, self)

    def source_aliases_select_one_plane(self) -> bool:
        """Return whether source-binding labels resolve their own aliases to one plane."""
        aliases = self.source_aliases
        if not aliases:
            raise ValueError(
                "Source-binding object labels require explicit source aliases."
            )
        declared_projection = self.declared_plane_projection()
        if declared_projection is None:
            raise ValueError(
                "Source-binding object labels require a declared plane projection."
            )
        return (
            self.source_alias_plane_index(aliases, declared_projection.axis_size)
            is not None
        )

    def object_label_semantic_identity(self) -> tuple[tuple[str, Hashable], ...]:
        """Return native object-label identity fields in addition to payload metadata."""
        return (
            *ObjectLabelValue.object_label_semantic_identity(self),
            ("object_name", self.name),
            ("dimensions", self.dimensions),
            ("source_image_name", self.source_image_name),
        )

    def object_label_dense_projection_identity(
        self,
    ) -> tuple[tuple[str, Hashable], ...]:
        """Return native dense-projection identity fields for label caches."""
        return (
            *ObjectLabelValue.object_label_dense_projection_identity(self),
            ("object_name", self.name),
            ("dimensions", self.dimensions),
            ("source_image_name", self.source_image_name),
        )

    def record_as_object_label_set(self, recorder: Any, spec: Any) -> ObjectLabelSet:
        del recorder, spec
        return self
