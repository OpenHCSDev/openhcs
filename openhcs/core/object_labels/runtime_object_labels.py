"""Nominal runtime object-label values and transformations."""

from __future__ import annotations
from openhcs.core.object_labels.label_declarations import (
    ObjectLabelRepresentation,
    ObjectLabelVariant,
)
from openhcs.core.object_labels.object_label_domain_strategies import ObjectLabelIdDomainStrategy
from openhcs.core.object_labels.object_label_storage import (
    ObjectLabelData,
    ObjectLabelSetReplacementStrategy,
    ObjectLabelStorageStrategy,
    object_label_dense_array,
    object_label_project_plane,
    object_label_project_planes,
    object_label_validate_plane_count,
)
from openhcs.core.object_labels.runtime_object_label_domains import (
    ObjectLabelDomainDeclaration,
    PlaneLabelScope,
    PreserveSourceObjectLabelDomainDeclaration,
)
from openhcs.core.payload.runtime_plane_projection import NoPlaneAxis
from openhcs.core.payload.runtime_plane_projection import RuntimeSlicePlaneAxis

from abc import ABC
from collections.abc import (
    Callable,
    Hashable,
    Mapping,
    MutableMapping,
    Sequence,
)
from dataclasses import dataclass, field, replace
from types import MappingProxyType
from typing import Any, ClassVar, Self, cast

import numpy as np
from openhcs.core.source.source_provenance_requirements import (
    SourceImageProvenanceAddressRequirement,
    SourceImageProvenancePlaneCountRequirement,
)

from openhcs.core.payload import runtime_image_values
from openhcs.core.artifacts.payloads import ArrayPayloadShape
from openhcs.core.object_labels.runtime_object_label_domains import (
    ObjectLabelDomain,
    ObjectLabelDomainMetadata,
    ObjectLabelDomainMetadataStrategy,
)


from openhcs.core.payload.runtime_plane_projection import (
    RuntimePlaneAxisProjector,
    RuntimePlaneAxisValueProjection,
    RuntimePlaneOutputProjection,
    RuntimeSliceIdentityProjectableValue,
)
from openhcs.core.object_labels.runtime_sparse_labels import (
    SparseIJVLabelRows,
)
from openhcs.core.source.source_image_provenance import (
    SourceImageProvenance,
    SourceImageProvenanceFields,
)
from openhcs.core.source.source_spatial_domain import (
    SourceSpatialDomain,
    SourceSpatialDomainFields,
)

from openhcs.core.payload.runtime_image_values import (
    RuntimeSliceProjectionDeclarationError,
)
from openhcs.core.artifacts.payloads import PayloadShape
from openhcs.core.payload.runtime_plane_projection import RuntimePlaneAxis
from openhcs.core.source.source_spatial_domain_adapters import SourceSpatialDomainAdapter
from openhcs.core.source.source_voxel_spacing import SourceVoxelSpacing

_PRESERVE_PLANE_AXIS = object()


class FinalLabels(ObjectLabelVariant):
    """The object set's labels after every edit its producer made."""

    name = "final"

    @classmethod
    def handle_variant_labels(cls, owner):
        return owner.labels

    @classmethod
    def require_auxiliary_variant(cls) -> None:
        raise ValueError("Final labels are carried as labels, not as a variant.")


ObjectLabelVariants = Mapping[type[ObjectLabelVariant], "ObjectLabelData"]


def ordered_label_variants(
    variants: ObjectLabelVariants,
) -> MappingProxyType:
    """Freeze declared variants in name order, rejecting the final labels."""
    for variant in variants:
        if not (isinstance(variant, type) and issubclass(variant, ObjectLabelVariant)):
            raise TypeError(
                f"Object-label variants are keyed by ObjectLabelVariant classes, got {variant!r}."
            )
        variant.require_auxiliary_variant()
    return MappingProxyType(
        {variant: variants[variant] for variant in sorted(variants, key=lambda v: v.name)}
    )


@dataclass(frozen=True)
class ObjectLabelVariantData:
    """Final object labels and the variants a domain declared beside them."""

    labels: ObjectLabelData
    variants: ObjectLabelVariants = field(default_factory=lambda: MappingProxyType({}))

    def __post_init__(self) -> None:
        object.__setattr__(self, "variants", ordered_label_variants(self.variants))

    @property
    def shape(self) -> tuple[int, ...] | None:
        return ObjectLabelStorageStrategy.for_value(self.labels).label_shape(self.labels)

    @property
    def dtype(self) -> Any:
        return self.labels.dtype

    def validate_plane_count(self, plane_count: int, context: str) -> None:
        object_label_validate_plane_count(
            self.labels, plane_count=plane_count, context=context,
        )

    @classmethod
    def compatible_replacement(
        cls,
        source: ObjectLabelValue,
        labels: ObjectLabelData,
    ) -> ObjectLabelVariantData:
        """Return replacement labels with source variants that still match."""
        source_variants = source.variant_data
        storage_authority = ObjectLabelStorageStrategy.for_value(source)
        matching = {
            variant: storage_authority.matching_variant(
                source,
                source_variants.variant_labels(variant),
                labels,
            )
            for variant in source_variants.present_variants[1:]
        }
        return cls(
            labels=labels,
            variants={
                variant: data for variant, data in matching.items() if data is not None
            },
        )

    @property
    def present_variants(self) -> tuple[type[ObjectLabelVariant], ...]:
        """Final labels first, then each declared variant in name order."""
        return (FinalLabels, *self.variants)

    def variant_labels(
        self,
        variant: type[ObjectLabelVariant],
    ) -> ObjectLabelData | None:
        """Return one variant's labels, or None when this object set lacks it."""
        return variant.handle_variant_labels(self)

    def labels_for_variant(
        self,
        variant: type[ObjectLabelVariant],
    ) -> ObjectLabelData:
        """Return one variant's labels, standing in the final labels when absent."""
        labels = self.variant_labels(variant)
        return self.labels if labels is None else labels

    def same_arrays_as(self, other: ObjectLabelVariantData) -> bool:
        """Return whether both carry the identical array for every variant."""
        return self.present_variants == other.present_variants and all(
            self.variant_labels(variant) is other.variant_labels(variant)
            for variant in self.present_variants
        )

    @classmethod
    def variant_is_present(
        cls,
        variant: type[ObjectLabelVariant],
        payloads: Sequence[ObjectLabelVariantData],
    ) -> bool:
        """Return whether a variant has material data in any payload."""
        return any(variant in payload.present_variants for payload in payloads)

    def with_labels(self, labels: ObjectLabelData) -> ObjectLabelVariantData:
        """Return these variants with replacement final labels."""
        return ObjectLabelVariantData(
            labels=labels,
            variants={
                variant: self.variant_labels(variant)
                for variant in self.present_variants[1:]
            },
        )

    def project(
        self,
        projector: Callable[[ObjectLabelData], ObjectLabelData],
    ) -> ObjectLabelVariantData:
        """Project every present variant through the same label operation."""
        return ObjectLabelVariantData(
            labels=projector(self.labels),
            variants={
                variant: projector(self.variant_labels(variant))
                for variant in self.present_variants[1:]
            },
        )

    def validate_representation(
        self,
        *,
        representation: ObjectLabelRepresentation,
        value_label: str,
    ) -> None:
        """Validate final and optional variants before admitting a label carrier."""
        label_data = self.labels
        if isinstance(label_data, ObjectLabelValue):
            raise TypeError(
                f"{value_label}.labels requires label data, not another "
                "ObjectLabelValue. Pass its variant_data explicitly instead."
            )
        final_authority = ObjectLabelStorageStrategy.for_value(label_data)
        final_authority.validate_representation(
            label_data,
            representation=representation,
            value_label=value_label,
        )
        for variant_type in self.present_variants[1:]:
            variant = self.variant_labels(variant_type)
            variant_name = f"{variant_type.name} labels"
            variant_authority = ObjectLabelStorageStrategy.for_value(variant)
            variant_authority.validate_representation(
                variant,
                representation=representation,
                value_label=f"{value_label} {variant_name}",
            )
            if variant_authority.matching_variant(variant, variant, label_data) is None:
                raise ValueError(
                    f"{value_label} {variant_name} shape "
                    f"{variant_authority.label_shape(variant)!r} does not match "
                    f"final labels shape {final_authority.label_shape(label_data)!r}."
                )

    def in_representation(
        self,
        representation: ObjectLabelRepresentation,
    ) -> ObjectLabelVariantData:
        """Normalize every present variant through one declared representation."""
        return self.project(
            ObjectLabelSetReplacementStrategy.for_enum_member(
                representation
            ).replacement_labels
        )

    def project_runtime_slice(
        self,
        *,
        slice_index: int,
        slice_count: int,
    ) -> ObjectLabelVariantData:
        """Project every present variant onto one runtime slice."""
        return self.project_plane(
            plane_axis=RuntimeSlicePlaneAxis,
            plane_index=slice_index,
            plane_count=slice_count,
        )

    def project_plane(
        self,
        *,
        plane_axis: type[RuntimePlaneAxis],
        plane_index: int,
        plane_count: int,
    ) -> ObjectLabelVariantData:
        """Project every present variant onto one declared label plane."""
        return self.project(
            lambda labels: self.project_label_data_plane(
                labels,
                plane_axis=plane_axis,
                plane_index=plane_index,
                plane_count=plane_count,
            )
        )

    def project_planes(
        self, plane_indices: tuple[int, ...], *, plane_count: int,
    ) -> ObjectLabelVariantData:
        """Project each variant through the same ordered plane selection."""
        return self.project(
            lambda labels: object_label_project_planes(
                labels, plane_indices, plane_count=plane_count,
            )
        )

    @staticmethod
    def project_label_data_plane(
        labels: ObjectLabelData,
        *,
        plane_axis: type[RuntimePlaneAxis],
        plane_index: int,
        plane_count: int,
    ) -> ObjectLabelData:
        """Project one object-label variant through nominal plane semantics."""
        return object_label_project_plane(
            labels,
            plane_index,
            plane_count=plane_count,
        )


@dataclass(kw_only=True)
class ObjectLabelValue(
    SourceImageProvenanceFields,
    SourceSpatialDomainFields,
    ObjectLabelDomainMetadata,
    runtime_image_values.ImagePayload,
    RuntimeSliceIdentityProjectableValue,
    ABC,
):
    """Nominal object-label carrier with dense labels and domain metadata."""

    payload_shape: ClassVar[type[PayloadShape]] = ArrayPayloadShape
    variant_data: ObjectLabelVariantData

    def validate_admitted(self) -> None:
        """Override in subclasses that need admission validation."""
    representation: ObjectLabelRepresentation
    domain: ObjectLabelDomain
    plane_axis: type[RuntimePlaneAxis]
    parent_image_source_voxel_spacing: SourceVoxelSpacing

    def object_label_domain(self) -> ObjectLabelDomain:
        return self.domain

    def build_dense_label_value(
        self,
        labels: ObjectLabelData,
        *,
        declared_domain: ObjectLabelDomain,
        representation: ObjectLabelRepresentation | None,
        source_spatial_domain: SourceSpatialDomain | None,
        default_builder,
    ) -> ObjectLabelValue:
        del default_builder
        return self.with_replacement_labels(
            labels,
            representation=representation,
            domain=declared_domain,
            source_spatial_domain=source_spatial_domain,
        )

    def materialization_plane_projection(
        self,
    ) -> RuntimePlaneAxisValueProjection | None:
        return self.declared_plane_projection()

    def measurement_object_row_identity(
        self,
        declared_identity: MeasurementObjectRowIdentity,
    ) -> MeasurementObjectRowIdentity:
        """Project declared row identity through this label value's domain scope."""
        return self.domain.scope.measurement_object_row_identity(declared_identity)

    @property
    def labels(self) -> ObjectLabelData:
        return self.variant_data.labels

    @property
    def shape(self) -> Any:
        return self.variant_data.shape

    @property
    def ndim(self) -> int:
        return len(self.shape)

    @property
    def dtype(self) -> Any:
        return self.variant_data.dtype

    def __array__(self, dtype: Any | None = None) -> Any:
        return np.asarray(self.labels, dtype=dtype)

    @property
    def data(self) -> np.ndarray:
        """Return dense categorical pixels for image-domain consumers."""
        return object_label_dense_array(self)

    def array_payload_data(self) -> Any:
        return self.labels

    def with_data(self, data: Any) -> Self:
        return self.with_labels(data)

    def __getitem__(self, key: Any) -> Any:
        return self.labels[key]

    def __len__(self) -> int:
        return len(self.labels)

    def variant_labels(
        self, variant: type[ObjectLabelVariant],
    ) -> ObjectLabelData | None:
        """Return one declared label variant, or None when absent."""
        return self.variant_data.variant_labels(variant)

    @property
    def metadata(self) -> runtime_image_values.ImagePayloadMetadata:
        """Return image-domain metadata carried by this object-label value."""

        return runtime_image_values.ImagePayloadMetadata(
            source_provenance=self.source_provenance,
            source_spatial_domain=self.source_spatial_domain,
            source_voxel_spacing=self.parent_image_source_voxel_spacing,
            plane_axis=self.plane_axis,
        )

    def measurement_reference_image(self) -> runtime_array_values.RuntimeArrayData:
        """Return an image payload in this value's exact object-label domain."""

        labels = object_label_dense_array(self)
        domain_strategy = self.object_label_domain().scope
        metadata = self.metadata.with_source_provenance(
            domain_strategy.measurement_reference_source_provenance(self)
        )
        return metadata.payload_with(
            np.zeros(labels.shape, dtype=np.float32),
        )

    def declared_plane_projection(self) -> RuntimePlaneAxisValueProjection | None:
        """Return the exact runtime plane axis declared by this label value."""
        domain = self.object_label_domain()
        return domain.scope.value_projection(self)

    def debug_value_facts(
        self,
        plane_projector: RuntimePlaneAxisProjector | None,
    ) -> tuple[list[str], RuntimePlaneAxisValueProjection | None]:
        domain = self.object_label_domain()
        facts: list[str] = [
            f"representation={self.representation.value!r}",
            f"domain_scope={domain.scope.name!r}",
            f"declared_object_count={domain.declared_object_count!r}",
            f"declared_object_id_count={len(domain.declared_object_ids)}",
            f"declared_object_plane_count={len(domain.declared_object_id_domains)}",
            f"source_plane_count={self.source_provenance.source_plane_count}",
            f"source_image_name_count={len(self.source_image_names)}",
        ]
        projection = self.declared_plane_projection()
        facts.extend(
            (
                f"declared_plane_axis={self.plane_axis.name!r}",
                f"declared_cardinality={None if projection is None else projection.axis_size!r}",
            )
        )
        array_facts, _ = self.debug_array_facts()
        facts.extend(array_facts)
        return facts, projection

    def measurement_planes(self) -> tuple[ObjectLabelValue, ...]:
        """Return values projected through the declared label-plane domain."""
        return self.object_label_domain().scope.declared_measurement_planes(self)

    def measurement_plane_domains(self) -> tuple[tuple[int, ...], ...]:
        """Return object-ID domains in declared measurement-plane order."""
        domain = self.object_label_domain()
        return domain.scope.plane_domains(
            self,
            domain=domain,
        )

    def runtime_slice_projection(self) -> RuntimePlaneAxisValueProjection | None:
        """Return the declared plane projection when its planes are runtime slices."""
        projection = self.declared_plane_projection()
        if projection is not None:
            return projection.axis.for_one_plane_per_runtime_slice_runtime_slice_projection(projection)
        return None

    def runtime_slice_plane_count(self) -> int | None:
        """Return the declared runtime-slice plane count, when present."""
        projection = self.runtime_slice_projection()
        return None if projection is None else projection.axis_size

    def for_runtime_slice(self, slice_index: int) -> ObjectLabelValue:
        """Return the labels of one runtime slice; other label values are unchanged."""
        projection = self.runtime_slice_projection()
        if projection is None:
            return self
        return self.value_for_slice(projection.selected_plane(slice_index))

    # -- RuntimeSliceProjectableValue -------------------------------------

    @property
    def declared_plane_axis(self) -> type[RuntimePlaneAxis]:
        return self.plane_axis

    def _slice_axis_runtime_slice_count(self) -> int | None:
        return self._declared_runtime_slice_count()

    def _declared_runtime_slice_count(self) -> int:
        plane_count = self.declared_plane_count()
        if plane_count is None:

            raise RuntimeSliceProjectionDeclarationError(
                "Runtime-slice object labels have no nominal plane-stack contract."
            )
        return plane_count

    def value_for_slice(
        self, context: RuntimePlaneAxisValueProjection
    ) -> ObjectLabelValue:
        if self.plane_axis is not context.axis:
            return self
        plane_count = self.declared_plane_count()
        if plane_count is None:

            raise RuntimeSliceProjectionDeclarationError(
                "Object labels have no nominal plane-stack contract for their "
                f"declared {context.axis.name!r} axis."
            )
        if plane_count != context.axis_size:
            raise ValueError(
                "Object-label runtime plane-axis cardinality mismatch: "
                f"declared {plane_count!r}, execution requires {context.axis_size}."
            )
        source_plane_count = self.source_provenance.source_plane_count
        if source_plane_count not in (0, context.axis_size):
            raise ValueError(
                "Object-label source provenance must be absent or exactly match "
                f"the declared plane axis: {source_plane_count} != {context.axis_size}."
            )
        return self.project_source_plane(context.require_plane_index())

    def aligned_value(self, resolver: Any) -> Any:
        slice_count = self.runtime_slice_plane_count()
        projected: ObjectLabelValue = self
        if slice_count is not None:
            if slice_count != resolver.projection_axis.axis_size:
                raise ValueError(
                    "Runtime-slice object-label cardinality must exactly match the "
                    f"declared projection axis: {slice_count} != "
                    f"{resolver.projection_axis.axis_size}."
                )
            projected = self.value_for_slice(resolver.projection_axis)
        return resolver.resolve_source_spatial_value(projected)

    def project_declared_source(self, source_image_name: str) -> ObjectLabelValue:
        """Object labels keep their context; image-axis projection does not apply."""
        del source_image_name
        return self

    def spatial_adapter(
        self,
        *,
        source_shape_override_yx: tuple[int, int] | None = None,
    ) -> Any:
        """Place every label variant in this value's source domain."""

        return ObjectLabelPayloadSourceSpatialDomainAdapter(
            self, source_shape_override_yx=source_shape_override_yx,
        )

    # -- derived image outputs ------------------------------------------------

    def can_contextualize_output_plane(self) -> bool:
        """Whether this volume label source can bind an output's undeclared plane axis."""
        return self.metadata.plane_axis.can_contextualize_label_output_plane(self)

    def requires_output_plane_contextualization(
        self,
        output: runtime_image_values.ImagePayload,
        plane_projection: RuntimePlaneOutputProjection,
    ) -> bool:
        """A volume label source binds an output's undeclared plane axis, even at depth one."""
        del output
        return plane_projection.requires_label_output_plane_contextualization(self)

    def contextualize_image_output(
        self,
        output: runtime_image_values.ImagePayload,
        plane_projection: RuntimePlaneOutputProjection,
    ) -> runtime_image_values.ImagePayload:
        """Project an image rendered from these labels onto the invocation plane axis."""
        source_metadata = self.metadata
        if source_metadata.persists_whole_image():
            return source_metadata.derive_payload(self, output)
        return plane_projection.contextualize_label_image_output(self, output)

    def object_label_output(
        self,
        source: Any,
        plane_projection: RuntimePlaneAxisValueProjection | None,
        *,
        build_request_cls: type | None = None,
    ) -> ObjectLabelValue:
        """Keep this label domain, filling missing source-image context from ``source``."""
        del plane_projection, build_request_cls
        return self.with_source_image_context(source).with_parent_image_context(source)

    def alignment_slices(self) -> tuple[Any, ...]:
        slice_count = self.runtime_slice_plane_count()
        if slice_count is None:
            return (self,)
        projection = RuntimePlaneAxisValueProjection.preserve(
            axis=RuntimeSlicePlaneAxis, axis_size=slice_count,
        )
        return tuple(
            self.value_for_slice(projection.selected_plane(index))
            for index in range(slice_count)
        )

    def declared_plane_count(self) -> int | None:
        """Return this value's validated plane-scoped label cardinality."""
        return self.domain.scope.declared_plane_count(self)

    def validate_source_alignment(self, label_name: str) -> None:
        """Validate source-addressable provenance for every declared label plane."""
        self.domain.scope.validate_source_alignment(self, label_name)

    def _validate_plane_source_alignment(self, label_name: str) -> None:
        plane_count = self.declared_plane_count()
        if plane_count is None:
            raise ValueError(
                f"Plane-scoped object labels {label_name!r} require a declared "
                "object-label plane stack."
            )
        SourceImageProvenancePlaneCountRequirement(
            provenance=self.source_provenance,
            expected_count=plane_count,
            label_name=label_name,
        ).validate()
        for plane_index in range(plane_count):
            SourceImageProvenanceAddressRequirement(
                provenance=self.source_provenance.for_source_plane(plane_index),
                label_name=label_name,
                plane_index=plane_index,
            ).validate()

    @property
    def source_image_name(self) -> str | None:
        """Return the semantic source image name when this carrier has one."""
        return None

    @property
    def source_aliases(self) -> tuple[str, ...]:
        """Return source-binding aliases carried by this object-label value."""
        aliases = tuple(
            dict.fromkeys(alias for alias in self.source_image_names if alias)
        )
        if aliases:
            return aliases
        source_image_name = self.source_image_name
        return () if source_image_name is None else (source_image_name,)

    @property
    def dimensions(self) -> tuple[str, ...]:
        """Return schema dimensions carried by native object-label values."""
        return ()

    def with_variants(
        self,
        variants: ObjectLabelVariantData,
        *,
        representation: ObjectLabelRepresentation | None = None,
        domain: ObjectLabelDomain | None = None,
        source_provenance: SourceImageProvenance | None = None,
        source_spatial_domain: SourceSpatialDomain | None = None,
        parent_image_source_voxel_spacing: SourceVoxelSpacing | None = None,
        plane_axis: type[RuntimePlaneAxis] | object = _PRESERVE_PLANE_AXIS,
    ) -> Self:
        """Return this nominal carrier with exact replacement label semantics."""
        selected_representation = (
            self.representation if representation is None else representation
        )
        selected_domain = self.domain if domain is None else domain
        selected_plane_axis = (
            selected_domain.scope.value_plane_axis(self.plane_axis)
            if plane_axis is _PRESERVE_PLANE_AXIS
            else plane_axis
        )
        normalized_variants = variants.in_representation(selected_representation)
        return self.replace_fields(
            variant_data=normalized_variants,
            representation=selected_representation,
            domain=selected_domain,
            source_provenance=(
                self.source_provenance
                if source_provenance is None
                else source_provenance
            ),
            source_spatial_domain=(
                self.source_spatial_domain
                if source_spatial_domain is None
                else source_spatial_domain
            ),
            parent_image_source_voxel_spacing=(
                self.parent_image_source_voxel_spacing
                if parent_image_source_voxel_spacing is None
                else parent_image_source_voxel_spacing
            ),
            plane_axis=selected_plane_axis,
        )

    def with_replacement_labels(
        self,
        labels: ObjectLabelData,
        *,
        representation: ObjectLabelRepresentation | None = None,
        domain: ObjectLabelDomain | None = None,
        source_spatial_domain: SourceSpatialDomain | None = None,
    ) -> Self:
        """Return compatible replacement labels in this nominal carrier."""
        return self.with_variants(
            ObjectLabelVariantData.compatible_replacement(self, labels),
            representation=representation,
            domain=domain,
            source_spatial_domain=source_spatial_domain,
        )

    def with_labels(
        self,
        labels: ObjectLabelData,
        *,
        variants: ObjectLabelVariants = MappingProxyType({}),
    ) -> ObjectLabelValue:
        """Return this carrier's metadata with replacement labels."""
        return self.with_variants(ObjectLabelVariantData(labels, variants))

    def with_projected_plane(
        self,
        labels: ObjectLabelData,
        plane_index: int,
        *,
        variants: ObjectLabelVariants = MappingProxyType({}),
    ) -> ObjectLabelValue:
        """Return one selected label plane with projected domain metadata."""
        return self.with_variants(
            ObjectLabelVariantData(labels, variants),
            domain=object_label_domain_for_projected_label_plane(self, plane_index),
            source_provenance=self.source_provenance.for_source_plane(plane_index),
            plane_axis=NoPlaneAxis,
        )

    def with_measurement_labels(self, labels: ObjectLabelData) -> Self:
        """Return measurement-time labels in this value's declared domain."""
        variants = ObjectLabelVariantData.compatible_replacement(self, labels)
        self.domain.scope.for_ids_per_plane_with_measurement_labels(self, variants, object_label_validate_plane_count)
        if (
            variants.same_arrays_as(self.variant_data)
        ):
            return self
        return self.with_variants(variants)

    def project_source_plane(
        self,
        plane_index: int,
        *,
        labels: ObjectLabelData | None = None,
    ) -> Self:
        """Return measurement labels projected from one declared source plane."""
        plane_count = self.declared_plane_count()
        if plane_count is None:
            raise ValueError(
                "Source-plane measurement projection requires plane-scoped labels."
            )
        if plane_index < 0 or plane_index >= plane_count:
            raise IndexError(plane_index)
        variants = self.variant_data.project_plane(
            plane_axis=self.plane_axis,
            plane_index=plane_index,
            plane_count=plane_count,
        )
        if labels is not None:
            variants = variants.with_labels(labels)
        return self.with_variants(
            variants,
            domain=object_label_domain_for_projected_label_plane(self, plane_index),
            source_provenance=self.source_provenance.for_source_plane(plane_index),
            plane_axis=NoPlaneAxis,
        )

    def with_plane_projection(
        self,
        plane_indices: Sequence[int],
    ) -> ObjectLabelValue:
        """Return the ordered subset of planes selected by component scope."""
        normalized_indices = tuple(int(index) for index in plane_indices)
        if not normalized_indices:
            raise ValueError("Object-label plane projection cannot be empty.")
        plane_count = self.declared_plane_count()
        if plane_count is None:
            raise ValueError("Object-label plane projection requires a plane stack.")
        invalid_indices = tuple(
            index for index in normalized_indices if index < 0 or index >= plane_count
        )
        if invalid_indices:
            raise IndexError(
                "Object-label plane projection indices must be within "
                f"0..{plane_count - 1}; got {invalid_indices!r}."
            )
        if normalized_indices == tuple(range(plane_count)):
            return self
        metadata = self.metadata.for_source_planes(
            normalized_indices
        )
        variants = self.variant_data.project_planes(
            normalized_indices, plane_count=plane_count,
        )
        return self.with_variants(
            variants,
            domain=self.object_label_domain().project_planes(normalized_indices),
            source_provenance=metadata.source_provenance,
        )

    def with_runtime_slice_identity(
        self,
        *,
        slice_index: int,
        slice_count: int,
    ) -> Self:
        """Return this object-label carrier stamped with execution-slice identity."""
        del slice_index, slice_count
        return self

    def normalize_object_label_metadata(
        self,
        value_label: str,
    ) -> ObjectLabelRepresentation:
        """Normalize shared object-label domain and provenance fields."""
        self.representation = ObjectLabelRepresentation(
            self.representation,
        )
        self.domain.scope.for_ids_per_plane_normalize_object_label_metadata(
            self, value_label
        )
        self.normalize_source_spatial_domain_fields()
        self.normalize_source_provenance_fields()
        ObjectLabelStorageStrategy.for_value(self).validate_representation(
            self,
            representation=self.representation,
            value_label=value_label,
        )
        return self.representation

    def runtime_slice_domain(
        self,
        *,
        slice_index: int,
        slice_count: int,
        plane_indices: tuple[int, ...] | None = None,
    ) -> ObjectLabelDomain:
        """Return the object-id domain represented by one runtime slice."""
        domain = self.object_label_domain()
        if plane_indices is not None:
            return domain.project_planes(plane_indices)
        return domain.project_slice(slice_index, slice_count)

    def object_label_source_spatial_domain(self) -> SourceSpatialDomain:
        """Return this value's source-image coordinate domain."""
        return self.source_spatial_domain.with_value_name(
            runtime_image_values.OBJECT_LABEL_SOURCE_SPATIAL_VALUE_NAME,
        )

    def apply_source_spatial_coordinate_offset(
        self,
        feature_values: MutableMapping[str, np.ndarray],
        *,
        x_fields: Sequence[str],
        y_fields: Sequence[str],
        local_offset_yx: tuple[int, int] = (0, 0),
    ) -> None:
        """Project local object-coordinate feature arrays into source-image XY."""
        source_origin = self.object_label_source_spatial_domain().origin_yx
        origin_yx = source_origin if source_origin is not None else (0, 0)
        offset_y = int(origin_yx[0]) + int(local_offset_yx[0])
        offset_x = int(origin_yx[1]) + int(local_offset_yx[1])
        if offset_x:
            for field in x_fields:
                if field in feature_values:
                    feature_values[field] = (
                        np.asarray(feature_values[field], dtype=float) + offset_x
                    )
        if offset_y:
            for field in y_fields:
                if field in feature_values:
                    feature_values[field] = (
                        np.asarray(feature_values[field], dtype=float) + offset_y
                    )

    def object_label_semantic_identity(self) -> tuple[tuple[str, Hashable], ...]:
        """Return the declared semantic identity for label-domain batching."""
        source_spatial_domain = self.object_label_source_spatial_domain()
        return (
            ("carrier", (type(self).__module__, type(self).__qualname__)),
            ("representation", self.representation),
            ("domain", self.object_label_domain()),
            ("plane_axis", self.plane_axis),
            ("source_provenance", self.source_provenance.equality_identity),
            (
                "source_spatial_domain",
                (
                    source_spatial_domain.origin_yx,
                    source_spatial_domain.source_shape_yx,
                    repr(source_spatial_domain.fill_value),
                    source_spatial_domain.value_name,
                ),
            ),
        )

    def object_label_dense_projection_identity(
        self,
    ) -> tuple[tuple[str, Hashable], ...]:
        """Return label identity for caches that already hold aligned dense data."""
        return (
            ("carrier", (type(self).__module__, type(self).__qualname__)),
            ("representation", self.representation),
            ("domain", self.object_label_domain()),
            ("plane_axis", self.plane_axis),
            ("source_provenance", self.source_provenance.equality_identity),
        )

    def with_source_image_context(
        self, image: runtime_array_values.RuntimeArrayData
    ) -> Self:
        """Return this object-label value with missing provenance filled from image."""
        metadata = image.metadata
        return self.with_variants(
            self.variant_data,
            source_provenance=object_label_source_context_provenance(self, image),
            source_spatial_domain=(
                self.object_label_source_spatial_domain().with_missing_from(
                    metadata.object_label_source_spatial_domain()
                )
            ),
        )

    def with_parent_image_context(
        self,
        image: runtime_array_values.RuntimeArrayData,
    ) -> ObjectLabelValue:
        """Return this value with missing CellProfiler parent-image spacing filled."""
        parent_spacing = self.parent_image_source_voxel_spacing.with_missing_from(
            image.metadata.source_voxel_spacing
        )
        return self.with_variants(
            self.variant_data,
            parent_image_source_voxel_spacing=parent_spacing,
        )

    def for_value_object_label_artifact_profile_fields(self, source_component_metadata):
        """Handle value presence for object_label_artifact_profile_fields."""
        if self.source_component_metadata is not None:
            return dict(self.source_component_metadata)
        return source_component_metadata

    def handle_cellprofiler_profile_payload_fields(self):
        return ObjectLabelStorageStrategy.for_value(self).label_shape(self)

    def dense_label_array(self) -> Any:
        return object_label_dense_array(self)

    def source_payload_for_label_projection(
        self,
        source_payload: Any,
        *,
        raw_labels: Any,
        dense_array_fn: Callable[[Any], Any],
    ) -> Any:
        del raw_labels, dense_array_fn
        return source_payload

    def projected_label_output(
        self,
        projected_payload: Any,
    ) -> Any:
        return projected_payload

    def variant_data_for_source_context(
        self,
        source_payload: Any,
        request_labels: Any,
        raw_labels: Any,
        replacement_fn: Callable[[Any, Any], Any],
    ) -> Any:
        del source_payload, request_labels, raw_labels, replacement_fn
        return self.variant_data

    def object_label_semantic_identity_items(self) -> tuple[tuple[str, Hashable], ...]:
        return (("object_labels", self.object_label_semantic_identity()),)

    def object_measurement_batch_group_key(
        self,
        object_spec: Any,
    ) -> tuple[Hashable, ...] | None:
        return (
            ("object_artifact", object_spec.ref()),
            ("object_labels", self.object_label_semantic_identity()),
        )

    def prepare_batch_object_intensity_labels(
        self,
        *,
        image_data: Any,
        slice_index: int | None,
        prepared_labels_cls: Any,
    ) -> Any:
        return self.plane_axis.prepare_batch_object_intensity_labels(
            labels=self,
            image_data=image_data,
            slice_index=slice_index,
            prepared_labels_cls=prepared_labels_cls,
        )

    def prepared_measurement_row_identity(self, identity_value: Any) -> Any:
        return identity_value

    def object_label_parent_voxel_spacing(self) -> SourceVoxelSpacing:
        return self.parent_image_source_voxel_spacing

    def object_label_runtime_slice_plane_count(self) -> int | None:
        return self.runtime_slice_plane_count()

    def resolve_label_execution_mode(self, default: Any) -> Any:
        return self.object_label_domain().scope.resolve_image_execution_mode(default)


def object_label_source_context_provenance(
    label: ObjectLabelValue,
    image: runtime_array_values.RuntimeArrayData,
) -> SourceImageProvenance:
    """Merge image provenance into labels without reviving stale stack axes."""
    label_provenance = label.source_provenance
    image_provenance = image.metadata.source_provenance
    return label.domain.scope.for_ids_per_plane_object_label_source_context_provenance(label, image, label_provenance, image_provenance)


@dataclass(kw_only=True)
class ObjectLabelMetadataFields:
    """Shared representation, domain, plane axis, and voxel spacing for object labels."""

    representation: ObjectLabelRepresentation = ObjectLabelRepresentation.DENSE_LABELS
    domain: ObjectLabelDomain = field(default_factory=ObjectLabelDomain)
    plane_axis: type[RuntimePlaneAxis] = NoPlaneAxis
    parent_image_source_voxel_spacing: SourceVoxelSpacing = field(
        default_factory=SourceVoxelSpacing
    )


@dataclass(slots=True)
class ObjectLabelPayload(ObjectLabelMetadataFields, ObjectLabelValue):
    """Dense object labels plus optional semantic label variants."""

    def __post_init__(self, *source_provenance_values: object) -> None:
        self.absorb_explicit_source_provenance(source_provenance_values)
        self.normalize_object_label_metadata(type(self).__name__)

ObjectLabelValueBuildSource = (
    ObjectLabelValue | ObjectLabelDomainMetadata | ObjectLabelData
)

ObjectLabelMeasurementSource = ObjectLabelValue | ObjectLabelData


class ObjectLabelDataDomainMetadataStrategy(ObjectLabelDomainMetadataStrategy):
    """Dense and sparse label data declares no independent identity domain."""

    value_type = (np.ndarray, SparseIJVLabelRows)

    def object_label_domain(self, value: object) -> ObjectLabelDomain:
        del value
        return ObjectLabelDomain()


class ObjectLabelValueIdDomainStrategy(ObjectLabelIdDomainStrategy):
    """Extract present object IDs from nominal object-label values."""

    value_type = ObjectLabelValue

    def present_ids(self, labels: Any) -> tuple[int, ...]:
        label_value = cast(ObjectLabelValue, labels)
        return ObjectLabelIdDomainStrategy.for_value(label_value.labels).present_ids(
            label_value.labels
        )


class ObjectLabelValueStorageStrategy(ObjectLabelStorageStrategy):
    """ObjectLabelValue delegates storage behavior to its label-data authority."""

    value_type = ObjectLabelValue

    @staticmethod
    def label_data(labels: object) -> ObjectLabelData:
        label_value = cast(ObjectLabelValue, labels)
        if isinstance(label_value.labels, ObjectLabelValue):
            raise TypeError(
                f"{type(label_value).__name__}.labels requires label data, not "
                "another ObjectLabelValue. Pass its variant_data explicitly instead."
            )
        return label_value.labels

    def storage_representation(self, labels: object) -> ObjectLabelRepresentation:
        label_data = self.label_data(labels)
        return ObjectLabelStorageStrategy.for_value(label_data).storage_representation(
            label_data
        )

    def dense_data(
        self,
        labels: object,
        *,
        source_spatial_shape_yx: tuple[int, int] | None,
    ) -> np.ndarray:
        del source_spatial_shape_yx
        label_value = cast(ObjectLabelValue, labels)
        label_data = self.label_data(label_value)
        return ObjectLabelStorageStrategy.for_value(label_data).dense_data(
            label_data,
            source_spatial_shape_yx=label_value.source_spatial_domain.source_shape_yx,
        )

    def rendering_layers(
        self, labels: object, *, source_spatial_shape_yx: tuple[int, int] | None,
    ) -> tuple[np.ndarray, ...]:
        del source_spatial_shape_yx
        value = cast(ObjectLabelValue, labels)
        data = self.label_data(value)
        return ObjectLabelStorageStrategy.for_value(data).rendering_layers(
            data, source_spatial_shape_yx=value.source_spatial_shape_yx,
        )

    def sparse_ijv_rows(self, labels: object) -> SparseIJVLabelRows:
        label_data = self.label_data(labels)
        return ObjectLabelStorageStrategy.for_value(label_data).sparse_ijv_rows(
            label_data
        )

    def axis_centers(
        self, labels: object, *, domain: Sequence[int]
    ) -> tuple[tuple[np.ndarray, ...], np.ndarray]:
        label_data = self.label_data(labels)
        return ObjectLabelStorageStrategy.for_value(label_data).axis_centers(
            label_data, domain=domain
        )

    def stack_planes(
        self,
        labels: Sequence[object],
        memory_type: str,
    ) -> ObjectLabelData:
        label_data = tuple(self.label_data(value) for value in labels)
        if not label_data:
            raise ValueError("Object-label plane stacking requires values.")
        return ObjectLabelStorageStrategy.for_value(label_data[0]).stack_planes(
            label_data,
            memory_type,
        )

    def validate_representation(
        self,
        labels: object,
        *,
        representation: ObjectLabelRepresentation,
        value_label: str,
    ) -> None:
        label_value = cast(ObjectLabelValue, labels)
        label_value.variant_data.validate_representation(
            representation=representation,
            value_label=value_label,
        )

    def validate_plane_count(
        self,
        labels: object,
        *,
        plane_count: int,
        context: str,
    ) -> None:
        label_data = self.label_data(labels)
        ObjectLabelStorageStrategy.for_value(label_data).validate_plane_count(
            label_data,
            plane_count=plane_count,
            context=context,
        )

    def project_planes(
        self,
        labels: object,
        plane_indices: tuple[int, ...],
    ) -> ObjectLabelData:
        label_data = self.label_data(labels)
        return ObjectLabelStorageStrategy.for_value(label_data).project_planes(
            label_data,
            plane_indices,
        )

    def project_plane(
        self,
        labels: object,
        plane_index: int,
    ) -> ObjectLabelData:
        label_data = self.label_data(labels)
        return ObjectLabelStorageStrategy.for_value(label_data).project_plane(
            label_data,
            plane_index,
        )

    def matching_variant(
        self,
        payload: object,
        variant: object,
        labels: object,
    ) -> object | None:
        del payload
        return ObjectLabelStorageStrategy.for_value(variant).matching_variant(
            variant,
            variant,
            labels,
        )

    def label_shape(self, labels: object) -> tuple[int, ...] | None:
        return cast(ObjectLabelValue, labels).variant_data.shape

    def build_dense_label_value(
        self,
        source: object,
        labels: ObjectLabelData,
        *,
        declared_domain: Any,
        representation: ObjectLabelRepresentation | None,
        source_spatial_domain: Any,
        default_builder: Callable[[], Any],
    ) -> ObjectLabelValue:
        return cast(ObjectLabelValue, source).build_dense_label_value(
            labels,
            declared_domain=declared_domain,
            representation=representation,
            source_spatial_domain=source_spatial_domain,
            default_builder=default_builder,
        )


@dataclass(frozen=True)
class ObjectLabelPayloadSourceSpatialDomainAdapter(SourceSpatialDomainAdapter):
    """Source-domain adapter for object-label payload values."""

    value: ObjectLabelValue
    source_shape_override_yx: tuple[int, int] | None = None

    @property
    def array(self) -> Any:
        return object_label_dense_array(self.value)

    @property
    def domain(self) -> SourceSpatialDomain:
        return self.value.object_label_source_spatial_domain().with_missing_from(
            SourceSpatialDomain(source_shape_yx=self.source_shape_override_yx)
        )

    @property
    def spatial_axes_yx(self) -> tuple[int, int]:
        array = np.asarray(self.array)
        axes = self.value.metadata.spatial_axes_yx(array)
        if axes is None:
            raise ValueError(
                "Object-label source-spatial payloads require two declared "
                f"spatial axes, got shape {array.shape!r}."
            )
        return axes

    def dense_variant(self, labels: object) -> object:
        """Materialize one label variant through its nominal object-label carrier."""
        variant = self.value.with_labels(labels)
        return object_label_dense_array(variant)

    def value_in_payload_domain(
        self,
        target: SourceSpatialDomainAdapter,
    ) -> ObjectLabelValue:
        """Project every label variant into another declared payload domain."""
        target_domain = replace(
            self.domain,
            origin_yx=target.payload_domain.origin_yx,
            source_shape_yx=target.payload_domain.source_shape_yx,
        )
        variants = self.value.variant_data.project(
            lambda labels: target.extract_source_array(
                self.domain.materialize(
                    self.dense_variant(labels),
                    spatial_axes_yx=self.spatial_axes_yx,
                ),
                spatial_axes_yx=self.spatial_axes_yx,
            )
        )
        return self.value.with_variants(
            variants,
            source_spatial_domain=target_domain,
            representation=ObjectLabelRepresentation.DENSE_LABELS,
        )


PlaneLabelScope.register_label_plane_operations(
    project_plane=object_label_project_plane,
    validate_plane_count=object_label_validate_plane_count,
)


def object_label_value_with_dense_labels(
    source: ObjectLabelValueBuildSource,
    labels: ObjectLabelData,
    *,
    domain_declaration: ObjectLabelDomainDeclaration | None = None,
    representation: ObjectLabelRepresentation | None = None,
    source_spatial_domain: SourceSpatialDomain | None = None,
) -> ObjectLabelValue:
    """Build transformed object labels preserving the source value category."""
    if domain_declaration is None:
        domain_declaration = PreserveSourceObjectLabelDomainDeclaration()
    declared_domain = domain_declaration.declared_domain(source, labels)

    def _build_default_payload() -> ObjectLabelPayload:
        return ObjectLabelPayload(
            variant_data=ObjectLabelVariantData(labels=labels),
            domain=declared_domain,
            representation=(
                ObjectLabelRepresentation.DENSE_LABELS
                if representation is None
                else representation
            ),
        )

    return ObjectLabelStorageStrategy.for_value(source).build_dense_label_value(
        source,
        labels,
        declared_domain=declared_domain,
        representation=representation,
        source_spatial_domain=source_spatial_domain,
        default_builder=_build_default_payload,
    )


def object_label_domain_for_projected_label_plane(
    source: ObjectLabelValue,
    plane_index: int,
) -> ObjectLabelDomain:
    """Return the payload-domain object IDs carried by one selected plane."""
    domain = source.object_label_domain()
    return domain.scope.projected_label_plane_domain(domain, plane_index)


