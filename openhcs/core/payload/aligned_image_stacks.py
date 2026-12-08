from __future__ import annotations

from _thread import LockType
from collections.abc import Callable, Iterator, Sequence
from dataclasses import InitVar, dataclass, field, fields
from threading import Lock
from typing import Any, ClassVar, Mapping

import numpy as np
from arraybridge import ArrayGeometry, MemoryType, detect_memory_type
from arraybridge.devices import HOST, Device

from openhcs.core.artifacts.plans import ArtifactSpecRef
from openhcs.core.object_labels.object_label_storage import object_label_project_plane
from openhcs.core.object_labels.runtime_object_labels import (
    ObjectLabelMeasurementSource,
    ObjectLabelValue,
)
from openhcs.core.payload.aligned_image_contexts import (
    AlignedImageSliceContext,
    ImagePayloadBundleContext,
    ImagePayloadStackComposition,
    PlaneSliceStackFields,
)
from openhcs.core.payload.runtime_array_values import RuntimeArrayData, array_geometry
from openhcs.core.payload.runtime_image_values import (
    ImagePayload,
    ImagePayloadMetadata,
    ImagePayloadSliceProjector,
    owned_runtime_value,
    stack_image_payloads,
)
from openhcs.core.payload.runtime_plane_projection import (
    NoPlaneAxis,
    RuntimePlaneAxis,
    RuntimePlaneAxisValueProjection,
    RuntimePlaneOutputProjection,
    RuntimeSlicePlaneAxis,
    SourceBindingPlaneAxis,
)
from openhcs.core.payload.runtime_slice_alignment import RuntimeSliceAlignedValueSet
from openhcs.core.payload.runtime_slice_memory import (
    runtime_slice_stack_geometry,
    stack_runtime_slices,
    unplanned_device,
)
from openhcs.core.payload.runtime_slice_projection import RuntimeSliceProjection
from openhcs.core.source.source_image_provenance import SourceImageProvenance
from openhcs.core.source.source_spatial_domain import SourceSpatialDomainAdapter


@dataclass(frozen=True)
class AlignedImageStackKwargResolver:
    """Materialize one kwarg for a specific aligned image-stack slice."""

    projection_axis: RuntimePlaneAxisValueProjection
    reference_payload: Any | None = None

    def resolve(self, value: Any) -> Any:

        return RuntimeSliceProjection.aligned_value(value, self)

    def resolve_source_spatial_value(self, value: Any) -> Any:
        """Project a nominal value into the declared reference payload domain."""
        if self.reference_payload is None:
            return value
        metadata = ImagePayload.of(self.reference_payload).metadata
        source_shape = metadata.source_spatial_domain.source_shape_yx
        if source_shape is None:
            return value
        adapter = SourceSpatialDomainAdapter.for_value(
            value,
            source_shape_override_yx=source_shape,
        )
        reference = SourceSpatialDomainAdapter.for_value(self.reference_payload)
        if adapter is None or reference is None:
            return value
        return adapter.value_in_payload_domain(reference)


@dataclass(slots=True)
class ImagePayloadSliceStack(ImagePayloadStackComposition, ImagePayload):
    """Shared slice storage, projection, and publication for image stacks."""

    slices: tuple[Any, ...]
    slice_contexts: tuple[AlignedImageSliceContext, ...] = ()
    @classmethod
    def from_output_slices(
        cls,
        slices: Sequence[Any],
        *,
        memory_type: str,
        plane_axis: type[RuntimePlaneAxis],
    ) -> ProducedImageStack:
        """Wrap produced image slices as a stack without allocating its pixels."""
        return ProducedImageStack(
            tuple(slices), memory_type=memory_type, plane_axis=plane_axis,
        )

    @property
    def metadata(self) -> ImagePayloadMetadata:
        return ImagePayloadMetadata.compose(
            self.composition_payloads,
            mode=self.composition_metadata_mode,
            source_metadata=self.composition_source_metadata(),
        )

    @property
    def shape(self) -> tuple[int, ...]:
        return runtime_slice_stack_geometry(
            tuple(array_geometry(payload) for payload in self.composition_payloads)
        ).shape

    @property
    def ndim(self) -> int:
        return len(self.shape)

    @property
    def dtype(self) -> Any:
        return self.compose().data.dtype

    def __array__(self, dtype: Any | None = None, copy: bool | None = None) -> Any:
        data = np.asarray(self.array_payload_data(), dtype=dtype)
        return data.copy() if copy else data

    def __getitem__(self, key: Any) -> Any:
        return self.array_payload_data()[key]

    def __len__(self) -> int:
        return len(self.slices)

    @property
    def data(self) -> Any:
        return self.compose().data

    @property
    def geometry(self) -> ArrayGeometry:
        return ArrayGeometry(self.shape)

    @property
    def mask(self) -> Any | None:
        return self.compose().mask

    def array_payload_data(self) -> Any:
        return self.compose().data

    def with_data(self, data: Any) -> Any:
        return self.metadata.payload_with(data, self.compose().mask)

    @property
    def composition_payloads(self) -> tuple[Any, ...]:
        return self.slices

    @property
    def projected_output_composition_mode(self) -> type[RuntimePlaneAxis]:
        """Declare the outer runtime axis retained by projected output members."""
        return self.composition_metadata_mode

    def runtime_slice_count(self) -> int | None:
        return len(self.slices)

    def alignment_slices(self) -> tuple[Any, ...]:
        return self.slices

    def map_slices(self, transform: Any) -> ImagePayloadSliceStack:
        return self.with_slices(tuple(transform(image_slice) for image_slice in self.slices))

    def stored_slices(self) -> tuple[Any, ...]:
        return self.slices

    def output_slices(self) -> tuple[Any, ...]:
        return tuple(output for output, _context in self.projected_output_slices())

    def full_stack_value(self) -> Any:
        return self.compose()

    def _selects_outer_aligned_slice(
        self, context: RuntimePlaneAxisValueProjection
    ) -> bool:
        return context.axis is self.composition_metadata_mode

    def value_for_slice(self, context: RuntimePlaneAxisValueProjection) -> Any:
        if self._selects_outer_aligned_slice(context):
            return self.aligned_slice(
                context.require_plane_index(),
                context.axis_size,
            )

        projected_slices = tuple(
            RuntimeSliceProjection.value_for_slice(image_slice, context)
            for image_slice in self.slices
        )
        if all(
            projected is image_slice
            for projected, image_slice in zip(projected_slices, self.slices, strict=True)
        ):
            return self
        return self.with_slices(projected_slices)

    def plane_axis_for_output_context(
        self, context: AlignedImageSliceContext,
    ) -> type[RuntimePlaneAxis]:
        """An explicitly aligned stack declares its outer runtime-slice domain."""
        return RuntimeSlicePlaneAxis

    def attach_main_output_contexts(
        self,
        projected: tuple[tuple[Any, Any], ...],
        scope: Any,
        matching_files: Sequence[str],
    ) -> tuple[tuple[Any, Any], ...]:
        """Each slice already carries its own declared output surface context."""
        del scope, matching_files
        return projected

    def resolve_passed_through_records(
        self,
        scope: Any,
        matching_files: Sequence[str],
        num_outputs: int,
    ) -> tuple[Any, ...] | None:
        """Declared output surfaces never pass through prior producer qualifiers."""
        del scope, matching_files, num_outputs
        return None

    def qualify_output_identity(
        self,
        output_identity: Any,
        output_context: Any,
        passthrough_identity: Any,
    ) -> Any:
        """Qualify declared non-anonymous output surfaces by their output key."""
        return output_context.qualify_output_identity(
            output_identity, passthrough_identity
        )

    def main_output_slices(
        self, unstack: Any,
    ) -> tuple[tuple[Any, AlignedImageSliceContext | None], ...]:
        del unstack
        return tuple(self.projected_output_slices())

    def output_stack_copy(
        self,
        projected_outputs: Sequence[tuple[Any, AlignedImageSliceContext | None]],
        *,
        memory_type: str,
        device: Device,
    ) -> RuntimeArrayData | None:
        return self.copy_projected_output_stack(
            projected_outputs, memory_type=memory_type, device=device,
        )

    def __post_init__(self) -> None:
        # Producers hand over bare arrays and payloads alike; members are payloads.
        self.slices = tuple(ImagePayload.of(image_slice) for image_slice in self.slices)
        self.slice_contexts = tuple(self.slice_contexts)
        if not self.slices:
            raise ValueError(f"{type(self).__name__}.slices cannot be empty.")
        if self.slice_contexts and len(self.slice_contexts) != len(self.slices):
            raise ValueError(
                f"{type(self).__name__}.slice_contexts must be empty or match slices; "
                f"got {len(self.slice_contexts)} context(s) for {len(self.slices)} slice(s)."
            )

    def slice_source_spatial_adapter(
        self,
        slice_index: int,
    ) -> SourceSpatialDomainAdapter | None:
        """Return the typed source-domain adapter for one execution slice."""
        return SourceSpatialDomainAdapter.for_value(self.slices[slice_index])

    def first_slice_source_spatial_adapter(self) -> SourceSpatialDomainAdapter | None:
        """Return the typed source-domain adapter for the first execution slice."""
        return self.slice_source_spatial_adapter(0)

    def aligned_slice(self, slice_index: int, slice_count: int) -> Any:
        """Return this aligned runtime value in an outer aligned slice context."""
        if len(self.slices) != slice_count:
            raise ValueError(
                "Nested aligned image stack cardinality must exactly match the "
                f"declared outer axis: {len(self.slices)} != {slice_count}."
            )
        return self.slices[slice_index]

    def with_slices(self, slices: Sequence[Any]) -> ImagePayloadSliceStack:
        """Replace payload slices while preserving the concrete alignment owner."""

        return type(self)(tuple(slices), self.slice_contexts)

    def copied(
        self, *, memory_type: str, device: Device,
    ) -> ImagePayloadSliceStack:
        """Retain aligned member domains while copying them into independent buffers."""
        return self.with_slices(
            tuple(
                payload.copied(memory_type=memory_type, device=device)
                for payload in self.slices
            )
        )

    def projected_output_slices(
        self,
    ) -> Iterator[tuple[Any, AlignedImageSliceContext | None]]:
        """Project each output once together with its declaration-owned context."""
        contexts = self.slice_contexts or (None,) * len(self.slices)
        for payload, context in zip(self.slices, contexts, strict=True):
            if payload.metadata.persists_whole_image():
                yield payload, context
            else:
                for output_slice in payload.alignment_slices():
                    yield output_slice, context

    def copy_projected_output_stack(
        self,
        projected_outputs: Sequence[tuple[Any, AlignedImageSliceContext | None]],
        *,
        memory_type: str,
        device: Device,
    ) -> RuntimeArrayData | None:
        """Prepare an independent output buffer in this owner's declared domain."""
        payloads = tuple(payload for payload, _context in projected_outputs)
        return self.projected_output_composition_mode.copy_projected_output_stack(
            self,
            projected_outputs,
            payloads,
            memory_type,
            device,
            ImagePayloadBundleContext,
            stack_image_payloads,
        )

    def output_values_for_artifact_specs(
        self,
        declared_specs: tuple[ArtifactSpec, ...],
    ) -> dict[ArtifactSpecRef, Any]:
        """Bind one complete declared main-flow roster to exact slice contexts."""

        if not self.slice_contexts:
            raise ValueError(
                "Multiple declared output specs require exact AlignedImageStack "
                "slice contexts; positional slice order is not artifact identity."
            )

        specs_by_context = {
            (spec.name, spec.artifact_type.value): spec for spec in declared_specs
        }
        if len(specs_by_context) != len(declared_specs):
            raise ValueError("Declared output specs contain duplicate named contexts.")
        resolved: dict[ArtifactSpecRef, Any] = {}
        for payload, context in zip(
            self.slices,
            self.slice_contexts,
            strict=True,
        ):
            if context.output_kind != AlignedImageSliceContext.MAIN_FLOW_OUTPUT_KIND:
                raise ValueError(
                    "Declared-output AlignedImageStack contains a non-main-flow slice "
                    f"context: {context!r}."
                )
            context_key = (context.output_key, context.artifact_kind)
            spec = specs_by_context.get(context_key)
            if spec is None:
                raise ValueError(
                    "Declared-output AlignedImageStack context is not declared by the "
                    f"callable ABI: {context!r}."
                )
            ref = spec.ref()
            if ref in resolved:
                raise ValueError(
                    "Declared-output AlignedImageStack contains duplicate context for "
                    f"{ref!r}."
                )
            resolved[ref] = payload
        missing = tuple(
            spec.ref() for spec in declared_specs if spec.ref() not in resolved
        )
        if missing:
            raise ValueError(
                "Declared-output AlignedImageStack does not carry every declared output: "
                f"{missing!r}."
            )
        return resolved

    def output_payload(
        self,
        artifact_ref: ArtifactSpecRef,
    ) -> Any | None:
        """Return the payload carried for one exact compiled artifact ref."""

        if not self.slice_contexts:
            return None
        matches = tuple(
            payload
            for payload, context in zip(
                self.slices,
                self.slice_contexts,
                strict=True,
            )
            if context.matches_artifact_ref(artifact_ref)
        )
        if len(matches) > 1:
            raise ValueError(
                "Aligned image stack carries duplicate main-flow output context "
                f"for {artifact_ref!r}."
            )
        return matches[0] if matches else None

    def restore_masked_planes(self, masked_planes: tuple[Any, ...]) -> Any:
        if len(masked_planes) != len(self.slices):
            raise ValueError(
                "Aligned image result cardinality must exactly match its owner: "
                f"{len(masked_planes)} != {len(self.slices)}."
            )
        return self.with_slices(masked_planes)


@dataclass(slots=True)
class AlignedImageStack(ImagePayloadSliceStack):
    """Per-runtime-slice bundles of separately bound image inputs or outputs."""

    @property
    def composition_metadata_mode(self) -> type[RuntimePlaneAxis]:
        return RuntimeSlicePlaneAxis

    @property
    def invocation_plane_axis(self) -> type[RuntimePlaneAxis]:
        """An aligned stack is invoked once per outer runtime slice."""
        return RuntimeSlicePlaneAxis

    def slice_source_provenances(self) -> tuple[SourceImageProvenance, ...]:
        return tuple(value.scalar_source_provenance() for value in self.slices)

    def aligned_slice_for_composition(self, slice_index: int) -> ImagePayload:
        return self.slices[slice_index]

    def scalar_source_provenance(self) -> SourceImageProvenance:
        """Collapse the inner image bundle's source topology into one slice's sources."""
        metadata = tuple(value.metadata for value in self.slices)
        provenances = tuple(
            fields.plane_axis.composed_source_provenance(fields.source_provenance)
            for fields in metadata
        )
        provenance = SourceImageProvenance.bundle(
            provenances,
            scalar_sources=tuple(fields.source_provenance for fields in metadata),
            preserve_single_topology=(
                len(metadata) == 1
                and metadata[0].plane_axis.one_plane_per_source_binding
            ),
        )
        return (
            provenance.with_runtime_planes_as_contributors()
            .with_common_scalar_identity_from_planes()
        )

    def owns_complete_source_context(
        self, plane_projection: RuntimePlaneAxisValueProjection | None,
    ) -> bool:
        """Each aligned member already carries its own source context."""
        del plane_projection
        return True

    def fill_source_context_from(self, source: ImagePayload) -> ImagePayload:
        """Aligned stacks keep their own per-slice source context."""
        del source
        return self

    def contextualize_from_source(
        self,
        source: ImagePayload,
        plane_projection: RuntimePlaneOutputProjection,
    ) -> ImagePayload:
        """Aligned stacks keep their own per-slice source context."""
        del source, plane_projection
        return self

    def contextualize_image_output(
        self,
        output: ImagePayload,
        plane_projection: RuntimePlaneOutputProjection,
    ) -> ImagePayload:
        """Aligned multi-source inputs are their outputs' source context already."""
        del plane_projection
        return output

    def aligned_value(self, resolver: AlignedImageStackKwargResolver) -> Any:
        """Bind this stack's slice for the resolver's outer aligned slice."""
        return resolver.resolve(
            self.aligned_slice(
                resolver.projection_axis.require_plane_index(),
                resolver.projection_axis.axis_size,
            )
        )

    def composition_payload_metadata(
        self, metadata: ImagePayloadMetadata
    ) -> ImagePayloadMetadata:
        """Inner image bundles contribute provenance, not an outer slice axis."""
        metadata = super(AlignedImageStack, self).composition_payload_metadata(metadata)
        return metadata.with_source_provenance(
            metadata.source_provenance.with_runtime_planes_as_contributors()
        )

    is_aligned_image_stack: ClassVar[bool] = True

    def handle_validate_aligned_stack(self, slice_count, labels: ObjectLabelMeasurementSource | RuntimeSliceAlignedValueSet, label_payload: ObjectLabelValue | None):
        """Dispatch behavior for validate_aligned_stack."""
        return owned_runtime_value(labels).aligned_stack_label_slices(
            slice_count,
            label_payload=label_payload,
            project_plane=object_label_project_plane,
        )

    def stacked_measurement_pixels(self) -> Any:
        return np.stack(
            tuple(np.asarray(slice_payload.data) for slice_payload in self.slices),
            axis=0,
        )

    def project_main_flow_input(
        self,
        spec: Any,
        *,
        primary_image_inputs: tuple[Any, ...],
    ) -> Any:
        if self.slice_contexts:
            payload = self.output_payload(spec.ref())
            if payload is None:
                raise ValueError(
                    "Aligned main-flow payload does not carry callable input "
                    f"{spec.ref()!r}; carried contexts are "
                    f"{self.slice_contexts!r}."
                )
            return payload
        return super().project_main_flow_input(
            spec,
            primary_image_inputs=primary_image_inputs,
        )

    def project_stack_broadcast_source(
        self,
        source_ref: Any,
        *,
        module_name: str,
    ) -> Any:
        if self.slice_contexts:
            payload = self.output_payload(source_ref)
            if payload is None:
                raise ValueError(
                    f"{module_name} current main flow does not carry declared "
                    f"stack-broadcast source {source_ref!r}."
                )
            return payload
        return super().project_stack_broadcast_source(
            source_ref,
            module_name=module_name,
        )

    def parameter_edge_values(self, edge_count: int) -> tuple[Any, ...] | None:
        if edge_count > 1:
            return self.slices
        return super().parameter_edge_values(edge_count)

    def validate_measurement_plane_projection(
        self,
        plane_projection: RuntimePlaneAxisValueProjection,
    ) -> RuntimePlaneAxisValueProjection | None:
        aligned_projection = RuntimeSliceProjection.preserved_context_for_value(self)
        if aligned_projection is None or not plane_projection.matches_aligned_projection(
            aligned_projection
        ):
            raise ValueError(
                "Aligned measurement image runtime plane projection changed "
                f"during alignment: {aligned_projection!r} != "
                f"{plane_projection!r}."
            )
        return plane_projection

    def merge_named_image_outputs(
        self,
        replacement: Any,
        outputs: Any,
    ) -> Any:
        if not self.slice_contexts:
            return replacement
        return ImagePayload.of(replacement).merge_into_aligned_stack(self, outputs)

    def canonical_return_output_slices(
        self,
        *,
        canonical_specs: tuple[Any, ...],
        function_name: str,
        plane_projection: RuntimePlaneAxisValueProjection | None = None,
        slice_value_for_plane: Callable[[Any, RuntimePlaneAxisValueProjection], Any],
    ) -> tuple[Any, ...] | None:
        del canonical_specs, function_name, plane_projection, slice_value_for_plane
        if self.slice_contexts:
            return None
        return self.slices

    def measurement_source_spatial_adapter(self) -> SourceSpatialDomainAdapter | None:
        return self.first_slice_source_spatial_adapter()

    def source_projected_for_measurement(
        self,
        projection: RuntimePlaneAxisValueProjection,
    ) -> AlignedImageStack:
        return self.with_slices(
            tuple(
                image_slice.source_projected_for_measurement(projection)
                for image_slice in self.slices
            )
        )

    def projected_for_measurement_label_plane(
        self,
        projection: RuntimePlaneAxisValueProjection,
    ) -> ImagePayload | None:
        del projection
        return None

    def validate_slice_aligned_measurement_labels(
        self,
        labels: RuntimeSliceAlignedValueSet,
    ) -> RuntimeSliceAlignedValueSet:
        if labels.slice_count != len(self.slices):
            raise ValueError(
                "Runtime-slice-aligned labels must match the aligned image "
                f"count: {labels.slice_count} != {len(self.slices)}."
            )
        return labels

    def align_measurement_labels(
        self,
        labels: ObjectLabelMeasurementSource | RuntimeSliceAlignedValueSet,
        *,
        label_payload: ObjectLabelValue | None = None,
    ) -> ObjectLabelMeasurementSource | RuntimeSliceAlignedValueSet:
        if label_payload is not None:
            payload = label_payload
            if len(self.slices) == 1 and payload.declared_plane_count() is None:
                return labels
            if payload.runtime_slice_plane_count() != len(self.slices):
                raise ValueError(
                    "AlignedImageStack measurement images require labels with a "
                    "declared plane-scoped runtime-slice axis."
                )
            return labels
        if len(self.slices) == 1:
            return labels
        raise ValueError(
            "AlignedImageStack measurement images require labels with a "
            "declared plane-scoped runtime-slice axis."
        )

    def object_label_measurement_reference(
        self,
        label_payload: ObjectLabelValue,
        request: object,
        adapter_fn: Callable[[ImagePayload], SourceSpatialDomainAdapter | None],
    ) -> ImagePayload:
        del request, adapter_fn
        if label_payload.runtime_slice_plane_count() == len(self.slices):
            return self
        return label_payload.measurement_reference_image()

    def validate_measurement_alignment(
        self,
        labels: ObjectLabelMeasurementSource | RuntimeSliceAlignedValueSet,
        *,
        label_payload: ObjectLabelValue | None,
        validate_dense_pair: Callable[..., None],
    ) -> None:
        label_slices = self.handle_validate_aligned_stack(
            len(self.slices),
            labels,
            label_payload,
        )
        for image_slice, label_slice in zip(
            self.slices,
            label_slices,
            strict=True,
        ):
            validate_dense_pair(
                image_slice,
                label_slice,
                label_payload=label_payload,
            )


@dataclass(kw_only=True, slots=True)
class ProducedImageStack(ImagePayloadSliceStack, PlaneSliceStackFields):
    """Borrowed produced image slices, composed once into one dense buffer.

    Produced pixels retain their literal values and heterogeneous numeric dtype
    promotion, unlike input bundles which reconcile intensity domains. Producer
    references may change pixels before realization, matching borrowed PURE3D
    publication. After composition the slices are views of that buffer.
    """

    source_metadata: InitVar[ImagePayloadMetadata | None] = None
    _metadata: ImagePayloadMetadata = field(init=False, repr=False)
    _composed_payload: RuntimeArrayData | None = field(default=None, init=False, repr=False)
    _realization_lock: LockType = field(
        default_factory=Lock, init=False, repr=False, compare=False,
    )

    def __post_init__(self, source_metadata: ImagePayloadMetadata | None) -> None:
        super(ProducedImageStack, self).__post_init__()
        MemoryType(self.memory_type)
        data_geometry = runtime_slice_stack_geometry(
            tuple(payload.data for payload in self.slices)
        )
        masks = tuple(payload.mask for payload in self.slices)
        present_masks = tuple(mask for mask in masks if mask is not None)
        if present_masks and len(present_masks) != len(masks):
            raise ValueError("Cannot aggregate a mix of masked and unmasked image payloads.")
        self._metadata = (
            ImagePayloadMetadata.compose(
                self.slices,
                mode=self.plane_axis,
                source_metadata=source_metadata,
            )
            if source_metadata is None else source_metadata
        )
        if self._metadata.plane_axis is not self.plane_axis:
            raise ValueError("Produced image metadata must retain its declared plane axis.")
        shared_mask = (
            self._shared_image_mask(present_masks, data_geometry) if present_masks else None
        )
        mask_geometry = (
            array_geometry(shared_mask)
            if shared_mask is not None else (
                runtime_slice_stack_geometry(present_masks) if present_masks else None
            )
        )
        if mask_geometry is not None and not self._metadata.mask_domain(
            data_geometry
        ).accepts(mask_geometry.shape):
            raise ValueError(
                "MaskedImagePayload.mask shape must match the image spatial "
                f"domain; got mask {mask_geometry.shape!r} for image {data_geometry.shape!r}."
            )

    @property
    def metadata(self) -> ImagePayloadMetadata:
        return self._metadata

    @property
    def composition_metadata_mode(self) -> type[RuntimePlaneAxis]:
        return self.plane_axis

    @property
    def dtype(self) -> Any:
        return np.result_type(
            *(
                MemoryType(detect_memory_type(payload.data))
                .library.dtype_name(payload.data.dtype)
                for payload in self.slices
            )
        )

    def plane_axis_for_output_context(
        self, context: AlignedImageSliceContext,
    ) -> type[RuntimePlaneAxis]:
        return self.plane_axis

    def _non_slice_axis_runtime_slice_count(self) -> int | None:
        return RuntimeSliceProjection.slice_count_from_values(self.slices)

    def _slice_axis_runtime_slice_count(self) -> int | None:
        return len(self.slices)

    def with_metadata(self, metadata: ImagePayloadMetadata) -> Any:
        if self._composed_payload is not None or not metadata.matches_stack_layout(
            self._metadata, self.plane_axis
        ):
            return super(ProducedImageStack, self).with_metadata(metadata)
        slices = tuple(
            metadata.for_leading_source_plane(index).payload_with(
                payload.data, payload.mask,
            )
            for index, payload in enumerate(self.slices)
        )
        return type(self)(
            slices, self.slice_contexts, memory_type=self.memory_type,
            plane_axis=self.plane_axis, source_metadata=metadata,
        )

    def normalize_intensity_payload(
        self, *, dtype: Any = None, channel_index: int = 0,
    ) -> Any:
        if self._metadata.normalization_dtype(self.dtype, dtype) is None:
            return self
        return self._metadata.normalize_intensity_payload(
            self.compose(), dtype=dtype, channel_index=channel_index,
        )

    def _shared_image_mask(
        self, masks: tuple[Any, ...], data_geometry: ArrayGeometry,
    ) -> Any | None:
        first = masks[0]
        if all(mask is first for mask in masks) and self._metadata.mask_domain(
            data_geometry
        ).accepts(array_geometry(first).shape):
            return first
        return None

    @property
    def mask(self) -> Any | None:
        if self._composed_payload is not None:
            return self._composed_payload.mask
        masks = tuple(payload.mask for payload in self.slices)
        if masks[0] is None:
            return None
        shared = self._shared_image_mask(masks, self.geometry)
        return shared if shared is not None else self.compose().mask

    def _materialized_image_mask(self) -> Any | None:
        masks = tuple(payload.mask for payload in self.slices)
        if masks[0] is None:
            return None
        shared = self._shared_image_mask(masks, self.geometry)
        return shared if shared is not None else stack_runtime_slices(
            masks, self.memory_type, unplanned_device(self.memory_type),
        )

    def __getstate__(self) -> dict[str, Any]:
        """Transport one pixel representation, never dense data plus slice copies."""
        with self._realization_lock:
            state = {
                declaration.name: getattr(self, declaration.name)
                for declaration in fields(self)
            }
            del state["_realization_lock"]
            if self._composed_payload is not None:
                del state["slices"]
            return state

    def __setstate__(self, state: dict[str, Any]) -> None:
        for name, value in state.items():
            setattr(self, name, value)
        self._realization_lock = Lock()
        if self._composed_payload is not None:
            self._retain_composed_slices()

    def _retain_composed_slices(self) -> None:
        data = self._composed_payload.data
        mask = self._composed_payload.mask
        projector = ImagePayloadSliceProjector(mask, self._metadata)
        self.slices = tuple(
            projector.payload_for_slice(data[index], index)
            for index in range(data.shape[0])
        )

    def with_slices(self, slices: Sequence[Any]) -> ProducedImageStack:
        return type(self)(
            tuple(slices), self.slice_contexts,
            memory_type=self.memory_type, plane_axis=self.plane_axis,
        )

    def copied(
        self, *, memory_type: str, device: Device,
    ) -> ProducedImageStack:
        """Snapshot produced pixels directly into one dense buffer.

        Input isolation and dense realization share one allocation. Copying
        each borrowed member first would make placement stack those independent
        copies into a second buffer, including a second copy of every mask.
        """
        data = stack_runtime_slices(
            tuple(payload.data for payload in self.slices),
            memory_type, device,
        )
        masks = tuple(payload.mask for payload in self.slices)
        mask = None
        if masks[0] is not None:
            shared = self._shared_image_mask(masks, self.geometry)
            mask = (
                stack_runtime_slices(masks, memory_type, device)
                if shared is None else stack_runtime_slices(
                    (shared,), memory_type, device,
                )[0]
            )
        metadata = self._metadata.replace_fields()
        copied = type(self)(
            self.slices, self.slice_contexts, memory_type=memory_type,
            plane_axis=self.plane_axis, source_metadata=metadata,
        )
        copied._composed_payload = metadata.payload_with(data, mask)
        copied._retain_composed_slices()
        return copied

    def compose(
        self, *, memory_type: str | None = None, device: Device = HOST,
    ) -> Any:
        with self._realization_lock:
            if self._composed_payload is None:
                data = stack_runtime_slices(
                    tuple(payload.data for payload in self.slices),
                    self.memory_type, unplanned_device(self.memory_type),
                )
                self._composed_payload = self._metadata.payload_with(
                    data, self._materialized_image_mask(),
                )
                self._retain_composed_slices()
        if memory_type is None:
            return self._composed_payload
        target = MemoryType(memory_type)
        data = self._composed_payload.data
        source = MemoryType(detect_memory_type(data))
        if source is target and source.library.device_of(data) == device:
            return self._composed_payload
        mask = self._composed_payload.mask
        return self._metadata.payload_with(
            source.library.convert_to(data, target.library, device),
            None if mask is None else MemoryType(detect_memory_type(mask)).library.convert_to(
                mask, target.library, device,
            ),
        )


@dataclass(slots=True)
class ImageOutputBundle(AlignedImageStack):
    """Named main-flow image outputs sharing one invocation context."""

    @property
    def composition_payloads(self) -> tuple[Any, ...]:
        return tuple(
            context.contextualize_image_payload(payload)
            for payload, context in zip(self.slices, self.slice_contexts, strict=True)
        )

    @property
    def composition_metadata_mode(self) -> type[RuntimePlaneAxis]:
        return SourceBindingPlaneAxis

    @property
    def projected_output_composition_mode(self) -> type[RuntimePlaneAxis]:
        """Flatten declared inner runtime planes, retaining other named image domains."""
        if any(
            payload.metadata.plane_axis.one_plane_per_runtime_slice
            for payload in self.slices
        ):
            return RuntimeSlicePlaneAxis
        if len(self.slices) == 1:
            return NoPlaneAxis
        return self.composition_metadata_mode

    def plane_axis_for_output_context(
        self, context: AlignedImageSliceContext,
    ) -> type[RuntimePlaneAxis]:
        """Resolve a named output's own inner plane axis before slice projection."""
        payloads = tuple(
            payload for payload, declared_context in zip(self.slices, self.slice_contexts, strict=True)
            if declared_context == context
        )
        if len(payloads) != 1:
            raise ValueError(
                "Named image output context requires exactly one payload: "
                f"{context!r}; found {len(payloads)}."
            )
        return payloads[0].metadata.plane_axis

    def composition_payload_metadata(
        self, metadata: ImagePayloadMetadata
    ) -> ImagePayloadMetadata:
        """Named output surfaces remain source-binding planes, not runtime slices."""
        return metadata

    def inner_runtime_slice_count(self) -> int | None:
        """Return the runtime-slice count the named outputs themselves declare."""

        return RuntimeSliceProjection.slice_count_from_values(self.slices)

    def runtime_slice_count(self) -> int | None:
        inner_slice_count = self.inner_runtime_slice_count()
        return len(self.slices) if inner_slice_count is None else inner_slice_count

    def _selects_outer_aligned_slice(
        self, context: RuntimePlaneAxisValueProjection
    ) -> bool:
        return (
            context.axis is self.composition_metadata_mode
            and self.inner_runtime_slice_count() is None
        )

    def primary_input_payload_for_edge(
        self,
        spec_ref: Any,
        *,
        edge_count: int,
    ) -> Any:
        del edge_count
        return self.output_payload(spec_ref)

    def retained_primary_input_payloads(
        self,
        payloads: tuple[Any, ...],
    ) -> tuple[Any, ...]:
        del payloads
        return ()

    def merge_into_aligned_stack(
        self,
        current_image: Any,
        outputs: Any,
    ) -> Any:
        if len(self.slices) != len(outputs):
            raise ValueError(
                "Recorded image main-flow output count must match its active "
                f"compiled plans: {len(self.slices)} != {len(outputs)}."
            )
        slices = list(current_image.slices)
        contexts = list(current_image.slice_contexts)
        for (output_plan, _spec), output_slice, output_context in zip(
            outputs,
            self.slices,
            self.slice_contexts,
            strict=True,
        ):
            source_ref = output_plan.source_context_source()
            if source_ref is None:
                return self
            source_indices = tuple(
                index
                for index, context in enumerate(contexts)
                if context.matches_artifact_ref(source_ref)
            )
            if len(source_indices) > 1:
                raise ValueError(
                    "Named main-flow carrier has duplicate exact source context "
                    f"for {source_ref!r}."
                )
            if len(source_indices) == 1:
                slices[source_indices[0]] = output_slice
                contexts[source_indices[0]] = output_context
            else:
                slices.append(output_slice)
                contexts.append(output_context)
        return ImageOutputBundle(tuple(slices), tuple(contexts))

    def __post_init__(self) -> None:
        super(ImageOutputBundle, self).__post_init__()
        if not self.slice_contexts:
            raise ValueError(
                "ImageOutputBundle requires one named context per image output."
            )
        for context in self.slice_contexts:
            context.require_named_context(
                "ImageOutputBundle requires one named context per image output."
            )

    def align_measurement_labels(
        self,
        labels: ObjectLabelMeasurementSource | RuntimeSliceAlignedValueSet,
        *,
        label_payload: ObjectLabelValue | None = None,
    ) -> ObjectLabelMeasurementSource | RuntimeSliceAlignedValueSet:
        del label_payload
        return labels

    def handle_validate_aligned_stack(self, slice_count, labels: ObjectLabelMeasurementSource | RuntimeSliceAlignedValueSet, label_payload: ObjectLabelValue | None):
        return (labels,) * slice_count


def aligned_image_stack_kwargs(
    kwargs: Mapping[str, Any],
    slice_index: int,
    slice_count: int,
    reference_payload: Any | None = None,
) -> dict[str, Any]:
    """Slice runtime-array kwargs alongside an aligned image stack."""
    resolver = AlignedImageStackKwargResolver(
        projection_axis=RuntimePlaneAxisValueProjection.from_selected_plane(
            axis=RuntimeSlicePlaneAxis,
            plane_index=slice_index,
            axis_size=slice_count,
        ),
        reference_payload=reference_payload,
    )
    return {name: resolver.resolve(value) for name, value in kwargs.items()}
