from __future__ import annotations

from abc import ABC, abstractmethod
from collections.abc import Sequence
from dataclasses import dataclass
from typing import Any, ClassVar

import numpy as np
from arraybridge import MemoryType, convert_memory, detect_memory_type
from arraybridge.devices import HOST, Device

from openhcs.core.artifacts.plans import ArtifactOutputPlan, ArtifactSpecRef
from openhcs.core.axes.axis_declarations import ColourAxis
from openhcs.core.payload.runtime_array_values import RuntimeArrayData, array_geometry
from openhcs.core.payload.runtime_image_values import (
    ImagePayload,
    ImagePayloadMetadata,
    ImagePayloadSourceSpatialDomainAdapter,
    _stack_image_payload_mask,
    stack_image_payloads,
)
from openhcs.core.payload.runtime_plane_projection import (
    NoPlaneAxis,
    RuntimePlaneAxis,
    RuntimeSlicePlaneAxis,
    SourceBindingPlaneAxis,
)
from openhcs.core.payload.runtime_slice_memory import stack_runtime_slices


class ImagePayloadStackComposition(ABC):
    """Compose pixels, masks and provenance on one declared leading axis."""

    @property
    @abstractmethod
    def composition_payloads(self) -> tuple[Any, ...]: ...

    @property
    @abstractmethod
    def composition_metadata_mode(self) -> type[RuntimePlaneAxis]: ...

    @staticmethod
    def validate_main_flow_cohort(
        producer_records: Sequence[ProducedOutputSemantics] | None,
    ) -> None:
        """One input cohort has one declared whole-image composition domain."""
        if producer_records and len(
            {record.main_flow_plane_axis for record in producer_records}
        ) != 1:
            raise ValueError(
                "One main-flow cohort cannot combine different declared image axes."
            )

    @staticmethod
    def from_loaded_images(
        payloads: Sequence[RuntimeArrayData],
        *,
        producer_records: Sequence[ProducedOutputSemantics] | None,
        execution_plan: CompiledStepPlan,
        source_projection: Any | None,
        workspace_source_lookups: Sequence[VirtualWorkspacePathLookup],
    ) -> RuntimeArrayData:
        """Compose a selected admissible input cohort in its declared image domain."""
        if len(payloads) == 1 and payloads[0].keeps_whole_as_single_member(
            declared_plane_axis=(
                producer_records[0].main_flow_plane_axis
                if producer_records and len(producer_records) == 1
                else NoPlaneAxis
            ),
        ):
            main_data_stack = payloads[0].copied(
                memory_type=execution_plan.input_memory_type,
                device=execution_plan.input_device,
            )
        else:
            metadata_mode = RuntimeSlicePlaneAxis
            if producer_records:
                declared_axis = producer_records[0].main_flow_plane_axis
                # Scalar occurrences of one declared output reconstruct its
                # runtime axis; distinct output contexts introduce a binding axis.
                metadata_mode = declared_axis.stacked_axis_for_loaded_images(
                    len({record.output_context for record in producer_records})
                )
            if source_projection is not None:
                active_projection = source_projection
                if workspace_source_lookups:
                    metadata_mode = active_projection.payload_composition_mode(
                        workspace_source_lookups
                    )
            if metadata_mode.one_plane_per_runtime_slice:
                main_data_stack = stack_image_payloads(
                    payloads, metadata_mode=metadata_mode,
                    memory_type=execution_plan.input_memory_type,
                    device=execution_plan.input_device,
                )
            elif metadata_mode.one_plane_per_source_binding:
                main_data_stack = ImagePayloadBundleContext.from_payloads(
                    tuple(payloads), metadata_mode=metadata_mode,
                ).compose()
        return main_data_stack

    @staticmethod
    def with_saved_output_context(
        stack_payload: RuntimeArrayData,
        payloads: Sequence[RuntimeArrayData],
        metadata: Sequence[ImagePayloadMetadata],
        *,
        single_output_plane_axis: type[RuntimePlaneAxis],
    ) -> RuntimeArrayData:
        """Attach saved member context without replacing the independent buffer."""
        data = stack_payload.data
        current_intensity = stack_payload.metadata
        if (
            len(payloads) == 1
            and single_output_plane_axis is metadata[0].plane_axis
            and np.shape(data) == np.shape(payloads[0].data)
        ):
            member = metadata[0].with_current_intensity_from(current_intensity).payload_with(
                data, stack_payload.mask,
            )
            if member.keeps_whole_as_single_member(
                declared_plane_axis=single_output_plane_axis,
            ):
                return member
            # Cache the cohort the next step composes from this one saved member.
            return stack_image_payloads(
                (member,), metadata_mode=RuntimeSlicePlaneAxis,
            )
        if np.shape(data)[:1] != (len(payloads),):
            raise ValueError(
                "Output stack must match its declared output slice count: "
                f"stack shape {np.shape(data)!r}, slice count {len(payloads)}."
            )
        mode = stack_payload.metadata.plane_axis.axis_when_stacked()
        output_metadata = ImagePayloadMetadata.compose(
            tuple(payloads), mode=mode, source_metadata=tuple(
                record.with_current_intensity_from(current_intensity, plane_index=index)
                for index, record in enumerate(metadata)
            ),
        )
        return output_metadata.payload_with(
            data, _stack_image_payload_mask(tuple(payloads), data),
        )

    def composition_source_metadata(
        self, payloads: Sequence[Any] | None = None,
    ) -> tuple[ImagePayloadMetadata, ...]:
        return tuple(
            self.composition_payload_metadata(payload.metadata)
            for payload in (self.composition_payloads if payloads is None else payloads)
        )

    def composition_payload_metadata(
        self, metadata: ImagePayloadMetadata
    ) -> ImagePayloadMetadata:
        """Preserve each input's declared provenance unless the axis owner projects it."""
        return metadata

    @staticmethod
    def composition_memory_domain(
        payloads: tuple[RuntimeArrayData, ...], *,
        memory_type: str | None = None, device: Device = HOST,
    ) -> tuple[str, Device]:
        """Resolve where a composition is placed: explicitly, else beside its first payload."""
        if memory_type is not None:
            return memory_type, device
        memory_type = detect_memory_type(payloads[0])
        return memory_type, MemoryType(memory_type).library.device_of(payloads[0])

    def compose(
        self, *, memory_type: str | None = None, device: Device = HOST,
    ) -> Any:
        # Resolve the destination from the input payloads before reconciling intensity.
        memory_type, device = self.composition_memory_domain(
            tuple(payload.data for payload in self.composition_payloads),
            memory_type=memory_type, device=device,
        )
        payloads = ImagePayloadMetadata.intensity_coherent_payloads(self.composition_payloads)
        composed = self.compose_unmasked(
            tuple(payload.data for payload in payloads),
            memory_type=memory_type, device=device,
        )
        metadata = ImagePayloadMetadata.compose(
            payloads,
            mode=self.composition_metadata_mode,
            source_metadata=self.composition_source_metadata(payloads),
        )
        return metadata.payload_with(composed, self.compose_mask(composed, metadata))

    def compose_unmasked(
        self, payloads: tuple[RuntimeArrayData, ...], *,
        memory_type: str | None = None, device: Device = HOST,
    ) -> RuntimeArrayData:
        memory_type, device = self.composition_memory_domain(
            payloads, memory_type=memory_type, device=device,
        )
        return stack_runtime_slices(
            payloads, memory_type, device,
        )

    def compose_mask(self, composed: Any, metadata: ImagePayloadMetadata) -> Any | None:
        return _stack_image_payload_mask(
            self.composition_payloads,
            composed,
            output_mask_domain=metadata.mask_domain(composed),
        )

    def convert_for_invocation(
        self,
        *,
        source_memory_type: str,
        target_memory_type,
        target_device,
    ) -> object:
        """Compose this image stack onto the compiled invocation's input memory domain."""
        del source_memory_type
        return self.compose(
            memory_type=target_memory_type.value,
            device=target_device,
        )


@dataclass(slots=True)
class ImagePayloadStackContext(ImagePayloadStackComposition):
    """Explicit dense stack inputs; the ancestor owns composition."""

    payloads: Sequence[ImagePayload]
    metadata_mode: type[RuntimePlaneAxis]

    def __post_init__(self) -> None:
        # Stack members arrive as payloads or as bare producer arrays.
        self.payloads = tuple(ImagePayload.of(payload) for payload in self.payloads)
        if not self.payloads:
            raise ValueError("Cannot stack an empty image payload sequence.")

    @property
    def composition_payloads(self) -> tuple[Any, ...]:
        return tuple(self.payloads)

    @property
    def composition_metadata_mode(self) -> type[RuntimePlaneAxis]:
        return self.metadata_mode


class _CollectionProjection:
    """Derived collection view projecting one attribute from an owned collection."""

    __slots__ = ("_collection", "_project", "_container")

    def __init__(self, collection, project, container=tuple):
        self._collection = collection
        self._project = project
        self._container = container

    def __get__(self, instance, owner=None):
        if instance is None:
            return self
        return self._container(self._project(item) for item in self._collection(instance))


@dataclass(slots=True)
class ImagePayloadBundleContext(ImagePayloadStackContext):
    """Compose same-slice image bundle data, masks, and metadata together."""

    metadata_mode: type[RuntimePlaneAxis] = (
        SourceBindingPlaneAxis
    )

    def __post_init__(self) -> None:
        super(ImagePayloadBundleContext, self).__post_init__()
        declared_axes = tuple(
            (
                index,
                leading_axis,
                metadata.source_image_names,
                tuple(np.shape(payload.data)),
            )
            for index, (payload, metadata) in enumerate(
                zip(self.payloads, self.source_metadata, strict=True)
            )
            for leading_axis in metadata.plane_axis.as_leading_axis_tuple()
        )
        if declared_axes:
            raise ValueError(
                "Same-slice image bundles require every payload plane axis to be "
                f"projected before composition; got {declared_axes!r}."
            )

    @property
    def source_metadata(self) -> tuple[ImagePayloadMetadata, ...]:
        return self.composition_source_metadata()

    data_payloads = _CollectionProjection(lambda owner: owner.payloads, lambda item: item.data)

    masks = _CollectionProjection(lambda owner: owner.payloads, lambda item: item.mask)

    @property
    def present_masks(self) -> tuple[RuntimeArrayData, ...]:
        return tuple(mask for mask in self.masks if mask is not None)

    @classmethod
    def from_payloads(
        cls,
        payloads: tuple[RuntimeArrayData, ...],
        *,
        metadata_mode: type[RuntimePlaneAxis] = (
            SourceBindingPlaneAxis
        ),
    ) -> ImagePayloadBundleContext:
        return cls(
            ImagePayloadSourceSpatialDomainAdapter.payloads_aligned_to_common_source_domain(
                payloads
            ),
            metadata_mode=metadata_mode,
        )

    def compose_mask(
        self,
        composed: Any,
        metadata: ImagePayloadMetadata,
    ) -> Any | None:
        masks = self.present_masks
        if not masks:
            return None
        shared_spatial_shape = metadata.mask_domain(composed).shared_spatial_mask_shape
        if shared_spatial_shape is not None and all(
            tuple(np.shape(mask)) == shared_spatial_shape for mask in masks
        ):
            return self.combined_mask(composed)
        resolved_masks = tuple(
            payload.completed_mask_for_slice(data)
            for payload, data in zip(
                self.payloads,
                self.data_payloads,
                strict=True,
            )
        )
        shapes = tuple(array_geometry(mask).shape for mask in resolved_masks)
        if any(shape != shapes[0] for shape in shapes[1:]):
            resolved_masks = tuple(
                metadata.for_leading_source_plane(index)
                .mask_domain(composed[index])
                .broadcast_to_data(mask)
                for index, mask in enumerate(resolved_masks)
            )
        memory_type = detect_memory_type(composed)
        memory_type_owner = MemoryType(memory_type)
        stacked = stack_runtime_slices(
            resolved_masks,
            memory_type,
            memory_type_owner.library.device_of(composed),
        )
        return memory_type_owner.library.astype(stacked, bool)

    def combined_mask(self, composed: Any) -> RuntimeArrayData | None:
        masks = self.present_masks
        if not masks:
            return None
        mask_shapes = tuple(tuple(np.shape(mask)) for mask in masks)
        if any(shape != mask_shapes[0] for shape in mask_shapes[1:]):
            raise ValueError(
                "Image bundle mask intersection requires one exact declared "
                f"spatial mask shape; got {mask_shapes!r}."
            )
        data = composed
        memory_type = MemoryType(detect_memory_type(data))
        device = memory_type.library.device_of(data)
        prepared = tuple(
            memory_type.library.astype(
                MemoryType(detect_memory_type(mask)).library.convert_to(mask, memory_type.library, device),
                bool,
            )
            for mask in masks
        )
        combined = prepared[0]
        for mask in prepared[1:]:
            combined = memory_type.library.logical_and(
                combined,
                mask,
            )
        return combined

    def compose_unmasked(
        self,
        payloads: tuple[RuntimeArrayData, ...],
        *, memory_type: str | None = None, device: Device = HOST,
    ) -> RuntimeArrayData:
        """Compose image payload arrays without mask/metadata wrapping."""
        memory_type, device = self.composition_memory_domain(
            payloads, memory_type=memory_type, device=device,
        )
        channel_axes = tuple(
            metadata.axis_index(ColourAxis, payload)
            for payload, metadata in zip(
                payloads,
                self.source_metadata,
                strict=True,
            )
        )
        declared_channel_count = sum(axis is not None for axis in channel_axes)
        if declared_channel_count in {0, len(payloads)}:
            return super(ImagePayloadBundleContext, self).compose_unmasked(
                payloads, memory_type=memory_type, device=device,
            )
        return self.compose_mixed_channel_payloads(
            payloads,
            channel_axes=channel_axes,
            memory_type=memory_type,
            device=device,
        )

    @staticmethod
    def compose_mixed_channel_payloads(
        payloads: tuple[RuntimeArrayData, ...],
        *,
        channel_axes: tuple[int | None, ...],
        memory_type: str,
        device: Device,
    ) -> RuntimeArrayData:
        """Promote channel-free payloads using declared channel-axis semantics."""
        target = MemoryType(memory_type)
        prepared_payloads = tuple(
            convert_memory(
                data=payload,
                source_type=detect_memory_type(payload),
                target_type=memory_type,
                device=device,
            )
            for payload in payloads
        )
        declared_axes = tuple(axis for axis in channel_axes if axis is not None)
        channel_axis = declared_axes[0]
        if any(axis != channel_axis for axis in declared_axes[1:]):
            raise ValueError(
                "Image bundle payloads declare conflicting source channel axes: "
                f"{channel_axes!r}."
            )
        channel_counts = tuple(
            int(payload.shape[channel_axis])
            for payload, axis in zip(prepared_payloads, channel_axes, strict=True)
            if axis is not None
        )
        channel_count = channel_counts[0]
        if any(count != channel_count for count in channel_counts[1:]):
            raise ValueError(
                "Image bundle payloads declare incompatible channel counts: "
                f"{channel_counts!r}."
            )
        source_shapes = tuple(
            (
                tuple(payload.shape)
                if axis is None
                else tuple(
                    dimension
                    for index, dimension in enumerate(payload.shape)
                    if index != axis
                )
            )
            for payload, axis in zip(prepared_payloads, channel_axes, strict=True)
        )
        if any(shape != source_shapes[0] for shape in source_shapes[1:]):
            raise ValueError(
                "Image bundle payloads must share one declared source image shape: "
                f"{source_shapes!r}."
            )
        promoted = tuple(
            (
                payload
                if axis is not None
                else target.library.broadcast_to(
                    target.library.reshape(
                        payload,
                        (*payload.shape[:channel_axis], 1, *payload.shape[channel_axis:]),
                    ),
                    (*payload.shape[:channel_axis], channel_count, *payload.shape[channel_axis:]),
                )
            )
            for payload, axis in zip(prepared_payloads, channel_axes, strict=True)
        )
        return target.library.stack_arrays(list(promoted), device)


@dataclass(frozen=True)
class AlignedImageSliceContext:
    """Declared semantic context for one aligned image output slice."""

    MAIN_FLOW_OUTPUT_KIND: ClassVar[str] = "main"
    ANONYMOUS_MAIN_FLOW_OUTPUT_KEY: ClassVar[str] = "main"

    output_kind: str
    output_key: str
    projection_key: str
    artifact_kind: str | None = None

    @property
    def persisted_source_alias(self) -> str | None:
        """Expose a declared artifact name, preserving anonymous main flow."""
        return self.output_key if self.artifact_kind is not None else None

    @classmethod
    def main_flow(
        cls,
        output_key: str,
        *,
        projection_key: str | None = None,
        artifact_kind: str | None = None,
    ) -> AlignedImageSliceContext:
        """Return declared context for one main-flow output surface."""
        return cls(
            output_kind=cls.MAIN_FLOW_OUTPUT_KIND,
            output_key=output_key,
            projection_key=(
                cls.MAIN_FLOW_OUTPUT_KIND if projection_key is None else projection_key
            ),
            artifact_kind=artifact_kind,
        )

    @classmethod
    def independent_main_flow(
        cls,
        output_key: str,
        *,
        artifact_kind: str | None = None,
    ) -> AlignedImageSliceContext:
        """Return a named output that owns an independent viewer projection."""

        return cls.main_flow(
            output_key,
            projection_key=output_key,
            artifact_kind=artifact_kind,
        )

    @classmethod
    def main_flow_for_artifact_specs(
        cls,
        specs: Sequence[ArtifactSpec],
    ) -> tuple[AlignedImageSliceContext, ...]:
        """Return safe pre-compilation contexts for exact output declarations."""

        declared = tuple(specs)
        return tuple(
            cls.main_flow(
                output_key=spec.name,
                projection_key=(
                    cls.MAIN_FLOW_OUTPUT_KIND if len(declared) == 1 else spec.name
                ),
                artifact_kind=spec.artifact_type.value,
            )
            for spec in declared
        )

    @classmethod
    def main_flow_for_output_plans(
        cls,
        plans: Sequence[ArtifactOutputPlan],
    ) -> tuple[AlignedImageSliceContext, ...]:
        """Project compiled output coordinates into stable producer identities."""

        compiled = tuple(plans)
        if any(False for plan in compiled):
            raise TypeError(
                "Main-flow output projection requires ArtifactOutputPlan values."
            )
        share_projection = len(compiled) == 1 or all(
            left.is_component_coordinate_disjoint_from(right)
            for index, left in enumerate(compiled)
            for right in compiled[index + 1 :]
        )
        return tuple(
            cls.main_flow(
                output_key=plan.name,
                projection_key=(
                    cls.MAIN_FLOW_OUTPUT_KIND if share_projection else plan.name
                ),
                artifact_kind=plan.artifact_type.value,
            )
            for plan in compiled
        )

    @classmethod
    def anonymous_main_flow(cls) -> AlignedImageSliceContext:
        """Return context for ordinary unnamed main-flow output."""
        return cls.main_flow(cls.ANONYMOUS_MAIN_FLOW_OUTPUT_KEY)

    def require_named_context(self, message: str) -> None:
        if (
            self.output_kind == self.MAIN_FLOW_OUTPUT_KIND
            and self.output_key == self.ANONYMOUS_MAIN_FLOW_OUTPUT_KEY
            and self.artifact_kind is None
        ):
            raise ValueError(message)

    def qualify_output_identity(
        self,
        output_identity: Any,
        passthrough_identity: Any,
    ) -> Any:
        if (
            self.output_kind == self.MAIN_FLOW_OUTPUT_KIND
            and self.output_key == self.ANONYMOUS_MAIN_FLOW_OUTPUT_KEY
            and self.artifact_kind is None
        ):
            return passthrough_identity
        return output_identity.with_filename_qualifier(self.output_key)

    @classmethod
    def all_anonymous_main_flow_contexts(
        cls, contexts: Sequence[AlignedImageSliceContext]
    ) -> bool:
        return all(
            context
            == cls(
                output_kind=cls.MAIN_FLOW_OUTPUT_KIND,
                output_key=cls.ANONYMOUS_MAIN_FLOW_OUTPUT_KEY,
                projection_key=context.projection_key,
                artifact_kind=None,
            )
            for context in contexts
        )

    def contextualize_image_payload(
        self, payload: RuntimeArrayData
    ) -> RuntimeArrayData:
        """Attach this named main-flow identity to an image payload."""

        if (
            self.output_kind == self.MAIN_FLOW_OUTPUT_KIND
            and self.output_key == self.ANONYMOUS_MAIN_FLOW_OUTPUT_KEY
            and self.artifact_kind is None
        ):
            return payload
        metadata = payload.metadata
        return metadata.with_source_provenance(
            metadata.source_provenance.with_derived_source_image_names(
                (self.output_key,)
            )
        ).payload_with(
            payload.data,
            payload.mask,
        )

    def matches_artifact_ref(self, artifact_ref: ArtifactSpecRef) -> bool:
        """Return whether this context carries one exact compiled artifact ref."""

        if not isinstance(artifact_ref, ArtifactSpecRef):
            raise TypeError(
                "Aligned image context lookup requires ArtifactSpecRef, got "
                f"{type(artifact_ref).__name__}."
            )
        return (
            self.output_kind == self.MAIN_FLOW_OUTPUT_KIND
            and self.output_key == artifact_ref.name
            and self.artifact_kind == artifact_ref.artifact_type.value
        )

    def __post_init__(self) -> None:
        if not self.output_kind:
            raise ValueError("AlignedImageSliceContext.output_kind cannot be empty.")
        if not self.output_key:
            raise ValueError("AlignedImageSliceContext.output_key cannot be empty.")
        if not self.projection_key:
            raise ValueError("AlignedImageSliceContext.projection_key cannot be empty.")


@dataclass(kw_only=True)
class PlaneSliceStackFields:
    """Shared plane-split slice bundle fields (slices, plane_axis, memory_type)."""

    slices: tuple[Any, ...]
    plane_axis: type[RuntimePlaneAxis]
    memory_type: str
