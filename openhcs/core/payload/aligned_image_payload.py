"""Generic aligned image-payload composition for multi-source runtime inputs."""

from __future__ import annotations



from openhcs.core.payload.aligned_image_contexts import ImagePayloadBundleContext
from openhcs.core.payload.aligned_image_slice_context import AlignedImageSliceContext
from openhcs.core.payload.aligned_image_stacks import (
    AlignedImageStack,
    ImageOutputBundle,
    aligned_image_stack_kwargs,
)
from openhcs.core.payload.runtime_plane_projection import RuntimeSlicePlaneAxis, SourceBindingPlaneAxis

from abc import abstractmethod
from collections.abc import Hashable, Sequence
from dataclasses import dataclass
from typing import Any, ClassVar



from openhcs.core.payload.runtime_image_values import ImagePayload


from openhcs.core.payload.runtime_plane_projection import RuntimePlaneAxisValueProjection
from openhcs.core.payload.runtime_slice_projection import RuntimeSliceProjection
from openhcs.core.payload.runtime_plane_projection import RuntimePlaneAxis


from openhcs._registry import KeyedAutoRegistry


class ImagePayloadExecutionMode(KeyedAutoRegistry, registry_key="key"):
    """How a runtime executor should interpret a resolved image payload."""

    whole_stack: ClassVar[bool] = False
    """The payload is one whole stack handed to one call."""

    @classmethod
    @abstractmethod
    def execute(
        cls,
        contract: type[ProcessingContract],
        call: ContractCall,
        image: Any,
        kwargs: dict[str, Any],
    ) -> Any:
        """Execute ``call.func`` on ``image`` in this mode."""

    @classmethod
    def batch_request(
        cls, request: RuntimeBatchInvocationRequest,
    ) -> RuntimeBatchInvocationRequest | None:
        """Project a request into a batch executor's image domain, or ``None``."""
        return request

    @classmethod
    def executable_payload(cls, payload: Any) -> Any:
        """Return the payload a measurement callable receives in this mode."""

        return RuntimeSliceProjection.full_stack_value(payload)

    @classmethod
    def for_payload_scoped_labels(
        cls, runtime_slice_count: int | None,
    ) -> type[ImagePayloadExecutionMode]:
        """Return the mode for labels whose domain is the whole payload."""
        del runtime_slice_count
        return FullStackExecution

    @classmethod
    def for_plane_scoped_labels(
        cls, projection: RuntimePlaneAxisValueProjection | None,
    ) -> type[ImagePayloadExecutionMode]:
        """Return the mode for labels that still carry an unprojected plane axis."""
        del projection
        return cls

    @classmethod
    def supports_pure2d_measurement_image_batch(
        cls, request,
    ) -> bool:
        """Whether a pure-2D measurement batch may run without plane slicing."""
        del request
        return True

    @classmethod
    def select_singleton_runtime_slice(
        cls,
        plane_projection: RuntimePlaneAxisValueProjection | None,
        *,
        candidate: Any,
        absent: Any,
    ) -> Any:
        """Return ``candidate`` only when per-plane execution has no image projection."""
        del plane_projection, candidate
        return absent

    @classmethod
    def semantic_control_kwargs(
        cls,
        processing_contract,
    ) -> dict[str, Any]:
        """Return semantic control flags required by this execution mode."""
        return {
            name: False
            for name in processing_contract.injected_semantic_control_parameter_names()
        }

    @classmethod
    def _object_intensity_batch_key(cls, request, ObjectIntensityMeasurementContext, PreparedObjectMeasurementInvocation) -> tuple[tuple[str, Hashable], ...] | None:
        return None


class NaturalExecution(ImagePayloadExecutionMode):
    """The callable's processing contract decides how the payload executes."""

    key = "natural"

    @classmethod
    def supports_pure2d_measurement_image_batch(
        cls, request,
    ) -> bool:
        return request.supports_natural_pure2d_batch()

    @classmethod
    def select_singleton_runtime_slice(
        cls,
        plane_projection: RuntimePlaneAxisValueProjection | None,
        *,
        candidate: Any,
        absent: Any,
    ) -> Any:
        return candidate if plane_projection is None else absent

    @classmethod
    def semantic_control_kwargs(
        cls,
        processing_contract,
    ) -> dict[str, Any]:
        return {
            name: True
            for name in processing_contract.injected_semantic_control_parameter_names()
        }

    @classmethod
    def execute(cls, contract, call, image, kwargs):
        return contract.execute(call, image, kwargs)


class FullStackExecution(ImagePayloadExecutionMode):
    """One call on the whole stack, whatever the contract."""

    key = "full_stack"
    whole_stack = True

    @classmethod
    def execute(cls, contract, call, image, kwargs):
        return contract.execute_whole_stack(call, image, kwargs)

    @classmethod
    def for_plane_scoped_labels(cls, projection):
        raise ValueError(
            "Slice-aligned object measurement cannot execute a full-stack image "
            "with an unprojected object-label plane domain: "
            f"{projection!r}."
        )

    @classmethod
    def _object_intensity_batch_key(cls, request, ObjectIntensityMeasurementContext, PreparedObjectMeasurementInvocation) -> tuple[tuple[str, Hashable], ...] | None:
        if request.image.has_mask:
            return None
        semantic_group_key = request.semantic_group_key
        if semantic_group_key is None:
            return None
        context = ObjectIntensityMeasurementContext.from_runtime_request(request)
        label_source = context.labels
        if isinstance(request, PreparedObjectMeasurementInvocation):
            label_source = request.completion_label_payload
        label_identity = ImagePayload.of(label_source).object_label_semantic_identity_items()
        return (('semantic_group_key', semantic_group_key), *label_identity, *context.batch_key_items())


class AlignedStackExecution(ImagePayloadExecutionMode):
    """One call per runtime slice of an aligned multi-image stack."""

    key = "aligned_multi_image_stack"

    @classmethod
    def executable_payload(cls, payload: Any) -> Any:
        return payload

    @classmethod
    def for_payload_scoped_labels(cls, runtime_slice_count):
        return cls if runtime_slice_count == 1 else FullStackExecution

    @classmethod
    def batch_request(cls, request):
        from dataclasses import replace

        if not isinstance(request.image, AlignedImageStack):
            raise TypeError(
                "Aligned runtime batch execution requires AlignedImageStack, got "
                f"{type(request.image).__name__}."
            )
        projection = RuntimePlaneAxisValueProjection.require_runtime_slice_projection(
            request.plane_projection,
            "Aligned runtime batch execution requires a compiled runtime-slice "
            "projection.",
        )
        projection.require_complete_axis(
            message=(
                "Aligned runtime batch execution received an image after its "
                "runtime-slice projection was already selected."
            ),
        )
        if projection.axis_size != len(request.image.slices):
            raise ValueError(
                "Aligned runtime batch image cardinality conflicts with its "
                f"compiled projection: {len(request.image.slices)} != "
                f"{projection.axis_size}."
            )
        if projection.axis_size != 1:
            return None
        projected_image = RuntimeSliceProjection.value_for_slice(
            request.image,
            projection.selected_plane(0),
        )
        return replace(
            request,
            image=projected_image,
            kwargs=aligned_image_stack_kwargs(
                request.kwargs,
                0,
                1,
                reference_payload=projected_image,
            ),
            execution_mode=FullStackExecution,
            plane_projection=None,
        )

    @classmethod
    def execute(cls, contract, call, image, kwargs):
        return contract.execute_aligned_stack(call, image, kwargs)


@dataclass(frozen=True)
class ImagePayloadComposition:
    """Resolved image payload plus its execution mode."""

    payload: Any
    execution_mode: type[ImagePayloadExecutionMode]

    @property
    def plane_axis(self) -> type[RuntimePlaneAxis]:
        """Return the invocation axis, distinct from a bundle's inner source axis."""
        return self.payload.invocation_plane_axis

    def preserved_plane_projection(
        self,
        projector: RuntimePlaneAxisProjector,
        *,
        source_aliases: tuple[str, ...] = (),
    ) -> RuntimePlaneAxisValueProjection | None:
        """Return the complete projection owned by the composed payload axis."""

        return self.plane_axis.preserved_leading_image_projection(
            self.payload,
            projector,
            source_aliases,
            RuntimeSliceProjection,
        )


def pack_aligned_image_outputs(
    outputs: Sequence[Any],
    *,
    slice_contexts: Sequence[AlignedImageSliceContext] = (),
) -> Any:
    """Pack one or more image outputs into the callable's single return value."""

    packed = tuple(ImagePayload.of(output) for output in outputs)
    if not packed:
        raise ValueError("Image output packing requires at least one output.")
    contexts = tuple(slice_contexts)
    if contexts and len(contexts) != len(packed):
        raise ValueError(
            "Image output contexts must match output count; "
            f"got {len(contexts)} context(s) for {len(packed)} output(s)."
        )
    if contexts:
        packed = tuple(
            context.contextualize_image_payload(output)
            for output, context in zip(packed, contexts, strict=True)
        )
    if len(packed) == 1:
        return packed[0]
    if contexts:
        return ImageOutputBundle(packed, contexts)
    return AlignedImageStack(packed)


def compose_aligned_image_payload(
    owner_name: str,
    image_payloads: tuple[Any, ...],
    slice_contexts: Sequence[AlignedImageSliceContext] = (),
    stack_broadcast_source_indices: Sequence[int | None] = (),
    metadata_mode: type[RuntimePlaneAxis] = (
        SourceBindingPlaneAxis
    ),
    *,
    retain_single_input: bool = True,
) -> ImagePayloadComposition:
    """Compose one or more image payloads into an executor-ready payload."""
    if not image_payloads:
        raise ValueError(f"{owner_name} cannot compose an empty image input set.")
    broadcast_sources = tuple(stack_broadcast_source_indices)
    if broadcast_sources and len(broadcast_sources) != len(image_payloads):
        raise ValueError(
            f"{owner_name} declared {len(broadcast_sources)} stack-broadcast "
            f"source(s) for {len(image_payloads)} image payload(s)."
        )
    if not broadcast_sources:
        broadcast_sources = (None,) * len(image_payloads)
    for input_index, source_index in enumerate(broadcast_sources):
        if source_index is None:
            continue
        if type(source_index) is not int:
            raise TypeError(
                f"{owner_name} stack-broadcast source index for input "
                f"{input_index} must be an int or None, got "
                f"{type(source_index).__name__}."
            )
        if not 0 <= source_index < len(image_payloads):
            raise ValueError(
                f"{owner_name} stack-broadcast source index {source_index} for "
                f"input {input_index} is outside its {len(image_payloads)} inputs."
            )
        if source_index == input_index:
            raise ValueError(
                f"{owner_name} image input {input_index} cannot broadcast from itself."
            )
    contexts = tuple(slice_contexts)
    if contexts:
        if any(source is not None for source in broadcast_sources):
            raise ValueError(
                f"{owner_name} cannot combine explicit slice contexts with "
                "input-stack broadcast declarations."
            )
        if len(contexts) != len(image_payloads):
            raise ValueError(
                f"{owner_name} declared {len(contexts)} slice context(s) for "
                f"{len(image_payloads)} image payload(s)."
            )
        return ImagePayloadComposition(
            payload=ImageOutputBundle(
                slices=image_payloads,
                slice_contexts=contexts,
            ),
            execution_mode=AlignedStackExecution,
        )
    aligned_payloads = tuple(
        payload for payload in image_payloads if payload.is_aligned_image_stack
    )
    if aligned_payloads:
        aligned_inputs = tuple(
            payload.is_aligned_image_stack for payload in image_payloads
        )
        slice_counts = tuple(len(payload.slices) for payload in aligned_payloads)
        if len(set(slice_counts)) != 1:
            raise ValueError(
                f"{owner_name} aligned image input cardinalities must match "
                f"exactly; got {slice_counts!r}."
            )
        slice_count = slice_counts[0]
        unowned_inputs = tuple(
            input_index
            for input_index, aligned in enumerate(aligned_inputs)
            if not aligned
            and (
                broadcast_sources[input_index] is None
                or not aligned_inputs[broadcast_sources[input_index]]
            )
        )
        if unowned_inputs and slice_count != 1:
            raise ValueError(
                f"{owner_name} cannot mix aligned and unaligned image payloads; "
                "unaligned inputs require an explicit aligned stack owner. "
                f"Unowned input indices: {unowned_inputs!r}."
            )
        if len(aligned_payloads) == 1 and retain_single_input:
            if len(image_payloads) == 1:
                return ImagePayloadComposition(
                    payload=aligned_payloads[0],
                    execution_mode=(
                        AlignedStackExecution
                    ),
                )
        declared_contexts = tuple(
            payload.slice_contexts
            for payload in aligned_payloads
            if payload.slice_contexts
        )
        if declared_contexts and any(
            contexts != declared_contexts[0] for contexts in declared_contexts[1:]
        ):
            raise ValueError(
                f"{owner_name} aligned image inputs carry conflicting exact "
                f"slice contexts: {declared_contexts!r}."
            )
        return ImagePayloadComposition(
            payload=AlignedImageStack(
                slices=tuple(
                    ImagePayloadBundleContext.from_payloads(
                        tuple(
                            payload.aligned_slice_for_composition(slice_index)
                            for payload in image_payloads
                        ),
                        metadata_mode=metadata_mode,
                    ).compose()
                    for slice_index in range(slice_count)
                ),
                slice_contexts=(declared_contexts[0] if declared_contexts else ()),
            ),
            execution_mode=AlignedStackExecution,
        )
    if len(image_payloads) == 1 and retain_single_input:
        return ImagePayloadComposition(
            payload=image_payloads[0],
            execution_mode=NaturalExecution,
        )

    runtime_slice_counts = tuple(
        RuntimeSliceProjection.slice_count_from_values((payload,))
        for payload in image_payloads
    )
    declared_runtime_slice_counts = tuple(
        count for count in runtime_slice_counts if count is not None
    )
    if declared_runtime_slice_counts:
        if len(set(declared_runtime_slice_counts)) != 1:
            raise ValueError(
                f"{owner_name} runtime-slice image input cardinalities must match "
                f"exactly; got {declared_runtime_slice_counts!r}."
            )
        slice_count = declared_runtime_slice_counts[0]
        unowned_inputs = tuple(
            input_index
            for input_index, count in enumerate(runtime_slice_counts)
            if count is None
            and (
                broadcast_sources[input_index] is None
                or runtime_slice_counts[broadcast_sources[input_index]] is None
            )
        )
        if unowned_inputs and slice_count != 1:
            raise ValueError(
                f"{owner_name} cannot mix runtime-slice-aligned and unaligned "
                "image payloads; unaligned inputs require an explicit "
                "runtime-slice owner. "
                f"Unowned input indices: {unowned_inputs!r}."
            )
        return ImagePayloadComposition(
            payload=AlignedImageStack(
                slices=tuple(
                    ImagePayloadBundleContext.from_payloads(
                        tuple(
                            (
                                RuntimeSliceProjection.value_for_slice(
                                    payload,
                                    RuntimePlaneAxisValueProjection.from_selected_plane(
                                        axis=RuntimeSlicePlaneAxis,
                                        plane_index=slice_index,
                                        axis_size=slice_count,
                                    ),
                                )
                                if runtime_slice_counts[input_index] is not None
                                else payload
                            )
                            for input_index, payload in enumerate(image_payloads)
                        ),
                        metadata_mode=metadata_mode,
                    ).compose()
                    for slice_index in range(slice_count)
                )
            ),
            execution_mode=AlignedStackExecution,
        )
    return ImagePayloadComposition(
        payload=ImagePayloadBundleContext.from_payloads(
            image_payloads,
            metadata_mode=metadata_mode,
        ).compose(),
        execution_mode=FullStackExecution,
    )


