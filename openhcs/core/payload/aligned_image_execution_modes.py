"""Image payload execution mode strategies and composition models."""

from __future__ import annotations

from abc import abstractmethod
from collections.abc import Hashable
from dataclasses import dataclass
from typing import Any, ClassVar

from openhcs.core.payload.aligned_image_stacks import (
    AlignedImageStack,
    aligned_image_stack_kwargs,
)
from openhcs.core.payload.runtime_image_values import ImagePayload
from openhcs.core.payload.runtime_plane_projection import (
    RuntimePlaneAxis,
    RuntimePlaneAxisValueProjection,
)
from openhcs.core.payload.runtime_slice_projection import RuntimeSliceProjection
from openhcs.core.registry import KeyedAutoRegistry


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
