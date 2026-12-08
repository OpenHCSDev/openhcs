"""ImageOutputBundle container for aligned step outputs."""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any

from openhcs.core.object_labels.runtime_object_labels import (
    ObjectLabelMeasurementSource,
    ObjectLabelValue,
)
from openhcs.core.payload.aligned_image_slice_context import AlignedImageSliceContext
from openhcs.core.payload.aligned_image_stacks import AlignedImageStack
from openhcs.core.payload.runtime_image_values import ImagePayloadMetadata
from openhcs.core.payload.runtime_plane_projection import (
    NoPlaneAxis,
    RuntimePlaneAxis,
    RuntimePlaneAxisValueProjection,
    RuntimeSlicePlaneAxis,
    SourceBindingPlaneAxis,
)
from openhcs.core.payload.runtime_slice_alignment import RuntimeSliceAlignedValueSet
from openhcs.core.payload.runtime_slice_projection import RuntimeSliceProjection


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
