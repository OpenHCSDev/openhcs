from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass
from typing import Any, ClassVar, Mapping

import numpy as np

from openhcs.core.object_labels.object_label_storage import object_label_project_plane
from openhcs.core.object_labels.runtime_object_labels import (
    ObjectLabelMeasurementSource,
    ObjectLabelValue,
)
from openhcs.core.payload.aligned_image_slice_context import AlignedImageSliceContext
from openhcs.core.payload.produced_image_stacks import ImagePayloadSliceStack
from openhcs.core.payload.runtime_image_values import (
    ImagePayload,
    ImagePayloadMetadata,
    owned_runtime_value,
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
