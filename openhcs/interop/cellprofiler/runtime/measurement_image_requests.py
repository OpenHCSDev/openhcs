from __future__ import annotations

from collections.abc import Mapping
from dataclasses import dataclass, field, replace
from typing import ClassVar

import numpy as np
from arraypipe.callable.function_patterns import InvocationArtifactInputEdgePlan
from arraypipe.callable.runtime_adapter_request import RuntimeAdapterRequest
from arraypipe.measurements.measurement_image_alignment import (
    MeasurementImageAlignmentSource,
    MeasurementImageReferenceDomain,
    PreparedMeasurementObjectLabels,
    SourceImageReference,
)
from arraypipe.object_labels.runtime_object_labels import (
    ObjectLabelMeasurementSource,
    ObjectLabelValue,
)
from arraypipe.payload.runtime_plane_projection import owned_runtime_value
from arraypipe.payload.runtime_image_values import ImagePayload
from arraypipe.payload.runtime_plane_projection import (
    RuntimePlaneAxis,
    RuntimePlaneAxisProjector,
    RuntimeSlicePlaneAxis,
    SourceBindingPlaneAxis,
)
from arraypipe.payload.runtime_slice_alignment import RuntimeSliceAlignedValues
from arraypipe.steps.function_runtime import RuntimeCallableArgument

from openhcs.interop.cellprofiler.runtime.invocation import CellProfilerSourceIdentityMixin


@dataclass(frozen=True, kw_only=True)
class CellProfilerImagePayloadMixin(CellProfilerSourceIdentityMixin):
    """Shared callable payload and ordered source aliases for CP image requests."""

    payload: RuntimeCallableArgument
    source_aliases: tuple[str, ...] = ()


@dataclass(frozen=True, slots=True, kw_only=True)
class CellProfilerImageRequest(CellProfilerImagePayloadMixin):
    """CellProfiler image domain, callable kwargs, and ordered source aliases."""

    SOURCE_ALIASES_FIELD_NAME: ClassVar[str] = "CellProfilerImageRequest.source_aliases"

    image_count: int
    kwargs: Mapping[str, object] = field(default_factory=dict)

    input_binding_request: RuntimeAdapterRequest | None = None
    input_edges: tuple[InvocationArtifactInputEdgePlan, ...] = ()
    primary_input_edges: tuple[InvocationArtifactInputEdgePlan, ...] = ()
    primary_input_payloads: tuple[RuntimeCallableArgument, ...] = ()

    def __post_init__(self) -> None:
        self.validate_source_identity()
        if self.primary_input_payloads and (
            len(self.primary_input_payloads) != len(self.primary_input_edges)
        ):
            raise ValueError("Primary input contexts must preserve exact binding order.")

    def consumed_input_value(
        self,
        edge: InvocationArtifactInputEdgePlan,
        request: RuntimeAdapterRequest,
    ) -> RuntimeCallableArgument | None:
        """Project the exact carrier consumed through an unchanged input origin."""

        binding_request = self.input_binding_request
        if (
            binding_request is None
            or request.source_binding_plan is not binding_request.source_binding_plan
            or not any(bound is edge for bound in self.input_edges)
        ):
            return None
        parameter_name = edge.spec.parameter_name
        if parameter_name is not None:
            if parameter_name not in self.kwargs:
                return None
            parameter_edges = tuple(
                bound
                for bound in self.input_edges
                if bound.spec.parameter_name == parameter_name
            )
            value = self.kwargs[parameter_name]
            if isinstance(value, tuple):
                values = value
            else:
                values = ImagePayload.of(value).parameter_edge_values(len(parameter_edges))
                if values is None:
                    return None
                if len(parameter_edges) == 1:
                    return value
            if len(values) != len(parameter_edges):
                return None
            input_index = next(
                index for index, bound in enumerate(parameter_edges) if bound is edge
            )
            return values[input_index]
        for index, bound in enumerate(self.primary_input_edges):
            if bound is not edge:
                continue
            if self.primary_input_payloads:
                return self.primary_input_payloads[index]
            return ImagePayload.of(self.payload).primary_input_payload_for_edge(
                edge.spec.ref(),
                edge_count=len(self.primary_input_edges),
            )
        return None


@dataclass(frozen=True, slots=True, kw_only=True)
class CellProfilerMeasurementImage(
    CellProfilerImagePayloadMixin,
    MeasurementImageAlignmentSource,
):
    """One resolved image payload used by object measurement modules."""

    registry_key: ClassVar[str] = "cellprofiler_measurement_image"
    SOURCE_ALIASES_FIELD_NAME: ClassVar[str] = (
        "CellProfilerMeasurementImage.source_aliases"
    )

    align_to_labels: bool = True
    reference_domain: type[MeasurementImageReferenceDomain] = SourceImageReference

    def __post_init__(self) -> None:
        object.__setattr__(self, "payload", owned_runtime_value(self.payload))
        self.validate_source_identity()
        if not (
            isinstance(self.reference_domain, type)
            and issubclass(self.reference_domain, MeasurementImageReferenceDomain)
        ):
            raise TypeError(
                "CellProfilerMeasurementImage.reference_domain must be a "
                f"MeasurementImageReferenceDomain class, got {self.reference_domain!r}."
            )
        object.__setattr__(
            self, "payload", self.execution_mode.executable_payload(self.payload)
        )

    @classmethod
    def unqualified(
        cls,
        payload: RuntimeCallableArgument,
        *,
        reference_domain: type[MeasurementImageReferenceDomain] = SourceImageReference,
        plane_projection=None,
    ) -> CellProfilerMeasurementImage:
        """Build a measurement image without an explicit named source alias."""
        return cls(
            source_image_name=None,
            source_aliases=(),
            payload=payload,
            reference_domain=reference_domain,
            plane_projection=plane_projection,
        )

    @classmethod
    def source_metadata_composition_mode(
        cls,
        sources: tuple[CellProfilerMeasurementImage, ...],
    ) -> type[RuntimePlaneAxis]:
        """Return source metadata topology declared by measurement reference domains."""
        if all(source.reference_domain.bundles_source_metadata for source in sources):
            return SourceBindingPlaneAxis
        return RuntimeSlicePlaneAxis

    @property
    def alignment_image(self) -> RuntimeCallableArgument:
        """Return this measurement image payload for alignment."""
        return self.payload

    @property
    def alignment_reference_domain(self) -> type[MeasurementImageReferenceDomain]:
        """Return the reference domain that owns alignment shape decisions."""
        return self.reference_domain

    @property
    def alignment_source_aliases(self) -> tuple[str, ...]:
        """Return source aliases for source-binding projection."""
        return self.source_aliases

    @property
    def alignment_image_name(self) -> str:
        """Return a stable name for measurement-image alignment diagnostics."""
        source_image_name = self.source_image_name
        return "measurement image" if source_image_name is None else source_image_name

    def with_alignment_image(
        self,
        image: RuntimeCallableArgument,
    ) -> CellProfilerMeasurementImage:
        """Return this source with image data and plane proof projected together."""

        plane_projection = self.plane_projection
        if plane_projection is not None:
            plane_projection = ImagePayload.of(
                image
            ).validate_measurement_plane_projection(plane_projection)
        return replace(
            self,
            payload=image,
            plane_projection=plane_projection,
        )

    def prepare_object_labels(
        self,
        label_payload: ObjectLabelValue,
        *,
        plane_projector: RuntimePlaneAxisProjector | None = None,
    ) -> PreparedMeasurementObjectLabels:
        """Prepare object labels according to this measurement image contract."""
        if not isinstance(label_payload, ObjectLabelValue):
            raise TypeError(
                "CellProfiler object measurement requires ObjectLabelValue labels, "
                f"got {type(label_payload).__name__}."
            )
        return PreparedMeasurementObjectLabels.from_request(
            self.object_label_alignment_request(
                label_payload,
                plane_projector=plane_projector,
                align_image_to_labels=self.align_to_labels,
            ),
        )

    def align_image_to_labels(
        self,
        label_payload: ObjectLabelValue,
        labels: ObjectLabelMeasurementSource,
        *,
        plane_projector: RuntimePlaneAxisProjector | None = None,
    ) -> RuntimeCallableArgument:
        """Project this measurement image payload into the supplied label domain."""
        return (
            self.alignment_request(
                labels=labels,
                label_payload=label_payload,
                plane_projector=plane_projector,
            )
            .aligned()
            .image
        )


@dataclass(frozen=True, slots=True)
class CellProfilerSliceAlignedValues(RuntimeSliceAlignedValues[np.ndarray]):
    """Non-image vector payload with one value array per object-label slice."""

    def __post_init__(self) -> None:
        if not self.slices:
            raise ValueError("CellProfilerSliceAlignedValues.slices cannot be empty.")
        if not isinstance(self.slices, tuple):
            raise TypeError(
                "CellProfilerSliceAlignedValues.slices must be a tuple, got "
                f"{type(self.slices).__name__}."
            )
        invalid = tuple(
            type(value).__name__
            for value in self.slices
            if not isinstance(value, np.ndarray)
        )
        if invalid:
            raise TypeError(
                "CellProfilerSliceAlignedValues.slices must contain ndarray values, "
                f"got {invalid!r}."
            )
