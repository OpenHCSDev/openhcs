"""TIFF stack slice metadata resolution policies for materialization."""

from __future__ import annotations

from abc import abstractmethod
from collections.abc import Sequence
from dataclasses import dataclass, field

from metaclass_registry.strategies import (
    AlwaysMatchesContextMixin,
    MostDerivedContextStrategyMixin,
)

from openhcs.core.axes.axis_declarations import Axis
from openhcs.core.materialization.backend_saver import PathHelper
from openhcs.core.materialization.input_projections import MaterializationInput
from openhcs.core.materialization.options import TiffStackOptions
from openhcs.core.materialization.outputs import MaterializationValue
from openhcs.core.materialization.tiff_stack_axis_projection import (
    RuntimePlaneStackAxesProjectionSelection,
    RuntimePlaneStackAxisMetadataProjection,
)
from openhcs.core.payload.runtime_image_values import ImagePayloadMetadata
from openhcs.core.source.source_image_identity import SourceImageIdentity


def _tiff_stack_slice_path(
    paths: PathHelper,
    options: TiffStackOptions,
    *,
    index: int,
    slice_count: int,
) -> str:
    return paths.patterned_output_path(
        options,
        options.slice_pattern,
        index=index,
        preserve_single_source_output=slice_count == 1,
    )


class TiffStackSlicePayloadAuthority:
    """Own how TIFF stack materialization expands payloads into saved slices."""

    @staticmethod
    def slices(
        materialization_input: MaterializationInput,
    ) -> tuple[MaterializationValue, ...]:
        return materialization_input.slices()


@dataclass(frozen=True)
class TiffStackSliceMetadataRequest:
    """Input facts needed to align metadata to emitted TIFF slices."""

    materialization_input: MaterializationInput
    slice_count: int
    variable_components: Sequence[type[Axis]] = field(default_factory=tuple)
    artifact_source_identity: SourceImageIdentity | None = None

    @property
    def input_item_count(self) -> int:
        return len(self.materialization_input.items)

    @property
    def has_empty_slice_set(self) -> bool:
        return self.slice_count <= 0

    @property
    def has_presliced_payloads(self) -> bool:
        return self.input_item_count == self.slice_count

    @property
    def has_single_payload(self) -> bool:
        return self.input_item_count == 1

    @property
    def has_single_presliced_payload(self) -> bool:
        return self.has_single_payload and self.has_presliced_payloads


class TiffStackSliceMetadataPolicy(MostDerivedContextStrategyMixin[TiffStackSliceMetadataRequest]):
    """One cardinality policy for TIFF slice metadata projection."""

    @abstractmethod
    def metadata_for_slices(
        self,
        request: TiffStackSliceMetadataRequest,
    ) -> tuple[ImagePayloadMetadata, ...]:
        """Return one metadata record for each emitted TIFF slice."""


class UnknownTiffStackSliceMetadataPolicy(
    AlwaysMatchesContextMixin[TiffStackSliceMetadataRequest],
    TiffStackSliceMetadataPolicy,
):
    """Ambiguous cardinality gets empty metadata rather than invented identity."""

    strategy_key = "unknown"

    def metadata_for_slices(
        self,
        request: TiffStackSliceMetadataRequest,
    ) -> tuple[ImagePayloadMetadata, ...]:
        return tuple(ImagePayloadMetadata() for _index in range(request.slice_count))


class PreslicedTiffStackSliceMetadataPolicy(UnknownTiffStackSliceMetadataPolicy):
    """Input items already correspond one-to-one with emitted TIFF slices."""

    strategy_key = "presliced"

    def matches(self, request: TiffStackSliceMetadataRequest) -> bool:
        return request.has_presliced_payloads

    def metadata_for_slices(
        self,
        request: TiffStackSliceMetadataRequest,
    ) -> tuple[ImagePayloadMetadata, ...]:
        selected_variable_components = RuntimePlaneStackAxesProjectionSelection(
            request.variable_components,
            request.materialization_input.items,
            request.artifact_source_identity,
        ).axes()
        projector = RuntimePlaneStackAxisMetadataProjection(
            tuple(
                component
                for component in request.variable_components
                if component.name in selected_variable_components

            ),
            request.artifact_source_identity,
        )
        return tuple(
            projector.metadata_for_item(item)
            for item in request.materialization_input.items
        )


class SinglePayloadTiffStackSliceMetadataPolicy(UnknownTiffStackSliceMetadataPolicy):
    """One stacked payload is being split into emitted TIFF slices."""

    strategy_key = "single_payload"

    def matches(self, request: TiffStackSliceMetadataRequest) -> bool:
        return request.has_single_payload

    def metadata_for_slices(
        self,
        request: TiffStackSliceMetadataRequest,
    ) -> tuple[ImagePayloadMetadata, ...]:
        metadata = request.materialization_input.items[0].metadata
        return tuple(
            metadata.for_source_plane(index) for index in range(request.slice_count)
        )


class SinglePreslicedTiffStackSliceMetadataPolicy(
    PreslicedTiffStackSliceMetadataPolicy,
    SinglePayloadTiffStackSliceMetadataPolicy,
):
    """One input item already represents the one emitted TIFF slice."""

    strategy_key = "single_presliced"

    def matches(self, request: TiffStackSliceMetadataRequest) -> bool:
        return request.has_single_presliced_payload


class EmptyTiffStackSliceMetadataPolicy(
    PreslicedTiffStackSliceMetadataPolicy,
    SinglePayloadTiffStackSliceMetadataPolicy,
):
    """No emitted slices means no metadata records."""

    strategy_key = "empty"

    def matches(self, request: TiffStackSliceMetadataRequest) -> bool:
        return request.has_empty_slice_set

    def metadata_for_slices(
        self,
        request: TiffStackSliceMetadataRequest,
    ) -> tuple[ImagePayloadMetadata, ...]:
        return ()


class TiffStackSliceMetadataAuthority:
    """Owns metadata alignment for TIFF slices emitted from runtime payloads."""

    def metadata_for_slices(
        self,
        materialization_input: MaterializationInput,
        slice_count: int,
        *,
        variable_components: Sequence[type[Axis]] = (),
        artifact_source_identity: SourceImageIdentity | None = None,
    ) -> tuple[ImagePayloadMetadata, ...]:
        request = TiffStackSliceMetadataRequest(
            materialization_input=materialization_input,
            slice_count=slice_count,
            variable_components=tuple(variable_components),
            artifact_source_identity=artifact_source_identity,
        )
        policy = TiffStackSliceMetadataPolicy.for_context(
            request,
            error_subject="TIFF stack slice metadata",
        )
        return policy.metadata_for_slices(request)


_TIFF_STACK_SLICE_METADATA = TiffStackSliceMetadataAuthority()
