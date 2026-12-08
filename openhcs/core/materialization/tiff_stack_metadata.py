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
from openhcs.core.materialization.input_projections import (
    MaterializationInput,
    MaterializationInputItem,
)
from openhcs.core.materialization.options import TiffStackOptions
from openhcs.core.materialization.outputs import MaterializationValue
from openhcs.core.payload.runtime_image_values import ImagePayloadMetadata
from openhcs.core.payload.runtime_slice_projection import RuntimeProjectionPlaneMetadata
from openhcs.core.source.source_image_identity import (
    SourceComponentMetadata,
    SourceImageIdentity,
)
from openhcs.core.source.source_image_provenance import SourceImageProvenance
from openhcs.core.source.source_matching import source_component_metadata_value
from openhcs.core.source.source_plane_indexed_metadata import SourcePlaneIndexedMetadata
from openhcs.core.source.source_provenance_requirements import VariableComponentAxisProjection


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
class RuntimePlaneStackAxisMetadataProjection:
    """Project scalar source identity across variable component runtime planes."""

    variable_components: Sequence[type[Axis]]
    artifact_source_identity: SourceImageIdentity | None = None

    def metadata_for_item(
        self,
        item: MaterializationInputItem,
    ) -> ImagePayloadMetadata:
        metadata = self.metadata_with_artifact_source_identity(item.metadata)
        runtime_plane = item.runtime_plane_metadata
        if runtime_plane is None or not self.variable_components:
            return metadata
        if runtime_plane.carries_source_plane_identity:
            return metadata

        axes = self.ordered_axes()
        if len(axes) != len(runtime_plane.plane_indices):
            raise ValueError(
                "TIFF stack output uses variable components "
                f"{axes!r}, but runtime plane metadata has "
                f"{len(runtime_plane.plane_indices)} coordinate(s)."
            )

        component_metadata = metadata.source_component_metadata
        if component_metadata is None:
            raise ValueError(
                "TIFF stack output uses variable components "
                f"{axes!r}, but slice metadata has no scalar "
                "source_component_metadata."
            )

        projected_metadata = VariableComponentAxisProjection(
            frozenset(axes)
        ).project_component_metadata(
            component_metadata,
            runtime_plane.plane_indices,
        )

        return metadata.with_source_provenance(
            metadata.source_provenance.with_source_component_metadata(
                projected_metadata,
            )
        )

    def metadata_with_artifact_source_identity(
        self,
        metadata: ImagePayloadMetadata,
    ) -> ImagePayloadMetadata:
        if self.artifact_source_identity is None:
            return metadata
        artifact_provenance = SourceImageProvenance(
            source_path=self.artifact_source_identity.path,
            source_component_metadata=self.artifact_source_identity.component_metadata,
        )
        return metadata.with_source_context_from(
            ImagePayloadMetadata(source_provenance=artifact_provenance)
        )

    def ordered_axes(self) -> tuple[str, ...]:
        return VariableComponentAxisProjection(
            frozenset(component.name for component in self.variable_components)
        ).ordered_axes()


@dataclass(frozen=True)
class RuntimePlaneStackAxesProjectionSelection:
    """Select variable component axes that still need runtime-plane projection."""

    variable_components: Sequence[type[Axis]]
    items: tuple[MaterializationInputItem, ...]
    artifact_source_identity: SourceImageIdentity | None = None

    def axes(self) -> frozenset[str]:
        ordered_axes = RuntimePlaneStackAxisMetadataProjection(
            self.variable_components
        ).ordered_axes()
        if not ordered_axes:
            return frozenset()
        runtime_rank = self.runtime_plane_rank()
        if runtime_rank == 0:
            return frozenset()
        if any(self.axis_varies(axis) for axis in ordered_axes):
            return frozenset()
        indexed_source_plane_axis = self.indexed_source_plane_axis(ordered_axes)
        if indexed_source_plane_axis is not None:
            return frozenset((indexed_source_plane_axis,))
        if runtime_rank != len(ordered_axes):
            raise ValueError(
                "TIFF stack output cannot map runtime plane metadata with "
                f"rank {runtime_rank} onto variable component axes "
                f"{ordered_axes!r}; slice metadata does not already vary across "
                "any variable component axis."
            )
        return frozenset(ordered_axes)

    def runtime_planes(self) -> tuple[RuntimeProjectionPlaneMetadata, ...]:
        """Return the runtime plane identities the items carry."""
        planes = (item.runtime_plane_metadata for item in self.items)
        return tuple(plane for plane in planes if plane is not None)

    def runtime_plane_rank(self) -> int:
        ranks = tuple(len(plane.plane_indices) for plane in self.runtime_planes())
        if not ranks:
            return 0
        first = ranks[0]
        if any(rank != first for rank in ranks):
            raise ValueError(
                "TIFF stack materialization received inconsistent runtime "
                f"plane metadata ranks: {ranks!r}."
            )
        return first

    def runtime_plane_shape(self) -> tuple[int, ...]:
        shapes = tuple(plane.plane_shape for plane in self.runtime_planes())
        if not shapes:
            return ()
        first = shapes[0]
        if any(shape != first for shape in shapes):
            raise ValueError(
                "TIFF stack materialization received inconsistent runtime "
                f"plane metadata shapes: {shapes!r}."
            )
        return first

    def runtime_planes_carry_source_identity(self) -> bool:
        states = tuple(
            plane.carries_source_plane_identity for plane in self.runtime_planes()
        )
        if not states:
            return False
        if any(state != states[0] for state in states):
            raise ValueError(
                "TIFF stack materialization received mixed source-plane "
                f"runtime metadata states: {states!r}."
            )
        return states[0]

    def axis_varies(self, axis: str) -> bool:
        component = VariableComponentAxisProjection.component_for_axis(axis)
        values = tuple(
            source_component_metadata_value(metadata, component)
            for metadata in self.item_component_metadata()
        )
        return len(frozenset(values)) > 1

    def indexed_source_plane_axis(
        self,
        ordered_axes: tuple[str, ...],
    ) -> str | None:
        runtime_shape = self.runtime_plane_shape()
        if len(runtime_shape) != 1:
            return None
        source_plane_axis = SourcePlaneIndexedMetadata.projected_component().name
        if source_plane_axis not in ordered_axes:
            return None
        metadata_values = self.item_component_metadata()
        if not metadata_values:
            return None
        for metadata in metadata_values:
            indexed_metadata = SourcePlaneIndexedMetadata.from_metadata(
                metadata,
                expected_plane_count=runtime_shape[0],
            )
            if indexed_metadata is None:
                indexed_metadata = (
                    SourcePlaneIndexedMetadata.from_declared_runtime_stack_origin(
                        metadata,
                        source_plane_count=runtime_shape[0],
                    )
                )
            if indexed_metadata is None:
                return None
        return source_plane_axis

    def item_component_metadata(self) -> tuple[SourceComponentMetadata, ...]:
        metadata_values = tuple(
            self.effective_item_metadata(item).source_component_metadata
            for item in self.items
        )
        if any(metadata is None for metadata in metadata_values):
            return ()
        return tuple(metadata for metadata in metadata_values if metadata is not None)

    def effective_item_metadata(
        self,
        item: MaterializationInputItem,
    ) -> ImagePayloadMetadata:
        return RuntimePlaneStackAxisMetadataProjection(
            frozenset(),
            self.artifact_source_identity,
        ).metadata_with_artifact_source_identity(item.metadata)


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
