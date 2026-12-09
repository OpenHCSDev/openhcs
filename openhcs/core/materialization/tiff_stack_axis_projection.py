from __future__ import annotations

from collections.abc import Sequence
from dataclasses import dataclass

from openhcs.core.axes.axis_declarations import Axis
from openhcs.core.materialization.input_projections import MaterializationInputItem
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
