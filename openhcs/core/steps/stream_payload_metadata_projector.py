from __future__ import annotations

from collections.abc import Mapping
from dataclasses import dataclass
from typing import Iterable

from polystore.streaming.viewer_transport import (
    IndexedViewerStreamSourceMetadata,
    PathMappedViewerStreamSourceMetadata,
    ViewerStreamSourceMetadata,
)
from zmqruntime.viewer_protocol import ViewerWireField, ViewerWireValue

from openhcs.core.axes.axis_declarations import AxisFamily, ColourAxis
from openhcs.core.payload.runtime_image_values import ImagePayloadMetadata
from openhcs.core.payload.runtime_plane_projection import RuntimePlaneAxisValueProjection
from openhcs.core.payload.runtime_projection_source_identity import (
    RequiredSourceComponentMetadata,
    RuntimeProjectionSourceIdentityRequest,
)
from openhcs.core.payload.runtime_slice_projection import RuntimeProjectedPayloadItem
from openhcs.core.source.source_image_identity import (
    SourceComponentMetadata,
    SourceImageIdentity,
)
from openhcs.core.source.source_matching import (
    source_component_metadata_raw_value,
    source_metadata_value,
)
from openhcs.core.steps.stream_component_domains import (
    StreamComponentDomainMetadataItems,
    StreamComponentNameMap,
)
from openhcs.runtime.viewer.declared_axes import DeclaredAxes
from openhcs.runtime.viewer.viewer_component_coordinates import (
    ComponentValue,
    ViewerComponentValueParser,
)
from openhcs.runtime.viewer.viewer_component_metadata import ViewerComponentMetadataNormalizer
from openhcs.runtime.viewer.viewer_display import ViewerSlotFamily

StreamComponentMetadata = SourceComponentMetadata | None


class StreamImagePayloadMetadataProjector:
    """Project image-axis declarations into viewer batch-item fields."""

    @classmethod
    def payload_items_for_display(
        cls,
        payload: RuntimeProjectionData,
        *,
        metadata: ImagePayloadMetadata,
        plane_components: tuple[type[Axis], ...],
        component_modes: Mapping[str, str],
        source_description: str,
    ) -> tuple[RuntimeProjectedPayloadItem, ...]:
        """Project declared planes when their display requires scalar identities."""
        item_fields = cls.item_fields_for_plane_components(metadata, plane_components)
        component_values = item_fields.get(
            ViewerWireField.PLANE_COMPONENT_VALUES.value, {}
        )
        scalar_modes = ViewerSlotFamily.separating_wire_values()
        if not any(
            mode in scalar_modes
            for component, mode in component_modes.items()
            if component in component_values
        ):
            return (RuntimeProjectedPayloadItem(payload, source_description),)
        projection = RuntimePlaneAxisValueProjection.preserve(
            axis=metadata.plane_axis,
            axis_size=metadata.source_provenance.source_plane_count,
        )
        source_identity = (
            RequiredSourceComponentMetadata
        )
        return source_identity.project_payload_items(
            RuntimeProjectionSourceIdentityRequest(
                value=metadata.attach_to(payload),
                source_description=source_description,
                variable_components=plane_components,
                plane_projection=projection,
            )
        )

    @classmethod
    def partition_indices(
        cls,
        metadata_items: Iterable[ImagePayloadMetadata | None],
        component_order: tuple[str, ...],
    ) -> tuple[tuple[int, ...], ...]:
        """Group ordered items by the metadata common to one wire batch."""
        return cls.partition_item_fields(
            {} if metadata is None else cls.item_fields(metadata, component_order)
            for metadata in metadata_items
        )

    @staticmethod
    def partition_item_fields(
        fields: Iterable[dict[str, ViewerWireValue]],
    ) -> tuple[tuple[int, ...], ...]:
        """Partition the actual rendered image or geometry fields once."""
        partitions: list[tuple[dict[str, ViewerWireValue], list[int]]] = []
        for index, item_fields in enumerate(fields):
            for partition_fields, indices in partitions:
                if partition_fields == item_fields:
                    indices.append(index)
                    break
            else:
                partitions.append((item_fields, [index]))
        return tuple(tuple(indices) for _fields, indices in partitions)

    @classmethod
    def item_fields(
        cls,
        metadata: ImagePayloadMetadata,
        component_order: tuple[str, ...],
    ) -> dict[str, ViewerWireValue]:
        """Project main-flow metadata through its existing component order."""

        return cls._item_fields(
            metadata,
            tuple(
                AxisFamily.active().named(component_name)
                for component_name in component_order
                if component_name in AxisFamily.active().names()
            ),
            project_singleton=False,
        )

    @classmethod
    def item_fields_for_plane_components(
        cls,
        metadata: ImagePayloadMetadata,
        plane_components: tuple[type[Axis], ...],
    ) -> dict[str, ViewerWireValue]:
        """Project retained image planes, with compiler-owned singleton identity."""

        return cls._item_fields(
            metadata,
            plane_components,
            project_singleton=True,
        )

    @classmethod
    def _item_fields(
        cls,
        metadata: ImagePayloadMetadata,
        plane_components: tuple[type[Axis], ...],
        *,
        project_singleton: bool,
    ) -> dict[str, ViewerWireValue]:
        item_fields = metadata.source_spatial_domain.to_viewer_wire_mapping()
        item_fields[ViewerWireField.IMAGE_METADATA.value] = (
            metadata.to_viewer_image_metadata()
        )
        colour_axis_position = metadata.axis_position(ColourAxis)
        if colour_axis_position is not None:
            item_fields[ViewerWireField.SOURCE_CHANNEL_AXIS.value] = (
                colour_axis_position
            )
        return metadata.plane_axis.populate_stream_plane_fields(
            metadata,
            item_fields,
            project_singleton=project_singleton,
            plane_components=plane_components,
            owner=cls,
            wire_field=ViewerWireField,
        )

    @staticmethod
    def _singleton_plane_component_values(
        metadata: ImagePayloadMetadata,
        plane_components: tuple[type[Axis], ...],
    ) -> dict[str, tuple[ComponentValue, ...]]:
        """Project one exact source plane onto its declared viewer component."""

        plane_metadata = metadata.source_provenance.for_source_plane(
            0
        ).source_component_metadata
        values = {
            component.name: (value,)
            for component in plane_components
            if (
                value := source_component_metadata_raw_value(
                    plane_metadata or {},
                    component,
                )
            )
            is not None
        }
        if len(values) != 1:
            raise ValueError(
                "Viewer stream singleton plane axis requires exactly one exact "
                "component value from the declared plane components; got "
                f"{tuple(values)!r} from {plane_components!r}."
            )
        return values


@dataclass(frozen=True)
class StreamViewerComponentMetadataProjector:
    """Project source metadata onto the viewer's declared component axes."""

    component_order: tuple[str, ...]

    @classmethod
    def for_item_fields(
        cls,
        component_order: Iterable[str],
        item_fields: Mapping[str, ViewerWireValue],
    ) -> StreamViewerComponentMetadataProjector:
        """Exclude components represented by a payload-local plane axis."""

        plane_component_values = item_fields.get(
            ViewerWireField.PLANE_COMPONENT_VALUES.value,
            {},
        )
        if not isinstance(plane_component_values, Mapping):
            raise TypeError("Viewer stream plane_component_values must be a mapping.")
        return cls(
            tuple(
                component
                for component in component_order
                if component not in plane_component_values
            )
        )

    def project_required(
        self,
        *,
        index: int,
        metadata: StreamComponentMetadata,
    ) -> dict[str, ComponentValue]:
        if metadata is None:
            raise ValueError(
                "Viewer streaming requires source component metadata for "
                f"item {index}."
            )
        projected = self.project(metadata)
        missing = tuple(
            component
            for component in self.component_order
            if component not in projected
        )
        if missing:
            raise ValueError(
                "Viewer streaming requires complete source component metadata "
                f"for item {index}; missing {missing!r}. "
                f"metadata={metadata!r}."
            )
        return projected

    def project(
        self,
        metadata: SourceComponentMetadata,
    ) -> dict[str, ComponentValue]:
        projected: dict[str, ComponentValue] = {}
        for component in self.component_order:
            value = self.component_value(metadata, component)
            if value is not None:
                projected[component] = value
        return ViewerComponentMetadataNormalizer(
            DeclaredAxes.of(AxisFamily.active().axes)
        ).normalize(projected)

    def component_value(
        self,
        metadata: SourceComponentMetadata,
        component: str,
    ) -> ComponentValue:
        family = AxisFamily.active()
        if component in family.names():
            value = source_component_metadata_raw_value(
                metadata, family.named(component)
            )
        else:
            value = metadata.get(component)
        if value is None:
            return None
        return ViewerComponentValueParser.parse(
            value,
            context=f"Viewer source metadata component {component!r}",
        )

    def indexed_source_metadata(
        self,
        values: tuple[StreamComponentMetadata, ...],
    ) -> ViewerStreamSourceMetadata:
        return IndexedViewerStreamSourceMetadata(
            metadata_by_index=tuple(
                self.project_required(index=index, metadata=metadata)
                for index, metadata in enumerate(values)
            )
        )

    def path_mapped_source_metadata(
        self,
        metadata_by_path: Mapping[str, StreamComponentMetadata],
    ) -> ViewerStreamSourceMetadata:
        return PathMappedViewerStreamSourceMetadata(
            metadata_by_path={
                path: self.project_required(index=index, metadata=metadata)
                for index, (path, metadata) in enumerate(metadata_by_path.items())
            }
        )


@dataclass(frozen=True)
class StreamSourceComponentMetadataItems:
    """Source component metadata observed by one viewer streaming operation."""

    values: tuple[StreamComponentMetadata, ...]

    @classmethod
    def from_values(
        cls,
        values: Iterable[StreamComponentMetadata],
    ) -> StreamSourceComponentMetadataItems:
        return cls(tuple(values))

    @classmethod
    def from_image_metadata(
        cls,
        metadata: ImagePayloadMetadata,
        *,
        fallback_source_identity: SourceImageIdentity,
    ) -> StreamSourceComponentMetadataItems:
        """Observe exact retained planes, not only their common scalar address.

        These are domain observations, not one route address per emitted image.
        A collapsed image's contributor provenance must not recreate a pixel axis.
        """
        provenance = metadata.source_provenance
        identities = metadata.plane_axis.stream_source_identities(provenance)
        return cls.from_source_identities(
            identities,
            fallback_source_identity=fallback_source_identity,
        )

    @classmethod
    def from_source_identities(
        cls,
        identities: Iterable[SourceImageIdentity],
        *,
        fallback_source_identity: SourceImageIdentity,
    ) -> StreamSourceComponentMetadataItems:
        return cls.from_values(
            identity.with_missing_from(fallback_source_identity).component_metadata
            for identity in identities
        )

    def domain_metadata_items(
        self,
        component_order: tuple[str, ...],
    ) -> StreamComponentDomainMetadataItems:
        projector = StreamViewerComponentMetadataProjector(component_order)
        return tuple(
            projector.project(metadata)
            for metadata in self.values
            if metadata is not None
        )

    def viewer_source_metadata(
        self,
        component_order: tuple[str, ...],
    ) -> ViewerStreamSourceMetadata:
        return StreamViewerComponentMetadataProjector(
            component_order
        ).indexed_source_metadata(self.values)

    def complete_component_order(
        self,
        component_order: Iterable[str],
    ) -> tuple[str, ...]:
        """Return components with concrete metadata in every streamed item."""
        order = tuple(str(component) for component in component_order)
        if not self.values:
            return order
        projector = StreamViewerComponentMetadataProjector(order)
        complete: list[str] = []
        for component in order:
            if all(
                metadata is not None
                and projector.component_value(metadata, component) is not None
                for metadata in self.values
            ):
                complete.append(component)
        return tuple(complete)

    def include_observed_values(
        self,
        name_map: StreamComponentNameMap,
        component_order: tuple[str, ...],
    ) -> None:
        for metadata in self.values:
            if metadata is None:
                continue
            for component in component_order:
                value = source_metadata_value(metadata, component)
                if value is None:
                    continue
                name_map.include_observed_value(component, value)
