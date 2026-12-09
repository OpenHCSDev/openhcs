from __future__ import annotations

from collections.abc import Mapping
from typing import Iterable

from zmqruntime.viewer_protocol import ViewerWireField, ViewerWireValue

from openhcs.core.axes.axis_declarations import AxisFamily, ColourAxis
from openhcs.core.payload.runtime_image_values import ImagePayloadMetadata
from openhcs.core.payload.runtime_plane_projection import RuntimePlaneAxisValueProjection
from openhcs.core.payload.runtime_projection_source_identity import (
    RequiredSourceComponentMetadata,
    RuntimeProjectionSourceIdentityRequest,
)
from openhcs.core.payload.runtime_slice_projection import RuntimeProjectedPayloadItem
from openhcs.core.source.source_matching import source_component_metadata_raw_value
from openhcs.runtime.viewer.viewer_component_coordinates import ComponentValue
from openhcs.runtime.viewer.viewer_display import ViewerSlotFamily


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
