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

from openhcs.core.axes.axis_declarations import AxisFamily
from openhcs.core.payload.runtime_image_values import ImagePayloadMetadata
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

StreamComponentMetadata = SourceComponentMetadata | None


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
