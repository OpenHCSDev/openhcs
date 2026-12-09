"""Shared stream component semantics for image and artifact outputs."""

from __future__ import annotations

from collections.abc import Mapping
from dataclasses import dataclass, replace

from polystore.streaming.viewer_transport import (
    DisplayComponentToken,
    DisplayModeToken,
    ViewerStreamBackendKwargs,
    ViewerStreamMessageContext,
    ViewerStreamProducer,
    ViewerStreamSourceMetadata,
    ViewerDisplayConfigABC,
)
from zmqruntime.viewer_protocol import (
    ViewerComponentMetadataPayload,
    ViewerWireValue,
)

from openhcs.core.steps.stream_component_domains import (
    StreamComponentDomainMetadataItems,
    StreamComponentDomainProviders,
    StreamComponentNameMap,
    StreamComponentNameMetadata,
    StreamMetadataRoot,
    StreamMetadataRootAuthority,
)
from openhcs.core.steps.stream_payload_metadata_projector import (
    StreamComponentMetadata,
    StreamSourceComponentMetadataItems,
    StreamViewerComponentMetadataProjector,
)

from openhcs.runtime.viewer.viewer_batch_payloads import (
    ViewerComponentAxisSemantics,
    ViewerComponentAxisSemanticsFactory,
)
from openhcs.runtime.viewer.viewer_component_domain import ViewerComponentValueDomainPayload
from openhcs.runtime.viewer.viewer_component_system import (
    ViewerComponentLayout,
    ViewerObjectDisplayConfigInput,
)
from openhcs.core.config.streaming_config_factory import StreamingViewerSurface


@dataclass(frozen=True)
class StreamScopedDisplayConfig(ViewerDisplayConfigABC):
    """Display config restricted to components addressable by one stream request."""

    base: ViewerDisplayConfigABC
    component_order: tuple[str, ...]

    @classmethod
    def for_source_provenance(
        cls,
        base: ViewerDisplayConfigABC,
        provenance: SourceImageProvenance,
    ) -> ViewerDisplayConfigABC:
        """Consume the source owner's scalar-coordinate requirements."""
        order = tuple(str(component) for component in base.COMPONENT_ORDER)
        required = provenance.required_scalar_components(order)
        return base if required == order else cls(base, required)

    @property
    def COMPONENT_ORDER(self) -> tuple[str, ...]:
        return self.component_order

    def component_modes(
        self,
    ) -> Mapping[DisplayComponentToken, DisplayModeToken]:
        """Retain the complete typed display config across a scoped route.

        ``COMPONENT_ORDER`` controls which axes one stream request addresses.
        Component modes remain properties of the display config itself and
        must not be discarded merely because an axis is absent from this
        particular request.
        """

        return self.base.component_modes()

    def display_payload_extra(self) -> dict[str, ViewerWireValue]:
        """Retain backend-specific display fields while scoping component axes."""

        return dict(self.base.display_payload_extra())


@dataclass(frozen=True)
class StreamComponentMessageExtraPayload(ViewerComponentMetadataPayload):
    """Viewer wire payload declaring stream component domains and display names."""

    @classmethod
    def from_axis_semantics(
        cls,
        *,
        component_axis_semantics: ViewerComponentAxisSemantics,
        component_names_metadata: StreamComponentNameMetadata,
    ) -> StreamComponentMessageExtraPayload:
        return cls(
            component_names_metadata=component_names_metadata,
            component_value_domain=component_axis_semantics.to_wire_mapping(),
        )


@dataclass(frozen=True)
class StreamComponentMessageExtraAuthority:
    """Build viewer wire metadata that declares component domains and display names."""

    viewer_surface: StreamingViewerSurface
    source_metadata_items: StreamSourceComponentMetadataItems
    metadata_roots: tuple[StreamMetadataRoot, ...]
    domain_providers: StreamComponentDomainProviders

    @classmethod
    def from_context(
        cls,
        viewer_surface: StreamingViewerSurface,
        *,
        context: ExecutingContext,
        source_metadata_items: StreamSourceComponentMetadataItems,
    ) -> StreamComponentMessageExtraAuthority:
        viewer_surface = cls._scope_to_complete_components(
            viewer_surface,
            source_metadata_items,
        )
        display_input = ViewerObjectDisplayConfigInput(viewer_surface.display_config)
        metadata_roots = StreamMetadataRootAuthority.from_context(context).roots()
        return cls(
            viewer_surface=viewer_surface,
            source_metadata_items=source_metadata_items,
            metadata_roots=metadata_roots,
            domain_providers=StreamComponentDomainProviders.from_layout(
                context=context,
                layout=display_input.layout(),
                metadata_roots=metadata_roots,
            ),
        )

    @classmethod
    def from_viewer_surface(
        cls,
        viewer_surface: StreamingViewerSurface,
        *,
        source_metadata_items: StreamSourceComponentMetadataItems,
    ) -> StreamComponentMessageExtraAuthority:
        viewer_surface = cls._scope_to_complete_components(
            viewer_surface,
            source_metadata_items,
        )
        return cls(
            viewer_surface=viewer_surface,
            source_metadata_items=source_metadata_items,
            metadata_roots=StreamMetadataRootAuthority.from_source_identity(
                viewer_surface.source,
            ).roots(),
            domain_providers=StreamComponentDomainProviders(()),
        )

    @staticmethod
    def _scope_to_complete_components(
        viewer_surface: StreamingViewerSurface,
        source_metadata_items: StreamSourceComponentMetadataItems,
    ) -> StreamingViewerSurface:
        component_order = (
            ViewerObjectDisplayConfigInput(viewer_surface.display_config)
            .layout()
            .component_order
        )
        complete_component_order = source_metadata_items.complete_component_order(
            component_order
        )
        if complete_component_order == component_order:
            return viewer_surface
        return replace(
            viewer_surface,
            display_config=StreamScopedDisplayConfig(
                base=viewer_surface.display_config,
                component_order=complete_component_order,
            ),
        )

    @property
    def display_input(self) -> ViewerObjectDisplayConfigInput:
        return ViewerObjectDisplayConfigInput(self.viewer_surface.display_config)

    @property
    def layout(self) -> ViewerComponentLayout:
        return self.display_input.layout()

    @property
    def metadata_items(self) -> StreamComponentDomainMetadataItems:
        return (
            *self.domain_providers.domain_metadata_items(),
            *self.source_metadata_items.domain_metadata_items(
                self.layout.component_order
            ),
        )

    @property
    def component_axis_semantics(self) -> ViewerComponentAxisSemantics:
        return ViewerComponentAxisSemanticsFactory.from_display_config(
            display_config=self.display_input,
            value_domain=ViewerComponentValueDomainPayload.from_component_metadata(
                component_layout=self.layout,
                metadata_items=self.metadata_items,
            ),
        )

    def component_names_metadata(
        self,
        component_order: tuple[str, ...],
    ) -> StreamComponentNameMetadata:
        metadata = StreamComponentNameMap()
        self.domain_providers.include_display_names(metadata)
        self.source_metadata_items.include_observed_values(
            metadata,
            component_order,
        )
        return metadata

    def payload(self) -> StreamComponentMessageExtraPayload:
        component_axis_semantics = self.component_axis_semantics
        return StreamComponentMessageExtraPayload.from_axis_semantics(
            component_axis_semantics=component_axis_semantics,
            component_names_metadata=self.component_names_metadata(
                component_axis_semantics.component_order,
            ),
        )

    def message_context(
        self,
        images_dir: str | None = None,
    ) -> ViewerStreamMessageContext:
        return ViewerStreamMessageContext(
            message_extra=self.payload().to_wire_mapping(),
            images_dir=images_dir,
        )

    def viewer_backend_kwargs(
        self,
        *,
        producer: ViewerStreamProducer,
        source_metadata: ViewerStreamSourceMetadata | None = None,
        images_dir: str | None = None,
    ) -> ViewerStreamBackendKwargs:
        if source_metadata is None:
            source_metadata = self.source_metadata_items.viewer_source_metadata(
                self.layout.component_order
            )
        return self.viewer_surface.viewer_backend_kwargs(
            producer=producer,
            source_metadata=source_metadata,
            message_context=self.message_context(images_dir=images_dir),
        )

    def path_mapped_source_metadata(
        self,
        metadata_by_path: Mapping[str, StreamComponentMetadata],
        *,
        item_fields: Mapping[str, ViewerWireValue] | None = None,
    ) -> ViewerStreamSourceMetadata:
        projector = StreamViewerComponentMetadataProjector(self.layout.component_order)
        if item_fields is not None:
            projector = StreamViewerComponentMetadataProjector.for_item_fields(
                self.layout.component_order,
                item_fields,
            )
        return projector.path_mapped_source_metadata(metadata_by_path)
