"""Rendered ROI outputs: geometric domains, not image pixel axes."""

from __future__ import annotations

from dataclasses import dataclass

from arraypipe.materialization.outputs import Output
from arraypipe.source.source_image_identity import (
    SourceComponentMetadata,
    SourceImageIdentity,
)
from arraypipe.steps.stream_payload_metadata_projector import StreamSourceComponentMetadataItems
from zmqruntime.viewer_protocol import ViewerWireValue

from arraypipe.payload.roi_point_metadata import ROIFractionalZ
from arraypipe.payload.roi_source_metadata import ROIArchiveSourceMetadata


@dataclass(frozen=True)
class ROIOutput(Output):
    """A rendered ROI carries a geometric domain, not an image pixel axis."""

    @property
    def source_component_domain(self) -> tuple[SourceComponentMetadata, ...] | None:

        if self.metadata is None:
            return None
        return ROIArchiveSourceMetadata(self.content).source_component_domain(
            self.metadata
        )

    @property
    def viewer_source_identity(self) -> SourceImageIdentity | None:
        domain = self.source_component_domain
        if domain is None:
            return super().viewer_source_identity
        identity = self.source_identity
        return SourceImageIdentity(
            path=identity.path if identity is not None else None,
            component_metadata=domain[0],
        )

    def stream_source_metadata_items(
        self,
        fallback_source_identity: SourceImageIdentity,
    ) -> StreamSourceComponentMetadataItems:
        domain = self.source_component_domain
        if domain is None:
            return super().stream_source_metadata_items(fallback_source_identity)
        return StreamSourceComponentMetadataItems.from_values(domain)

    def viewer_item_fields(self) -> dict[str, ViewerWireValue]:
        image_fields = super().viewer_item_fields()
        metadata = self.metadata
        if metadata is None:
            return dict(image_fields)
        return ROIArchiveSourceMetadata(self.content).stream_item_fields(
            metadata, image_fields,
        )


@dataclass(frozen=True)
class PointROIOutput(ROIOutput):
    """A point archive's represented source domain is geometric, not pixel planes."""

    @property
    def source_component_domain(self) -> tuple[SourceComponentMetadata, ...]:

        if self.metadata is None:
            raise ValueError("Point ROI output requires exact source metadata.")
        domain = ROIFractionalZ.source_component_domain(self.content, self.metadata)
        if domain is None:
            raise ValueError("Point ROI output requires fractional-Z metadata.")
        return domain
