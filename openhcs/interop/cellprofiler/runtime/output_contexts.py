"""CellProfiler output value and source-context policies."""

from __future__ import annotations
from arraypipe.payload.runtime_image_values import ImagePayload, ImagePayloadMetadata

from dataclasses import dataclass

from arraypipe.dataset_sources.source_voxel_spacing import SourceVoxelSpacing

from openhcs.interop.cellprofiler.runtime.output_record_request import (
    CellProfilerOutputRecordRequest,
)


@dataclass(frozen=True, slots=True)
class CellProfilerObjectLabelOutputSourceContext:
    """Source provenance and CP parent-image context for one object-label output."""

    source_payload: ImagePayload
    parent_image_payload: ImagePayload | None

    @property
    def source_metadata(self) -> ImagePayloadMetadata:
        """Return metadata for the declared source payload."""
        return self.source_payload.metadata

    @property
    def parent_image_source_voxel_spacing(self) -> SourceVoxelSpacing:
        """Return spacing stamped from the CP parent image, or absence."""
        if self.parent_image_payload is None:
            return SourceVoxelSpacing()
        metadata: ImagePayloadMetadata = self.parent_image_payload.metadata
        return metadata.source_voxel_spacing

    def for_source_context_record(self, object_labels, request: CellProfilerOutputRecordRequest) -> None:
        """Handle source_context presence for ObjectLabelsOutputRecorder.record."""
        object_labels.validate_source_alignment(request.spec.name)
