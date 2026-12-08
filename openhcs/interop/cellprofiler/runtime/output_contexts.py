"""CellProfiler output value and source-context policies."""

from __future__ import annotations

from abc import ABC
from dataclasses import dataclass, replace
from openhcs.core.source.source_voxel_spacing import SourceVoxelSpacing
from openhcs.interop.cellprofiler.runtime.output_record_request import (
    CellProfilerOutputRecordRequest,
)
from openhcs.core.steps.function_runtime import RuntimeCallableArgument


@dataclass(frozen=True, slots=True)
class CellProfilerObjectLabelOutputSourceContext:
    """Source provenance and CP parent-image context for one object-label output."""

    source_payload: RuntimeCallableArgument
    parent_image_payload: RuntimeCallableArgument | None

    @property
    def source_metadata(self):
        """Return metadata for the declared source payload."""
        return self.source_payload.metadata

    @property
    def parent_image_source_voxel_spacing(self) -> SourceVoxelSpacing:
        """Return spacing stamped from the CP parent image, or absence."""
        if self.parent_image_payload is None:
            return SourceVoxelSpacing()
        return self.parent_image_payload.metadata.source_voxel_spacing

    def for_source_context_record(self, object_labels, request: CellProfilerOutputRecordRequest) -> None:
        """Handle source_context presence for ObjectLabelsOutputRecorder.record."""
        if self.source_payload is not None:
            object_labels.validate_source_alignment(request.spec.name)


class InputObjectLabelWithoutParentImageOutputSourceContextPolicyMixin(
    ABC,
):
    """Use input object-label provenance without declaring a CP parent image."""

    @classmethod
    def source_context(
        cls,
        request: CellProfilerOutputRecordRequest,
    ) -> CellProfilerObjectLabelOutputSourceContext:
        return replace(
            super().source_context(request),
            parent_image_payload=None,
        )
