from __future__ import annotations

from abc import ABC, abstractmethod
from collections.abc import Sequence
from dataclasses import dataclass, field
from typing import Any

from openhcs.core.axes.axis_declarations import Axis
from openhcs.core.payload.runtime_image_values import (
    RuntimeSliceProjectionDeclarationError,
    as_runtime_value,
)
from openhcs.core.payload.runtime_plane_projection import (
    RuntimePlaneAxisValueProjection,
    RuntimeSlicePlaneAxis,
)
from openhcs.core.payload.runtime_slice_projection import (
    RuntimeProjectedPayloadItem,
    RuntimeProjectionData,
    RuntimeProjectionPlaneMetadata,
    RuntimeSliceProjection,
)


def preserved_image_plane_projection(
    value: Any,
    projector: RuntimePlaneAxisProjector,
    source_aliases: tuple[str, ...] = (),
) -> RuntimePlaneAxisValueProjection | None:
    """Resolve a value's declared leading plane axis against one invocation."""

    plane_axis = RuntimeSliceProjection.declared_plane_axis(value)
    return plane_axis.resolve_preserved_image_projection(
        value, projector, source_aliases, RuntimeSliceProjection
    )


def preserve_declared_image_payload_axis(
    projector: RuntimePlaneAxisProjector,
    output_value: Any,
    *,
    source_payload: Any = None,
) -> RuntimePlaneAxisValueProjection | None:
    """Preserve the plane axis declared by the output, else by its source."""

    def declared_axis(value: Any) -> type[RuntimePlaneAxis]:
        return RuntimeSliceProjection.declared_plane_axis(value).resolve_declared_axis(
            value, RuntimeSliceProjection
        )

    owner = (
        declared_axis(output_value).leading_owner_value(output_value)
        or declared_axis(source_payload).leading_owner_value(source_payload)
    )
    if owner is None:
        return None
    return preserved_image_plane_projection(owner, projector)


@dataclass(frozen=True)
class RuntimeProjectionSourceIdentityRequest:
    """Nominal request for runtime-slice projection with source identity rules."""

    value: RuntimeProjectionData
    source_description: str
    variable_components: Sequence[type[Axis]] = field(default_factory=tuple)
    plane_projection: RuntimePlaneAxisValueProjection | None = None

    def runtime_slice_count(self) -> int | None:
        """Return a count only when a nominal declaration selects stack semantics."""
        if self.plane_projection is not None:
            return self.plane_projection.axis_size
        declared_count = RuntimeSliceProjection.slice_count_from_values((self.value,))
        if declared_count is not None:
            return declared_count
        if not self.variable_components:
            return None
        raise RuntimeSliceProjectionDeclarationError(
            "Variable-component runtime projection requires a nominal payload "
            "with RuntimeSlicePlaneAxis; source provenance and ndarray "
            "shape cannot declare the runtime axis."
        )

    def projected_value(
        self, context: RuntimePlaneAxisValueProjection
    ) -> RuntimeProjectionData:
        """Project only through the axis declared by this request."""
        return RuntimeSliceProjection.value_for_slice(self.value, context)

    def source_plane_indices(
        self,
        context: RuntimePlaneAxisValueProjection,
    ) -> tuple[int, ...] | None:
        """Return exact provenance projection for the request-declared stack axis."""
        source_plane_count = as_runtime_value(
            self.value
        ).image_metadata.source_provenance.source_plane_count
        if source_plane_count == 0:
            return None
        if source_plane_count != context.axis_size:
            raise ValueError(
                "Runtime stack source provenance must exactly match the declared "
                f"variable-component axis: {source_plane_count} != {context.axis_size}."
            )
        return (context.require_plane_index(),)

    def plane_metadata(
        self,
        context: RuntimePlaneAxisValueProjection,
    ) -> RuntimeProjectionPlaneMetadata | None:
        """Return plane identity derived from this request's declared axis."""
        return RuntimeProjectionPlaneMetadata(
            plane_indices=(context.require_plane_index(),),
            plane_shape=(context.axis_size,),
            source_plane_indices=self.source_plane_indices(context) or (),
        )

    def slice_description(self, slice_index: int) -> str:
        """Return the diagnostic description for one projected runtime slice."""
        return f"{self.source_description} runtime slice {slice_index}"


class RuntimeProjectionSourceIdentityRequirement(ABC):
    """How strictly each projected runtime slice must carry source identity."""

    @classmethod
    @abstractmethod
    def validate_stack_value(
        cls,
        value: RuntimeProjectionData,
        slice_count: int,
        *,
        source_description: str,
    ) -> None:
        """Validate whether projected stack slices can be addressed."""

    @classmethod
    def project_payload_items(
        cls,
        request: RuntimeProjectionSourceIdentityRequest,
    ) -> tuple[RuntimeProjectedPayloadItem, ...]:
        """Return the request's value projected onto its runtime slices."""
        value = request.value
        slice_count = request.runtime_slice_count()
        if slice_count is None:
            return (
                RuntimeProjectedPayloadItem(
                    value=value,
                    source_description=request.source_description,
                ),
            )
        cls.validate_stack_value(
            value,
            slice_count,
            source_description=request.source_description,
        )
        projection = request.plane_projection or RuntimePlaneAxisValueProjection.preserve(
            axis=RuntimeSlicePlaneAxis,
            axis_size=slice_count,
        )
        items: list[RuntimeProjectedPayloadItem] = []
        for slice_index in range(slice_count):
            context = projection.selected_plane(slice_index)
            items.append(
                RuntimeProjectedPayloadItem(
                    value=request.projected_value(context),
                    source_description=request.slice_description(slice_index),
                    runtime_plane_metadata=request.plane_metadata(context),
                )
            )
        return tuple(items)


class OptionalSourceIdentity(RuntimeProjectionSourceIdentityRequirement):
    """Projected slices may omit per-slice source identity."""

    @classmethod
    def validate_stack_value(
        cls,
        value: RuntimeProjectionData,
        slice_count: int,
        *,
        source_description: str,
    ) -> None:
        del value, slice_count, source_description


class RequiredSourceComponentMetadata(RuntimeProjectionSourceIdentityRequirement):
    """Each projected slice must carry its source component metadata."""

    @classmethod
    def validate_stack_value(
        cls,
        value: RuntimeProjectionData,
        slice_count: int,
        *,
        source_description: str,
    ) -> None:
        validate_source_plane_component_metadata(
            value,
            slice_count,
            source_description=source_description,
        )


def validate_source_plane_component_metadata(
    value: RuntimeProjectionData,
    slice_count: int,
    *,
    source_description: str,
) -> None:
    """Require one source component-metadata record per projected slice."""
    plane_metadata = (
        value.metadata
        .with_indexed_source_plane_provenance(slice_count)
        .source_image_provenance_planes.component_metadata
    )
    if not plane_metadata or any(item is None for item in plane_metadata):
        raise ValueError(
            "Runtime payload stack projection requires complete per-slice "
            f"component metadata for {source_description}; refusing to drop "
            "unaddressed slices."
        )
    if len(plane_metadata) == slice_count:
        return
    raise ValueError(
        "Runtime payload stack metadata cardinality mismatch: "
        f"{len(plane_metadata)} metadata entries for {slice_count} runtime "
        f"slices in {source_description}."
    )
