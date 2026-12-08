from __future__ import annotations

from dataclasses import dataclass, field
from typing import Self

from pydantic import StrictInt
from python_introspect import JsonObject, JsonValue

from formbridge.contracts import AgentError, AgentResultEnvelope, AgentWarning
from openhcs.agent.dto.common import ImageSampleWindowFields
from openhcs.agent.dto.execution_connection import ExecutionConnectionSpec
from openhcs.agent.dto.viewer import (
    ObservedRouteKeyMixin,
    ViewerWindowLayerPayloadAssociation,
    ViewerWindowPayloadRequest,
)
from openhcs.agent.dto.viewer_window_control_request import (
    VIEWER_WINDOW_CONTROL_TIMEOUT_MS_DEFAULT,
    ViewerWindowControlRequest,
)
from openhcs.runtime.viewer.viewer_array_summary import ViewerShapeCoordinateBounds
from openhcs.runtime.viewer.viewer_control_options import (
    SampleControlFields,
    ViewerPayloadControlOptions,
    ViewerShapePayloadProjection,
)
from openhcs.runtime.viewer.viewer_controls import (
    ViewerImageSpatialSampleControls,
    ViewerPayloadProjectionOptions,
)
from openhcs.runtime.viewer.viewer_payload_summary import ViewerPayloadContent
from openhcs.runtime.viewer.viewer_protocol import ViewerProjectionRecord


@dataclass(frozen=True, slots=True, kw_only=True)
class ViewerWindowImageSampleRequest(
    SampleControlFields,
    ImageSampleWindowFields,
    ViewerWindowControlRequest,
):
    axis_indices: tuple[int, ...] | dict[str, int] | None = None
    max_records: int = 3
    """Maximum matched image records returned in the MCP result."""

    def __post_init__(self) -> None:
        if self.y < 0 or self.x < 0:
            raise ValueError("Sample origin y/x must be nonnegative.")
        if self.height <= 0 or self.width <= 0:
            raise ValueError("Sample height/width must be positive.")
        if self.max_records < 0:
            raise ValueError("max_records must be nonnegative.")

    @classmethod
    def from_fields(
        cls,
        *,
        connection: ExecutionConnectionSpec,
        timeout_ms: int = VIEWER_WINDOW_CONTROL_TIMEOUT_MS_DEFAULT,
        route_key: str | None = None,
        axis_indices: tuple[int, ...] | list[int] | dict[str, int] | None = None,
        y: int = 0,
        x: int = 0,
        height: int = 32,
        width: int = 32,
        include_array_values: bool = False,
        max_array_elements: int = 4096,
        max_records: int = 3,
    ) -> Self:
        return cls(
            connection=connection,
            timeout_ms=timeout_ms,
            route_key=route_key,
            axis_indices=cls.axis_indices_from_fields(axis_indices),
            y=y,
            x=x,
            height=height,
            width=width,
            include_array_values=include_array_values,
            max_array_elements=max_array_elements,
            max_records=max_records,
        )

    def as_tool_arguments(self) -> dict[str, JsonValue]:
        payload = self.connection_tool_arguments()
        payload.update(
            {
                "route_key": self.route_key,
                "axis_indices": self.axis_indices_to_tool_value(self.axis_indices),
                "y": self.y,
                "x": self.x,
                "height": self.height,
                "width": self.width,
                "include_array_values": self.include_array_values,
                "max_array_elements": self.max_array_elements,
                "max_records": self.max_records,
            }
        )
        return payload

    @property
    def array_slices(self) -> tuple[tuple[int, int], tuple[int, int]]:
        return ((self.y, self.y + self.height), (self.x, self.x + self.width))

    @property
    def protocol_max_array_elements(self) -> int:
        return self.max_array_elements if self.include_array_values else 0

    def payload_request(self) -> ViewerWindowPayloadRequest:
        return ViewerWindowPayloadRequest(
            connection=self.connection,
            timeout_ms=self.timeout_ms,
            include_response=False,
            payload_projection=ViewerPayloadProjectionOptions(
                controls=ViewerImageSpatialSampleControls.from_overrides(
                    route_key=self.route_key,
                    axis_indices=self.axis_indices,
                    include_array_values=True,
                    max_array_elements=self.protocol_max_array_elements,
                    array_slices=self.array_slices,
                    include_shape_payloads=False,
                )
            ),
        )

    def for_request_sample_image(self, auto_selected_route_key, image_layer_route_keys, local_warnings: list[AgentWarning], local_errors: list[AgentError], result, resolved_route_key, route_selection_failed):
        """Handle request presence for ViewerWindowService.sample_image."""
        if self.route_key is None:
            if len(image_layer_route_keys) == 1:
                auto_selected_route_key = image_layer_route_keys[0]
                resolved_route_key = auto_selected_route_key
                local_warnings.append(AgentWarning(code='viewer_image_route_auto_selected', message='No route_key was supplied; MCP selected the only viewer layer containing image payloads.', hint=f'Pass route_key={auto_selected_route_key!r} to make future sampling explicit.'))
            elif len(image_layer_route_keys) > 1:
                local_errors.append(AgentError(code='viewer_image_route_ambiguous', message='No route_key was supplied and the viewer contains multiple layers with image payloads.', hint='Pass one of candidate_image_route_keys as route_key.'))
                route_selection_failed = True
            elif not result.errors:
                local_errors.append(AgentError(code='viewer_image_layer_unavailable', message='Viewer payload query returned no image payload records.', hint='Use openhcs_get_viewer_window_state or openhcs_get_viewer_window_payloads to inspect available layers, or stream an image layer first.'))
                route_selection_failed = True
        return (auto_selected_route_key, resolved_route_key, route_selection_failed)


@dataclass(frozen=True, slots=True, kw_only=True)
class ViewerWindowRoiSummaryRequest(ViewerWindowControlRequest):
    route_key: str | None = None
    axis_indices: tuple[int, ...] | dict[str, int] | None = None
    max_rois: int = 512
    max_examples: int = 5

    def __post_init__(self) -> None:
        if self.max_rois < 0:
            raise ValueError("max_rois must be nonnegative.")
        if self.max_examples < 0:
            raise ValueError("max_examples must be nonnegative.")

    @classmethod
    def from_fields(
        cls,
        *,
        connection: ExecutionConnectionSpec,
        timeout_ms: int = VIEWER_WINDOW_CONTROL_TIMEOUT_MS_DEFAULT,
        route_key: str | None = None,
        axis_indices: tuple[int, ...] | list[int] | dict[str, int] | None = None,
        max_rois: int = 512,
        max_examples: int = 5,
    ) -> Self:
        return cls(
            connection=connection,
            timeout_ms=timeout_ms,
            route_key=route_key,
            axis_indices=cls.axis_indices_from_fields(axis_indices),
            max_rois=max_rois,
            max_examples=max_examples,
        )

    def as_tool_arguments(self) -> dict[str, JsonValue]:
        payload = self.connection_tool_arguments()
        payload.update(
            {
                "route_key": self.route_key,
                "axis_indices": self.axis_indices_to_tool_value(self.axis_indices),
                "max_rois": self.max_rois,
                "max_examples": self.max_examples,
            }
        )
        return payload

    def payload_request(self) -> ViewerWindowPayloadRequest:
        return ViewerWindowPayloadRequest(
            connection=self.connection,
            timeout_ms=self.timeout_ms,
            include_response=False,
            payload_projection=ViewerPayloadProjectionOptions(
                controls=ViewerPayloadControlOptions.from_overrides(
                    route_key=self.route_key,
                    axis_indices=self.axis_indices,
                    include_array_values=False,
                    include_shape_payloads=True,
                    max_shape_payloads=self.max_rois,
                ),
                max_total_shape_payloads=self.max_rois,
                shape_payload_projection=ViewerShapePayloadProjection.SUMMARY,
            ),
        )


@dataclass(frozen=True, slots=True, kw_only=True)
class ViewerWindowImageSampleRecord(
    ViewerWindowLayerPayloadAssociation, ViewerPayloadContent,
):
    """Layer association composes independently with original payload content."""


@dataclass(frozen=True, slots=True, kw_only=True)
class ViewerWindowImageSampleResult(ObservedRouteKeyMixin, AgentResultEnvelope):
    requested_route_key: str | None = None
    auto_selected_route_key: str | None = None
    candidate_image_route_keys: tuple[str, ...] = ()
    array_slices: tuple[tuple[int, int], tuple[int, int]] = ((0, 0), (0, 0))
    record_count: int = 0
    returned_record_count: int = 0
    records_truncated_count: int = 0
    total_payload_record_count: int = 0
    raw_image_record_count: int = 0
    filtered_out_image_record_count: int = 0
    non_image_record_count: int = 0
    axis_filter_applied_by_viewer: bool = True
    client_side_axis_filter_applied: bool = False
    sample_protocol_supported: bool = False
    sample_included_count: int = 0
    sample_omitted_count: int = 0
    records: tuple[ViewerWindowImageSampleRecord, ...] = ()


@dataclass(frozen=True, slots=True, kw_only=True)
class ViewerWindowRoiNumericStatistics(ViewerProjectionRecord):
    min: float
    median: float
    mean: float
    max: float


@dataclass(frozen=True, slots=True, kw_only=True)
class ViewerWindowRoiMetadataFields:
    """Shared ROI analysis metadata fields carried across wire and projection records."""

    label: JsonValue = None
    area: JsonValue = None
    perimeter: JsonValue = None
    source_spatial_shape_yx: JsonValue = None


@dataclass(frozen=True, slots=True, kw_only=True)
class ViewerWindowRoiExample(ViewerWindowRoiMetadataFields, ViewerProjectionRecord):
    """Known projection fields; analysis metadata values remain extensible JSON."""

    type: JsonValue = None
    centroid_yx: JsonValue = None
    bbox_yxyx: JsonValue = None


@dataclass(frozen=True, slots=True, kw_only=True)
class ViewerWindowRoiPayloadSummary(ViewerWindowLayerPayloadAssociation):
    path: str
    components: JsonObject
    axis_indices: tuple[StrictInt, ...]
    roi_count: StrictInt
    returned_roi_count: StrictInt
    roi_count_exact: bool
    roi_member_count: StrictInt
    returned_roi_member_count: StrictInt
    roi_duplicate_member_count: StrictInt
    roi_payloads_truncated: bool
    area: ViewerWindowRoiNumericStatistics | None
    perimeter: ViewerWindowRoiNumericStatistics | None
    bounds_yx: ViewerShapeCoordinateBounds | None
    coordinate_count: StrictInt | None
    spatial_origin_yx: tuple[StrictInt, StrictInt] | None
    source_spatial_shape_yx: tuple[StrictInt, StrictInt] | None
    out_of_source_bounds_count: StrictInt | None
    example_rois: tuple[ViewerWindowRoiExample, ...]


@dataclass(frozen=True, slots=True, kw_only=True)
class ViewerWindowRoiSummaryResult(ObservedRouteKeyMixin, AgentResultEnvelope):
    layer_count: int = 0
    payload_record_count: int = 0
    payload_type_counts: dict[str, int] = field(default_factory=dict)
    roi_payload_count: int = 0
    total_roi_count: int = 0
    returned_roi_count: int = 0
    roi_count_exact: bool = True
    total_roi_member_count: int = 0
    returned_roi_member_count: int = 0
    roi_payloads_truncated: bool = False
    payloads: tuple[ViewerWindowRoiPayloadSummary, ...] = ()
