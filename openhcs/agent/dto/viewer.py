"""DTOs for agent-facing viewer window interactions."""

from __future__ import annotations

from abc import ABC, abstractmethod
from collections.abc import Mapping
from dataclasses import dataclass, field
from typing import Annotated, ClassVar, Self, cast

from metaclass_registry import AutoRegisterMeta
from polystore.streaming.identity import StreamProducerIdentity
from polystore.streaming_constants import StreamingDataType
from formbridge.services.window_snapshot import (
    WindowSnapshotCaptureScope,
    WindowSnapshotCaptureSpec,
    WindowSnapshotFrameCondition,
    WindowVisualObservation,
)
from python_introspect import (
    JsonObject,
    JsonValue,
    dataclass_from_mapping,
    project_dataclass,
    to_jsonable,
)
from pydantic import BeforeValidator, StrictFloat, StrictInt
from zmqruntime.timeouts import OperationDeadline
from zmqruntime.viewer_protocol import (
    ViewerImageIntensityControlOptions,
    ViewerNativeImageIntensityPresentation,
    ViewerNativeLayerTransform,
    ViewerNativeViewportPresentation,
)

from openhcs.agent.dto.common import ImageSampleWindowFields, SCHEMA_VERSION
from formbridge.contracts import (
    AgentCliArgumentSpec,
    AgentCliRequest,
    AgentError,
    AgentResourceRef,
    AgentResultEnvelope,
    AgentWarning,
)
from openhcs.agent.dto.execution_connection import (
    ExecutionConnectionFields,
    ExecutionConnectionSpec,
)
from openhcs.agent.dto.viewer_window_control_request import (
    VIEWER_WINDOW_CONTROL_TIMEOUT_MS_DEFAULT,
    ViewerWindowControlRequest,
)
from openhcs.agent.path_policy import DEFAULT_AGENT_WINDOW_SNAPSHOT_DIR
from openhcs.core.config.streaming_config_declarations import ViewerType
from openhcs.core.source.source_matching import RegistryKeySkipIfNoKeyMixin3
from openhcs.runtime.viewer.viewer_controls import (
    FeatureSelectionFields,
    SampleControlFields,
    ViewerImageSpatialSampleControls,
    ViewerMeasurementCoordinates,
    ViewerPolylineMeasurement,
    ViewerRegionMeasurement,
    ViewerPolylineControlOptions,
    ViewerRegionControlOptions,
    ViewerIntensityWindowControlOptions,
    ViewerLayerIsolationControlOptions,
    ViewerLayerRetirementControlOptions,
    ViewerNavigationControlOptions,
    ViewerNavigationSelectionFields,
    ViewerNativeDimensions,
    ViewerPayloadControlOptions,
    ViewerPayloadProjectionOptions,
    ViewerShapePayloadProjection,
    ViewerStateControlOptions,
)
from openhcs.runtime.viewer.viewer_protocol import (
    ViewerPayloadSummary,
    ViewerPayloadRecord,
    ViewerPayloadContent,
    ViewerProjectionRecord,
    ViewerShapeCoordinateBounds,
    ViewerControlField,
    ViewerControlResponseField,
    ViewerControlMessageType,
    OpenHCSViewerControlMessageType,
    ViewerImageColorControlOptions,
    ViewerNativeImageColorPresentation,
    ViewerNativeWindowControlOptions,
    ViewerNativeWindowState,
    ViewerLayerRetirementResult,
)
from zmqruntime.viewer_protocol import ViewerProtocolStatus


@dataclass(frozen=True, slots=True)
class ViewerWindowDescriptor:
    """Agent-facing identity for the viewer window that produced a resource."""

    viewer_type: ViewerType
    title: str

    @classmethod
    def from_wire_fields(
        cls,
        *,
        viewer_wire_value: str,
        title: str,
    ) -> Self:
        return cls(
            viewer_type=ViewerType(viewer_wire_value),
            title=title,
        )

    def for_payload_from_wire_mapping(self) -> None:
        """Handle payload presence for NapariAcceptedControlRequest.from_wire_mapping."""
        if self.operation_deadline is not None:
            raise ValueError('A control payload cannot carry a sender-host deadline.')


@dataclass(frozen=True, slots=True, kw_only=True)
class ViewerWindowCloseRequest(ViewerWindowControlRequest):
    """Explicitly confirmed request to close one running viewer process."""

    confirmed: bool

    def __post_init__(self) -> None:
        if not self.confirmed:
            raise ValueError("Viewer close requires confirmed=true.")

    @classmethod
    def from_fields(
        cls,
        *,
        connection: ExecutionConnectionSpec,
        confirmed: bool,
        timeout_ms: int = VIEWER_WINDOW_CONTROL_TIMEOUT_MS_DEFAULT,
    ) -> Self:
        return cls(
            connection=connection,
            timeout_ms=timeout_ms,
            confirmed=confirmed,
        )

    def as_tool_arguments(self) -> dict[str, JsonValue]:
        return {
            **self.connection_tool_arguments(),
            "confirmed": self.confirmed,
        }


@dataclass(frozen=True, slots=True, kw_only=True)
class ViewerWindowSnapshotRequest(
    WindowSnapshotCaptureSpec, ViewerWindowControlRequest
):
    frame_condition: WindowSnapshotFrameCondition = (
        WindowSnapshotFrameCondition.RENDER_COMPLETE
    )
    observation_timeout_s: float | None = None

    def __post_init__(self) -> None:
        if isinstance(self.timeout_ms, bool) or self.timeout_ms <= 0:
            raise ValueError(
                "Snapshot transport timeout_ms must be a positive integer."
            )
        if self.observation_timeout_s is None:
            object.__setattr__(
                self,
                "observation_timeout_s",
                min(
                    WindowSnapshotCaptureSpec.observation_timeout_s,
                    self.observation_phase_budget(self.timeout_ms / 1000),
                ),
            )
        super(ViewerWindowSnapshotRequest, self).__post_init__()
        if self.observation_timeout_s * 1000 >= self.timeout_ms:
            raise ValueError(
                "Snapshot observation timeout must be less than transport timeout."
            )

    def snapshot_operation_deadline(self) -> OperationDeadline | None:
        return self.operation_deadline

    @classmethod
    def from_connection(
        cls,
        *,
        connection: ExecutionConnectionSpec,
        timeout_ms: int = VIEWER_WINDOW_CONTROL_TIMEOUT_MS_DEFAULT,
        output_dir_path: str | None = None,
        capture_scope: str = WindowSnapshotCaptureScope.WIDGET.value,
        frame_condition: WindowSnapshotFrameCondition = WindowSnapshotFrameCondition.RENDER_COMPLETE,
        observation_timeout_s: float | None = None,
    ) -> ViewerWindowSnapshotRequest:
        if output_dir_path is None:
            output_dir_path = str(DEFAULT_AGENT_WINDOW_SNAPSHOT_DIR)
        return cls(
            connection=connection,
            timeout_ms=timeout_ms,
            output_dir_path=output_dir_path,
            capture_scope=WindowSnapshotCaptureScope(capture_scope),
            frame_condition=WindowSnapshotFrameCondition(frame_condition),
            observation_timeout_s=observation_timeout_s,
        )

    @classmethod
    def from_fields(
        cls,
        *,
        connection: ExecutionConnectionSpec,
        timeout_ms: int = VIEWER_WINDOW_CONTROL_TIMEOUT_MS_DEFAULT,
        output_dir_path: str | None = None,
        capture_scope: str = WindowSnapshotCaptureScope.WIDGET.value,
        frame_condition: WindowSnapshotFrameCondition = WindowSnapshotFrameCondition.RENDER_COMPLETE,
        observation_timeout_s: float | None = None,
    ) -> ViewerWindowSnapshotRequest:
        return cls.from_connection(
            connection=connection,
            timeout_ms=timeout_ms,
            output_dir_path=output_dir_path,
            capture_scope=capture_scope,
            frame_condition=frame_condition,
            observation_timeout_s=observation_timeout_s,
        )

    def as_tool_arguments(self) -> dict[str, JsonValue]:
        return {
            **self.connection_tool_arguments(),
            **to_jsonable(self.capture_fields()),
        }


@dataclass(frozen=True, slots=True, kw_only=True)
class ViewerWindowStateRequest(ViewerWindowControlRequest):
    state_controls: ViewerStateControlOptions = field(
        default_factory=ViewerStateControlOptions
    )

    @classmethod
    def from_fields(
        cls,
        *,
        connection: ExecutionConnectionSpec,
        timeout_ms: int = VIEWER_WINDOW_CONTROL_TIMEOUT_MS_DEFAULT,
        route_key: str | None = None,
        include_component_values: bool = False,
        max_component_values_per_layer: int | None = None,
        include_payload_summaries: bool = False,
        max_payload_summaries_per_layer: int | None = None,
        include_response: bool = False,
    ) -> Self:
        return cls(
            connection=connection,
            timeout_ms=timeout_ms,
            include_response=include_response,
            state_controls=ViewerStateControlOptions.from_overrides(
                route_key=route_key,
                include_component_values=include_component_values,
                max_component_values_per_layer=max_component_values_per_layer,
                include_payload_summaries=include_payload_summaries,
                max_payload_summaries_per_layer=max_payload_summaries_per_layer,
            ),
        )

    @classmethod
    def from_cli_fields(
        cls,
        *,
        connection: ExecutionConnectionSpec,
        timeout_ms: int = VIEWER_WINDOW_CONTROL_TIMEOUT_MS_DEFAULT,
        route_key: str | None = None,
        include_component_values: bool = True,
        max_component_values_per_layer: int | None = 8,
        include_payload_summaries: bool = True,
        max_payload_summaries_per_layer: int | None = 8,
        include_response: bool = False,
    ) -> Self:
        return cls.from_fields(
            connection=connection,
            timeout_ms=timeout_ms,
            route_key=route_key,
            include_component_values=include_component_values,
            max_component_values_per_layer=max_component_values_per_layer,
            include_payload_summaries=include_payload_summaries,
            max_payload_summaries_per_layer=max_payload_summaries_per_layer,
            include_response=include_response,
        )

    def as_tool_arguments(self) -> dict[str, JsonValue]:
        payload = self.connection_tool_arguments()
        payload.update(cast(dict[str, JsonValue], to_jsonable(self.state_controls)))
        payload["include_response"] = self.include_response
        return payload


class ValuePresence(ABC):
    """Presence family for value in ViewerWindowPayloadRequest.array_slices_from_fields."""

    def for_value_array_slices_from_fields(self) -> tuple[tuple[int, int], ...] | None:
        """Apply value presence in ViewerWindowPayloadRequest.array_slices_from_fields."""
        pass

    @classmethod
    def from_optional(cls, value: tuple[tuple[int, int], ...] | list[tuple[int, int]] | list[list[int]] | None) -> ValuePresence:
        return AbsentValuePresence() if value is None else HeldValuePresence(value)


@dataclass(frozen=True)
class AbsentValuePresence(ValuePresence):
    """Absent `ValuePresence` carrying no value."""


@dataclass(frozen=True)
class HeldValuePresence(ValuePresence):
    """Held `ValuePresence` carrying its present value."""

    value: tuple[tuple[int, int], ...] | list[tuple[int, int]] | list[list[int]]

    def for_value_array_slices_from_fields(self) -> tuple[tuple[int, int], ...] | None:
        return tuple(((start, stop) for start, stop in self.value))


@dataclass(frozen=True, slots=True, kw_only=True)
class ViewerWindowPayloadRequest(ViewerWindowControlRequest):
    payload_projection: ViewerPayloadProjectionOptions = field(
        default_factory=ViewerPayloadProjectionOptions
    )

    @staticmethod
    def array_slices_from_fields(
        value: (
            ValuePresence
        ),
    ) -> tuple[tuple[int, int], ...] | None:
        return value.for_value_array_slices_from_fields()

    @classmethod
    def from_fields(
        cls,
        *,
        connection: ExecutionConnectionSpec,
        timeout_ms: int = VIEWER_WINDOW_CONTROL_TIMEOUT_MS_DEFAULT,
        route_key: str | None = None,
        axis_indices: tuple[int, ...] | list[int] | dict[str, int] | None = None,
        include_array_values: bool | None = None,
        max_array_elements: int | None = None,
        array_slices: (
            tuple[tuple[int, int], ...] | list[tuple[int, int]] | list[list[int]] | None
        ) = None,
        include_shape_payloads: bool | None = None,
        max_shape_payloads: int | None = None,
        include_response: bool = False,
    ) -> Self:
        return cls(
            connection=connection,
            timeout_ms=timeout_ms,
            include_response=include_response,
            payload_projection=ViewerPayloadProjectionOptions(
                controls=ViewerPayloadControlOptions.from_overrides(
                    route_key=route_key,
                    axis_indices=cls.axis_indices_from_fields(axis_indices),
                    include_array_values=include_array_values,
                    max_array_elements=max_array_elements,
                    array_slices=cls.array_slices_from_fields(ValuePresence.from_optional(array_slices)),
                    include_shape_payloads=include_shape_payloads,
                    max_shape_payloads=max_shape_payloads,
                )
            ),
        )

    def as_tool_arguments(self) -> dict[str, JsonValue]:
        payload = self.connection_tool_arguments()
        payload.update(
            cast(
                dict[str, JsonValue],
                to_jsonable(self.payload_projection.controls),
            )
        )
        payload["include_response"] = self.include_response
        return payload


class ViewerWindowPresentationRequest(ViewerWindowControlRequest, ABC):
    """One typed operation owns its payload and native reply declaration."""

    message_type: ClassVar[str]

    @property
    @abstractmethod
    def result_type(self) -> type[ViewerWindowPresentationResult]:
        """Return the declaration that owns this operation's native readback."""

    @property
    @abstractmethod
    def control_payload(self):
        """Return the original typed payload sent to the native action."""


class ControlPayloadViewerWindowPresentationRequest(ViewerWindowPresentationRequest):
    """Shared control_payload override beneath ViewerWindowPresentationRequest."""

    @property
    def control_payload(self):
        return self.presentation


@dataclass(frozen=True, slots=True, kw_only=True)
class ViewerWindowViewportRequest(ControlPayloadViewerWindowPresentationRequest):
    """Apply native 2D camera properties without changing layer or pixel state."""

    presentation: ViewerNativeViewportPresentation
    message_type = ViewerControlMessageType.VIEWPORT.value

    @property
    def result_type(self):
        return ViewerWindowViewportResult

    @classmethod
    def from_fields(
        cls,
        *,
        connection: ExecutionConnectionSpec,
        presentation: ViewerNativeViewportPresentation,
        timeout_ms: int = VIEWER_WINDOW_CONTROL_TIMEOUT_MS_DEFAULT,
    ) -> Self:
        return cls(
            connection=connection, timeout_ms=timeout_ms, presentation=presentation
        )

    def as_tool_arguments(self) -> dict[str, JsonValue]:
        return {
            **self.connection_tool_arguments(),
            "presentation": to_jsonable(self.presentation),
        }


@dataclass(frozen=True, slots=True, kw_only=True)
class ViewerWindowImageIntensityRequest(ViewerWindowControlRequest):
    """Apply a complete native presentation to one mounted image route."""

    intensity: ViewerImageIntensityControlOptions

    @classmethod
    def from_fields(
        cls,
        *,
        connection: ExecutionConnectionSpec,
        route_key: str,
        presentation: ViewerNativeImageIntensityPresentation,
        timeout_ms: int = VIEWER_WINDOW_CONTROL_TIMEOUT_MS_DEFAULT,
    ) -> Self:
        return cls(
            connection=connection,
            timeout_ms=timeout_ms,
            intensity=ViewerImageIntensityControlOptions(route_key, presentation),
        )

    def as_tool_arguments(self) -> dict[str, JsonValue]:
        payload = self.connection_tool_arguments()
        payload.update(to_jsonable(self.intensity))
        return payload


@dataclass(frozen=True, slots=True, kw_only=True)
class ViewerWindowImageColorRequest(ViewerWindowPresentationRequest):
    color: ViewerImageColorControlOptions
    message_type = OpenHCSViewerControlMessageType.IMAGE_COLOR.value

    @property
    def result_type(self):
        return ViewerWindowImageColorResult

    @property
    def control_payload(self):
        return self.color

    @classmethod
    def from_fields(
        cls, *, connection: ExecutionConnectionSpec, route_key: str,
        presentation: ViewerNativeImageColorPresentation,
        timeout_ms: int = VIEWER_WINDOW_CONTROL_TIMEOUT_MS_DEFAULT,
    ) -> Self:
        return cls(connection=connection, timeout_ms=timeout_ms,
                   color=ViewerImageColorControlOptions(route_key, presentation))

    def as_tool_arguments(self) -> dict[str, JsonValue]:
        return {**self.connection_tool_arguments(), **to_jsonable(self.color)}


@dataclass(frozen=True, slots=True, kw_only=True)
class ViewerWindowNativePresentationRequest(
    ControlPayloadViewerWindowPresentationRequest,
):
    presentation: ViewerNativeWindowControlOptions
    message_type = OpenHCSViewerControlMessageType.WINDOW_PRESENTATION.value

    @property
    def result_type(self):
        return ViewerWindowNativePresentationResult

    @classmethod
    def from_fields(
        cls, *, connection: ExecutionConnectionSpec,
        presentation: ViewerNativeWindowControlOptions,
        timeout_ms: int = VIEWER_WINDOW_CONTROL_TIMEOUT_MS_DEFAULT,
    ) -> Self:
        return cls(connection=connection, timeout_ms=timeout_ms, presentation=presentation)

    def as_tool_arguments(self) -> dict[str, JsonValue]:
        return {**self.connection_tool_arguments(), "presentation": to_jsonable(self.presentation)}


@dataclass(frozen=True, slots=True, kw_only=True)
class ViewerWindowNavigationRequest(ViewerWindowControlRequest):
    navigation: ViewerNavigationControlOptions

    @classmethod
    def from_fields(
        cls,
        *,
        connection: ExecutionConnectionSpec,
        timeout_ms: int = VIEWER_WINDOW_CONTROL_TIMEOUT_MS_DEFAULT,
        route_key: str,
        axis_indices: dict[str, int] | None = None,
        visible: bool | None = True,
        selected: bool | None = True,
        data_index: int | None = None,
        display_axes: tuple[str, str] | None = None,
    ) -> Self:
        return cls(
            connection=connection,
            timeout_ms=timeout_ms,
            navigation=ViewerNavigationControlOptions.from_overrides(
                route_key=route_key,
                axis_indices=axis_indices,
                visible=visible,
                selected=selected,
                data_index=data_index,
                display_axes=display_axes,
            ),
        )

    def as_tool_arguments(self) -> dict[str, JsonValue]:
        payload = self.connection_tool_arguments()
        payload.update(cast(dict[str, JsonValue], to_jsonable(self.navigation)))
        return payload


@dataclass(frozen=True, slots=True, kw_only=True)
class ViewerWindowLayerIsolationRequest(ViewerWindowControlRequest):
    isolation: ViewerLayerIsolationControlOptions

    @classmethod
    def from_fields(
        cls,
        *,
        connection: ExecutionConnectionSpec,
        timeout_ms: int = VIEWER_WINDOW_CONTROL_TIMEOUT_MS_DEFAULT,
        visible_route_keys: tuple[str, ...] | list[str],
        selected_route_key: str | None = None,
        axis_indices: dict[str, int] | None = None,
    ) -> Self:
        return cls(
            connection=connection,
            timeout_ms=timeout_ms,
            isolation=ViewerLayerIsolationControlOptions.from_overrides(
                visible_route_keys=visible_route_keys,
                selected_route_key=selected_route_key,
                axis_indices=axis_indices,
            ),
        )

    def as_tool_arguments(self) -> dict[str, JsonValue]:
        payload = self.connection_tool_arguments()
        payload.update(
            {
                "visible_route_keys": list(self.isolation.requested_visible_route_keys),
                "selected_route_key": self.isolation.selected_route_key,
                "axis_indices": dict(self.isolation.axis_indices),
            }
        )
        return payload


@dataclass(frozen=True, slots=True, kw_only=True)
class ViewerWindowLayerRetirementRequest(ViewerWindowPresentationRequest):
    retirement: ViewerLayerRetirementControlOptions
    message_type = OpenHCSViewerControlMessageType.RETIRE_LAYERS.value

    @property
    def result_type(self):
        return ViewerWindowLayerRetirementResult

    @property
    def control_payload(self):
        return self

    @classmethod
    def from_fields(
        cls, *, connection: ExecutionConnectionSpec,
        expected_producers: dict[
            str,
            list[Annotated[
                StreamProducerIdentity,
                BeforeValidator(StreamProducerIdentity.from_payload),
            ]],
        ],
        timeout_ms: int = VIEWER_WINDOW_CONTROL_TIMEOUT_MS_DEFAULT,
    ) -> Self:
        return cls(
            connection=connection, timeout_ms=timeout_ms,
            retirement=ViewerLayerRetirementControlOptions.from_overrides(
                expected_producers=expected_producers,
            ),
        )

    def as_tool_arguments(self) -> dict[str, JsonValue]:
        return {
            **self.connection_tool_arguments(),
            "expected_producers": {
                route: [to_jsonable(producer.to_payload()) for producer in producers]
                for route, producers in self.retirement.expected_producers.items()
            },
        }


@dataclass(frozen=True, slots=True, kw_only=True)
class ViewerWindowIntensityWindowRequest(ViewerWindowControlRequest):
    """Apply a route-global window over payloads matching semantic coordinates."""

    intensity_window: ViewerIntensityWindowControlOptions

    @classmethod
    def from_fields(
        cls,
        *,
        connection: ExecutionConnectionSpec,
        timeout_ms: int = VIEWER_WINDOW_CONTROL_TIMEOUT_MS_DEFAULT,
        route_key: str,
        axis_indices: dict[str, int] | None = None,
        low_percentile: float = 1.0,
        high_percentile: float = 99.0,
    ) -> Self:
        return cls(
            connection=connection,
            timeout_ms=timeout_ms,
            intensity_window=ViewerIntensityWindowControlOptions.from_overrides(
                route_key=route_key,
                axis_indices=axis_indices,
                low_percentile=low_percentile,
                high_percentile=high_percentile,
            ),
        )

    def as_tool_arguments(self) -> dict[str, JsonValue]:
        payload = self.connection_tool_arguments()
        payload.update(
            {
                "route_key": self.intensity_window.route_key,
                "axis_indices": dict(self.intensity_window.axis_indices),
                "low_percentile": float(self.intensity_window.low_percentile),
                "high_percentile": float(self.intensity_window.high_percentile),
            }
        )
        return payload


@dataclass(frozen=True, slots=True, kw_only=True)
class ViewerWindowPolylineMeasurementRequest(ViewerWindowControlRequest):
    measurement: ViewerPolylineControlOptions

    @classmethod
    def from_fields(
        cls,
        *,
        connection: ExecutionConnectionSpec,
        route_key: str,
        vertices_yx: list[tuple[StrictFloat, StrictFloat]],
        axis_indices: dict[str, StrictInt],
        line_width: StrictInt = 1,
        interpolation_order: StrictInt = 1,
        max_samples: StrictInt = 4096,
        max_pixels: StrictInt = 262144,
        timeout_ms: int = VIEWER_WINDOW_CONTROL_TIMEOUT_MS_DEFAULT,
    ) -> Self:
        ViewerPolylineControlOptions.validate_vertices(vertices_yx, 2)
        return cls(
            connection=connection,
            timeout_ms=timeout_ms,
            measurement=ViewerPolylineControlOptions(
                route_key=route_key,
                vertices_yx=tuple(tuple(v) for v in vertices_yx),
                axis_indices=dict(axis_indices),
                line_width=line_width,
                interpolation_order=interpolation_order,
                max_samples=max_samples,
                max_pixels=max_pixels,
            ),
        )

    def as_tool_arguments(self) -> dict[str, JsonValue]:
        return {**self.connection_tool_arguments(), **to_jsonable(self.measurement)}


@dataclass(frozen=True, slots=True, kw_only=True)
class ViewerWindowRegionMeasurementRequest(ViewerWindowControlRequest):
    measurement: ViewerRegionControlOptions

    @classmethod
    def from_fields(
        cls,
        *,
        connection: ExecutionConnectionSpec,
        route_key: str,
        vertices_yx: list[tuple[StrictFloat, StrictFloat]],
        axis_indices: dict[str, StrictInt],
        background_vertices_yx: list[tuple[StrictFloat, StrictFloat]] | None = None,
        support_threshold: StrictFloat | None = None,
        background_sigma: StrictFloat = 2.0,
        max_pixels: StrictInt = 262144,
        timeout_ms: int = VIEWER_WINDOW_CONTROL_TIMEOUT_MS_DEFAULT,
    ) -> Self:
        ViewerRegionControlOptions.validate_vertices(vertices_yx, 3)
        if background_vertices_yx is not None:
            ViewerRegionControlOptions.validate_vertices(background_vertices_yx, 3)
        return cls(
            connection=connection,
            timeout_ms=timeout_ms,
            measurement=ViewerRegionControlOptions(
                route_key=route_key,
                vertices_yx=tuple(tuple(v) for v in vertices_yx),
                axis_indices=dict(axis_indices),
                background_vertices_yx=(
                    tuple(tuple(v) for v in background_vertices_yx)
                    if background_vertices_yx is not None
                    else None
                ),
                support_threshold=support_threshold,
                background_sigma=background_sigma,
                max_pixels=max_pixels,
            ),
        )

    def as_tool_arguments(self) -> dict[str, JsonValue]:
        return {**self.connection_tool_arguments(), **to_jsonable(self.measurement)}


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


@dataclass(frozen=True, slots=True)
class ViewerWindowValidationPolicy:
    """Validation contract applied to a viewer state observation."""

    expected_layer_count: int | None = None
    required_axis_labels: tuple[str, ...] = ()
    required_component_labels: tuple[str, ...] = ()
    require_nonzero_payloads: bool = True


class ExpectedLayerCountRequiredAxisLabelsMixin:
    """Shared expected_layer_count, required_axis_labels, required_component_labels declarations."""

    __slots__ = ()

    @property
    def expected_layer_count(self) -> int | None:
        return self.validation_policy.expected_layer_count

    @property
    def required_axis_labels(self) -> tuple[str, ...]:
        return self.validation_policy.required_axis_labels

    @property
    def required_component_labels(self) -> tuple[str, ...]:
        return self.validation_policy.required_component_labels

    @property
    def require_nonzero_payloads(self) -> bool:
        return self.validation_policy.require_nonzero_payloads


@dataclass(frozen=True, slots=True, kw_only=True)
class ViewerWindowValidationRequest(
    ExpectedLayerCountRequiredAxisLabelsMixin,
    ViewerWindowControlRequest,
):
    validation_policy: ViewerWindowValidationPolicy = field(
        default_factory=ViewerWindowValidationPolicy
    )
    state_controls: ViewerStateControlOptions = field(
        default_factory=ViewerStateControlOptions
    )
    include_state: bool = False

    @classmethod
    def from_fields(
        cls,
        *,
        connection: ExecutionConnectionSpec,
        timeout_ms: int = VIEWER_WINDOW_CONTROL_TIMEOUT_MS_DEFAULT,
        route_key: str | None = None,
        expected_layer_count: int | None = None,
        required_axis_labels: tuple[str, ...] | list[str] = (),
        required_component_labels: tuple[str, ...] | list[str] = (),
        require_nonzero_payloads: bool = True,
        include_state: bool = False,
    ) -> Self:
        return cls(
            connection=connection,
            timeout_ms=timeout_ms,
            validation_policy=ViewerWindowValidationPolicy(
                expected_layer_count=expected_layer_count,
                required_axis_labels=cls.labels_from_fields(required_axis_labels),
                required_component_labels=cls.labels_from_fields(
                    required_component_labels
                ),
                require_nonzero_payloads=require_nonzero_payloads,
            ),
            state_controls=ViewerStateControlOptions.from_overrides(
                route_key=route_key,
                include_component_values=False,
                include_payload_summaries=True,
            ),
            include_state=include_state,
        )

    def as_tool_arguments(self) -> dict[str, JsonValue]:
        payload = self.connection_tool_arguments()
        payload.update(
            {
                "route_key": self.state_controls.route_key,
                "expected_layer_count": self.expected_layer_count,
                "required_axis_labels": list(self.required_axis_labels),
                "required_component_labels": list(self.required_component_labels),
                "require_nonzero_payloads": self.require_nonzero_payloads,
                "include_state": self.include_state,
            }
        )
        return payload

    def for_request_validation_summary(self, state: ViewerWindowStateResult) -> bool:
        """Handle request presence for ViewerWindowValidationAuthority.validation_summary."""
        return self.expected_layer_count is None or state.layer_count == self.expected_layer_count


@dataclass(frozen=True, kw_only=True)
class ViewerWindowObservedLayersMixin:
    """Shared observed-viewer and layer-count summary fields."""

    observed: bool = False
    viewer: ViewerWindowDescriptor | None = None
    layer_count: int = 0


@dataclass(frozen=True, kw_only=True)
class ViewerWindowComponentCountsMixin:
    """Shared component-group and item count summary fields."""

    component_group_count: int = 0
    component_item_count: int = 0


@dataclass(frozen=True, kw_only=True)
class ViewerWindowActiveDimensionsMixin:
    """Shared active dimension-route, current step, and axis-label state."""

    active_dimension_label_route: str | None = None
    current_step: tuple[int, ...] = ()
    axis_labels: tuple[str, ...] = ()


@dataclass(frozen=True, slots=True)
class ViewerWindowProbeResult(
    ViewerWindowComponentCountsMixin,
    ViewerWindowObservedLayersMixin,
    AgentResultEnvelope,
    ExecutionConnectionFields,
):
    reachable: bool


@dataclass(frozen=True, slots=True, kw_only=True)
class ViewerWindowLayerDescriptor:
    """Shared identity and semantic-axis state for one viewer layer."""

    route_key: str
    title: str | None
    mounted: bool
    item_count: int
    producer_identities: tuple[StreamProducerIdentity, ...] = ()
    axis_labels: tuple[str, ...] = ()
    stack_axes: tuple[str, ...] = ()
    pending_update: bool = False


@dataclass(frozen=True, slots=True, kw_only=True)
class ViewerWindowLayerState(
    FeatureSelectionFields,
    ViewerWindowLayerDescriptor,
):
    data_types: tuple[str, ...] = ()
    component_values: tuple[JsonObject, ...] = ()
    component_value_count: int = 0
    component_values_truncated: bool = False
    payload_summaries: tuple[ViewerPayloadSummary, ...] = ()
    payload_summary_count: int = 0
    payload_summaries_truncated: bool = False
    axis_offsets: tuple[int, ...] = ()
    scalar_labels: tuple[str, ...] = ()
    labels: JsonObject = field(default_factory=dict)
    axis_component_values: JsonObject = field(default_factory=dict)
    routed_component_values: JsonObject = field(default_factory=dict)
    routed_component_coordinates: tuple[tuple[JsonValue, ...], ...] = ()
    data_shape: tuple[int, ...] = ()
    native_transform: ViewerNativeLayerTransform = field(
        default_factory=ViewerNativeLayerTransform
    )
    native_intensity: ViewerNativeImageIntensityPresentation | None = None
    visible: bool = False
    selected: bool = False

    def require_mounted_native_intensity(self) -> None:
        """Require a mounted image snapshot with native intensity metadata."""
        if not self.mounted or self.native_intensity is None:
            raise ValueError(
                "Native image intensity acknowledgement has no mounted image snapshot."
            )


class ViewerWindowErrorResultFactory(
    RegistryKeySkipIfNoKeyMixin3,
    ABC,
    metaclass=AutoRegisterMeta,
):
    """Nominal constructor contract for viewer results with standard errors."""

    __registry__: ClassVar[dict[str, type[ViewerWindowErrorResultFactory]]] = {}

    @classmethod
    def registered_result_types(
        cls,
    ) -> tuple[type[ViewerWindowErrorResultFactory], ...]:
        return tuple(cls.__registry__.values())

    @classmethod
    def from_error(
        cls: type[Self],
        *,
        connection: ExecutionConnectionSpec,
        error: AgentError,
    ) -> Self:
        return cls.from_error_context(
            ViewerWindowErrorContext.from_error(
                connection=connection,
                error=error,
            )
        )

    @classmethod
    @abstractmethod
    def from_error_context(
        cls: type[Self],
        context: ViewerWindowErrorContext,
    ) -> Self:
        """Build an error result from one viewer-window error context."""


class ViewerWindowSnapshotErrorResultMixin(ViewerWindowErrorResultFactory):
    """Error constructor for viewer snapshot result DTOs."""

    @classmethod
    def from_error_context(
        cls: type[Self],
        context: ViewerWindowSnapshotErrorContext,
    ) -> Self:
        return cls(
            schema_version=SCHEMA_VERSION,
            connection=context.connection,
            **context.capture_fields(),
            captured=False,
            observation=context.observation,
            errors=(context.error,),
        )

    @classmethod
    def from_request_error(
        cls: type[Self],
        *,
        request: ViewerWindowSnapshotRequest,
        error: AgentError,
        observation: WindowVisualObservation | None = None,
    ) -> Self:
        return cls.from_error_context(
            ViewerWindowSnapshotErrorContext.from_request_error(
                request=request,
                error=error,
                observation=observation,
            )
        )


class ViewerWindowObservedErrorResultMixin(ViewerWindowErrorResultFactory):
    """Error constructor for viewer result DTOs with an observed flag."""

    @classmethod
    def from_error_context(
        cls: type[Self],
        context: ViewerWindowErrorContext,
    ) -> Self:
        return cls(
            schema_version=SCHEMA_VERSION,
            connection=context.connection,
            observed=False,
            errors=(context.error,),
        )


class ViewerWindowValidationErrorResultMixin:
    """Error constructor for viewer validation result DTOs."""

    @classmethod
    def from_error_context(
        cls: type[Self],
        context: ViewerWindowValidationErrorContext,
    ) -> Self:
        return cls(
            schema_version=SCHEMA_VERSION,
            connection=context.connection,
            valid=False,
            errors=(context.error,),
            validation_policy=context.validation_policy,
        )


@dataclass(frozen=True, slots=True)
class ViewerWindowSnapshotResult(
    WindowSnapshotCaptureSpec,
    ViewerWindowSnapshotErrorResultMixin,
    AgentResultEnvelope,
    ExecutionConnectionFields,
):
    registry_key: ClassVar[str] = "snapshot"

    captured: bool
    observation: WindowVisualObservation | None = None
    resource: AgentResourceRef | None = None
    viewer: ViewerWindowDescriptor | None = None
    width: int | None = None
    height: int | None = None
    response: JsonObject = field(default_factory=dict)


@dataclass(frozen=True, slots=True)
class ViewerWindowStateResult(
    ViewerWindowComponentCountsMixin,
    ViewerWindowActiveDimensionsMixin,
    ViewerWindowObservedLayersMixin,
    ViewerWindowObservedErrorResultMixin,
    AgentResultEnvelope,
    ExecutionConnectionFields,
):
    registry_key: ClassVar[str] = "state"

    observed: bool
    layers: tuple[ViewerWindowLayerState, ...] = ()
    viewer_ndim: int = 0
    native_viewport: ViewerNativeViewportPresentation | None = None
    native_dimensions: ViewerNativeDimensions | None = None
    response: JsonObject = field(default_factory=dict)

    @classmethod
    def from_mapping(cls, values: JsonObject) -> ViewerWindowStateResult:
        """Decode a canonical state resource through its declared wire fields."""
        return dataclass_from_mapping(cls, values)

    def image_payload_binding_for(
        self, path: str
    ) -> tuple[ViewerWindowPayloadRecord, StreamProducerIdentity]:
        """Admit one exact, fully observed image binding for presentation replay.

        A state resource establishes a historical binding, not the identity of a
        new producer. Legacy resources without physical calibration only support
        their explicit identity, uncropped pixel placement.
        """
        if not self.observed or self.errors or self.viewer is None:
            raise ValueError("Image receipt requires a successfully observed viewer.")
        matches = tuple(
            (layer, summary)
            for layer in self.layers
            for summary in layer.payload_summaries
            if summary.path == path
        )
        if len(matches) != 1:
            raise ValueError("Image receipt requires exactly one matching source path.")
        layer, summary = matches[0]
        if (
            not layer.mounted
            or layer.pending_update
            or layer.payload_summaries_truncated
            or layer.payload_summary_count != len(layer.payload_summaries)
            or layer.item_count != len(layer.payload_summaries)
            or len(layer.producer_identities) != 1
            or summary.data_type != StreamingDataType.IMAGE.value
        ):
            raise ValueError(
                "Image receipt has incomplete or non-image payload evidence."
            )
        transform = layer.native_transform
        if (
            len(transform.scale) != self.viewer_ndim
            or len(transform.translate) != self.viewer_ndim
            or not transform.scale
            or any(value != 0.0 for value in transform.translate)
        ):
            raise ValueError(
                "Image receipt requires explicit identity pixel placement."
            )
        spacing = summary.voxel_spacing
        if spacing.has_values:
            if len(layer.axis_labels) != self.viewer_ndim:
                raise ValueError(
                    "Calibrated image receipt requires its complete semantic axes."
                )
            expected_scale = spacing.layer_coordinate_kwargs(layer.axis_labels)["scale"]
        else:
            expected_scale = (1.0,) * self.viewer_ndim
        if transform.scale != expected_scale:
            raise ValueError(
                "Image receipt transform conflicts with its declared source calibration."
            )
        summary.require_full_image_window()
        return (
            ViewerWindowPayloadRecord(
                route_key=layer.route_key, data_type=summary.data_type,
                path=summary.path, components=summary.components, summary=summary,
            ),
            layer.producer_identities[0],
        )

    def image_payload_record_for(self, path: str) -> ViewerWindowPayloadRecord:
        """Return the payload record from one exact admitted image binding."""
        return self.image_payload_binding_for(path)[0]


@dataclass(frozen=True, slots=True, kw_only=True)
class ViewerWindowPayloadRecord(ViewerPayloadRecord):
    """Agent payload identity inherits the original native content declaration."""


@dataclass(frozen=True, kw_only=True)
class ViewerWindowLayerPayloadAssociation(ViewerProjectionRecord):
    layer_route_key: str
    layer_title: str | None
    payload_route_key: str


@dataclass(frozen=True, slots=True, kw_only=True)
class ViewerWindowImageSampleRecord(
    ViewerWindowLayerPayloadAssociation, ViewerPayloadContent,
):
    """Layer association composes independently with original payload content."""


@dataclass(frozen=True, slots=True)
class ViewerWindowLayerPayloads(ViewerWindowLayerDescriptor):
    payloads: tuple[ViewerWindowPayloadRecord, ...] = ()


@dataclass(frozen=True, slots=True)
class ViewerWindowPayloadResult(
    ViewerWindowObservedLayersMixin,
    ViewerWindowObservedErrorResultMixin,
    AgentResultEnvelope,
    ExecutionConnectionFields,
):
    registry_key: ClassVar[str] = "payload"

    observed: bool
    layers: tuple[ViewerWindowLayerPayloads, ...] = ()
    response: JsonObject = field(default_factory=dict)


@dataclass(frozen=True, slots=True)
class ViewerWindowPolylineMeasurementResult(
    ViewerWindowObservedErrorResultMixin,
    AgentResultEnvelope,
    ExecutionConnectionFields,
):
    registry_key: ClassVar[str] = "polyline_measurement"
    observed: bool
    measurement: ViewerPolylineMeasurement | None = None
    coordinates: ViewerMeasurementCoordinates | None = None


@dataclass(frozen=True, slots=True)
class ViewerWindowRegionMeasurementResult(
    ViewerWindowObservedErrorResultMixin,
    AgentResultEnvelope,
    ExecutionConnectionFields,
):
    registry_key: ClassVar[str] = "region_measurement"
    observed: bool
    measurement: ViewerRegionMeasurement | None = None
    coordinates: ViewerMeasurementCoordinates | None = None


@dataclass(frozen=True, slots=True)
class ViewerWindowPresentationResult(
    ViewerWindowObservedErrorResultMixin,
    AgentResultEnvelope,
    ExecutionConnectionFields,
):
    """One reply admission and error lifecycle shared by native presentations."""

    response_field: ClassVar[ViewerControlField]
    snapshot_type: ClassVar[type]
    observed: bool
    applied: bool = False

    @classmethod
    def from_native_response(cls, connection, response: Mapping[str, object]):
        status = response[ViewerControlResponseField.STATUS.value]
        if status != ViewerProtocolStatus.SUCCESS.value:
            raise ValueError(response[ViewerControlResponseField.MESSAGE.value])
        payload = response[cls.response_field.value]
        if not isinstance(payload, Mapping):
            raise TypeError("Native presentation readback must be a mapping.")
        snapshot = cls.snapshot_type.from_wire_mapping(payload)
        return cls.from_snapshot(connection, snapshot)

    @classmethod
    def from_snapshot(cls, connection, snapshot):
        return cls(schema_version=SCHEMA_VERSION, connection=connection,
                   observed=True, applied=True, **{cls.response_field.value: snapshot})

    def admit_request(self, request: ViewerWindowPresentationRequest) -> Self:
        """Operation-specific reply custody; concrete declarations supply hooks."""
        return self


@dataclass(frozen=True, slots=True)
class ViewerWindowViewportResult(ViewerWindowPresentationResult):
    registry_key: ClassVar[str] = "viewport"
    response_field = ViewerControlField.NATIVE_VIEWPORT
    snapshot_type = ViewerNativeViewportPresentation
    native_viewport: ViewerNativeViewportPresentation | None = None


@dataclass(frozen=True, slots=True)
class ViewerWindowImageColorResult(ViewerWindowPresentationResult):
    registry_key: ClassVar[str] = "image_color"
    response_field = ViewerControlField.NATIVE_IMAGE_COLOR
    snapshot_type = ViewerNativeImageColorPresentation
    native_image_color: ViewerNativeImageColorPresentation | None = None


@dataclass(frozen=True, slots=True)
class ViewerWindowNativePresentationResult(ViewerWindowPresentationResult):
    registry_key: ClassVar[str] = "native_window"
    response_field = ViewerControlField.NATIVE_WINDOW
    snapshot_type = ViewerNativeWindowState
    native_window: ViewerNativeWindowState | None = None


@dataclass(frozen=True, slots=True)
class ViewerWindowImageIntensityResult(
    ViewerWindowObservedErrorResultMixin,
    AgentResultEnvelope,
    ExecutionConnectionFields,
):
    registry_key: ClassVar[str] = "image_intensity"

    observed: bool
    applied: bool = False
    route_key: str | None = None
    native_intensity: ViewerNativeImageIntensityPresentation | None = None


@dataclass(frozen=True, slots=True)
class ViewerWindowNavigationResult(
    FeatureSelectionFields,
    ViewerWindowActiveDimensionsMixin,
    ViewerNavigationSelectionFields,
    ViewerWindowObservedErrorResultMixin,
    AgentResultEnvelope,
    ExecutionConnectionFields,
):
    registry_key: ClassVar[str] = "navigation"

    observed: bool
    viewer: ViewerWindowDescriptor | None = None
    route_key: str | None = None
    native_dimensions: ViewerNativeDimensions | None = None
    available_layers: tuple[ViewerWindowLayerVisibilityRecord, ...] = ()


@dataclass(frozen=True, slots=True)
class ViewerWindowLayerVisibilityRecord:
    route_key: str
    title: str | None
    visible: bool
    selected: bool


@dataclass(frozen=True, slots=True, kw_only=True)
class ViewerWindowLayerRetirementResult(
    ViewerWindowPresentationResult,
    ViewerLayerRetirementResult,
):
    registry_key: ClassVar[str] = "layer_retirement"
    response_field = ViewerControlField.RETIREMENT
    snapshot_type = ViewerLayerRetirementResult
    observed: bool = field(kw_only=True)

    @classmethod
    def from_snapshot(cls, connection, snapshot):
        return project_dataclass(
            cls, snapshot, schema_version=SCHEMA_VERSION,
            connection=connection, observed=True,
        )

    def admit_request(self, request: ViewerWindowLayerRetirementRequest) -> Self:
        # slots=True replaces the dataclass type; use that declared MRO owner,
        # not the pre-transformation __class__ captured by zero-argument super.
        super(ViewerWindowLayerRetirementResult, self).admit_request(request)
        if not self.applied:
            raise ValueError("Native retirement did not apply the requested set.")
        requested = frozenset(request.retirement.expected_producers)
        if frozenset(self.retired_route_keys) != requested:
            raise ValueError("Native retirement acknowledgement has a different route set.")
        if requested.intersection(self.remaining_route_keys):
            raise ValueError("Retired routes remain mounted in the acknowledgement.")
        return self


@dataclass(frozen=True, slots=True, kw_only=True)
class ViewerWindowLayerIsolationResult(
    ViewerWindowActiveDimensionsMixin,
    ViewerWindowObservedErrorResultMixin,
    AgentResultEnvelope,
    ExecutionConnectionFields,
):
    registry_key: ClassVar[str] = "layer_isolation"

    observed: bool
    applied: bool = False
    selected_route_key: str | None = None
    visible_route_keys: tuple[str, ...] = ()
    hidden_route_keys: tuple[str, ...] = ()
    missing_route_keys: tuple[str, ...] = ()
    available_layers: tuple[ViewerWindowLayerVisibilityRecord, ...] = ()
    changed_route_count: int = 0
    layer_count: int = 0
    visible_layers: tuple[ViewerWindowLayerVisibilityRecord, ...] = ()


@dataclass(frozen=True, slots=True)
class ViewerWindowIntensityPayloadIdentity:
    """Auditable routed payload record used for an intensity window."""

    path: str
    components: JsonObject = field(default_factory=dict)
    axis_indices: tuple[int, ...] = ()
    aggregate_axis_indices: tuple[int, ...] = ()


@dataclass(frozen=True, slots=True, kw_only=True)
class ViewerWindowIntensityWindowResult(
    AgentResultEnvelope,
    ExecutionConnectionFields,
):
    """Typed outcome of one route-global native viewer contrast mutation."""

    applied: bool
    route_key: str
    axis_indices: dict[str, int] = field(default_factory=dict)
    requested_percentiles: tuple[float, float] = (1.0, 99.0)
    resolved_limits: tuple[float, float] | None = None
    matched_payload_count: int = 0
    matched_payload_identities: tuple[ViewerWindowIntensityPayloadIdentity, ...] = ()
    contributing_payload_count: int = 0
    contributing_pixel_count: int = 0

    @classmethod
    def from_request_error(
        cls,
        *,
        request: ViewerWindowIntensityWindowRequest,
        error: AgentError,
    ) -> Self:
        controls = request.intensity_window
        return cls(
            schema_version=SCHEMA_VERSION,
            connection=request.connection,
            applied=False,
            route_key=controls.route_key,
            axis_indices=dict(controls.axis_indices),
            requested_percentiles=(
                float(controls.low_percentile),
                float(controls.high_percentile),
            ),
            errors=(error,),
        )


@dataclass(frozen=True, kw_only=True)
class ObservedRouteKeyMixin:
    """Shared observed, route_key, axis_indices declarations."""

    __slots__ = ()

    observed: bool
    route_key: str | None = None
    axis_indices: tuple[int, ...] | dict[str, int] | None = None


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


@dataclass(frozen=True, kw_only=True)
class ViewerWindowValidationCounters:
    """Shared validation counters for per-layer and whole-window summaries."""

    payload_count: int = 0
    nonzero_payload_count: int = 0
    zero_payload_count: int = 0
    missing_nonzero_count: int = 0
    missing_payload_coordinate_count: int = 0
    duplicate_payload_coordinate_count: int = 0
    payload_without_coordinate_count: int = 0
    valid: bool = False


@dataclass(frozen=True, slots=True, kw_only=True)
class ViewerWindowLayerValidationSummary(
    ViewerWindowValidationCounters,
    ViewerWindowLayerDescriptor,
):
    coordinate_gap_count: int = 0
    expected_coordinate_count: int = 0
    routed_coordinate_count: int = 0
    payload_coordinate_count: int = 0
    missing_required_axis_labels: tuple[str, ...] = ()
    component_labels: tuple[str, ...] = ()
    missing_required_component_labels: tuple[str, ...] = ()
    axis_labels_present_as_components: tuple[str, ...] = ()


@dataclass(frozen=True, slots=True)
class ViewerWindowValidationSummaryResult(
    ExpectedLayerCountRequiredAxisLabelsMixin,
    ViewerWindowObservedLayersMixin,
    ViewerWindowValidationErrorResultMixin,
    ViewerWindowValidationCounters,
    AgentResultEnvelope,
    ExecutionConnectionFields,
):
    mounted_layer_count: int = 0
    pending_update_count: int = 0
    active_dimension_label_route: str | None = None
    active_dimension_label_route_valid: bool = False
    validation_policy: ViewerWindowValidationPolicy = field(
        default_factory=ViewerWindowValidationPolicy
    )
    layer_summaries: tuple[ViewerWindowLayerValidationSummary, ...] = ()
    state: ViewerWindowStateResult | None = None

    def for_viewer_payload_run_installed_demo(self):
        """Handle viewer_payload presence for run_installed_demo."""
        return None if self.viewer is None else self.viewer.viewer_type.value

    def passes_live_viewer_validation(self, expected_viewer_type: ViewerType) -> bool:
        """Whether this summary confirms an observed, valid viewer with nonzero layers."""
        return (
            self.observed
            and self.valid
            and self.mounted_layer_count >= 1
            and self.nonzero_payload_count >= 1
            and self.viewer is not None
            and self.viewer.viewer_type is expected_viewer_type
        )


@dataclass(frozen=True, slots=True, kw_only=True)
class ViewerWindowErrorContext(ExecutionConnectionFields):
    """Nominal source context for viewer result errors."""

    error: AgentError

    @classmethod
    def from_error(
        cls,
        *,
        connection: ExecutionConnectionSpec,
        error: AgentError,
    ) -> Self:
        return cls(
            connection=connection,
            error=error,
        )


@dataclass(frozen=True, slots=True, kw_only=True)
class ViewerWindowValidationErrorContext(ViewerWindowErrorContext):
    """Viewer validation error context plus the applied validation policy."""

    validation_policy: ViewerWindowValidationPolicy


@dataclass(frozen=True, slots=True, kw_only=True)
class ViewerWindowSnapshotErrorContext(
    WindowSnapshotCaptureSpec,
    ViewerWindowErrorContext,
):
    """Viewer snapshot error context plus the requested capture contract."""

    observation: WindowVisualObservation | None = None

    @classmethod
    def from_request_error(
        cls,
        *,
        request: ViewerWindowSnapshotRequest,
        error: AgentError,
        observation: WindowVisualObservation | None = None,
    ) -> Self:
        return cls(
            connection=request.connection,
            **request.capture_fields(),
            error=error,
            observation=observation,
        )


def viewer_window_probe_from_state(
    state: ViewerWindowStateResult,
) -> ViewerWindowProbeResult:
    return ViewerWindowProbeResult(
        schema_version=SCHEMA_VERSION,
        connection=state.connection,
        reachable=state.observed,
        observed=state.observed,
        viewer=state.viewer,
        layer_count=state.layer_count,
        component_group_count=state.component_group_count,
        component_item_count=state.component_item_count,
        errors=state.errors,
        warnings=state.warnings,
    )


@dataclass(frozen=True, slots=True)
class ViewerEndpointDiscoveryRequest(AgentCliRequest):
    """Request one sweep of the local IPC directory for viewer endpoints."""

    @classmethod
    def agent_cli_argument_specs(cls) -> tuple[AgentCliArgumentSpec, ...]:
        return ()

    @classmethod
    def from_fields(cls) -> ViewerEndpointDiscoveryRequest:
        return cls()

    def as_tool_arguments(self) -> dict[str, JsonValue]:
        return {}


@dataclass(frozen=True, slots=True)
class ViewerEndpointDiscoveryResult:
    """One viewer-endpoint sweep's classification."""

    schema_version: str
    endpoints: tuple[dict[str, JsonValue], ...] = ()
    errors: tuple[AgentError, ...] = ()
