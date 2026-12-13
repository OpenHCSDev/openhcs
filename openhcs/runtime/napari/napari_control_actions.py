"""Concrete Napari viewer control actions and batch stream message handler."""

from __future__ import annotations

from abc import abstractmethod
from collections.abc import Mapping
from functools import partial
from typing import ClassVar

import numpy as np
from arraypipe.agent.dto.viewer import (
    ViewerWindowDescriptor,
    ViewerWindowLayerRetirementRequest,
)
from arraypipe.runtime.viewer.viewer_control_options import ViewerStateControlOptions
from arraypipe.runtime.viewer.viewer_control_protocol import (
    ApplicationViewerControlMessageType,
    ViewerControlField,
)
from arraypipe.runtime.viewer.viewer_controls import (
    ViewerIntensityWindowControlOptions,
    ViewerPolylineControlOptions,
    ViewerRegionControlOptions,
)
from arraypipe.runtime.viewer.viewer_measurements import NativeImageMeasurement
from arraypipe.runtime.viewer.viewer_payload_summary import ViewerPayloadField
from arraypipe.runtime.viewer.viewer_protocol import (
    ViewerBatchMessageType,
    ViewerControlMessageType,
    ViewerControlReplyHeader,
    ViewerControlReplyPayload,
    ViewerControlResponseField,
    ViewerDeclaredWireValue,
    ViewerImageColorControlOptions,
    ViewerIntensityWindowField,
    ViewerLayerIsolationControlOptions,
    ViewerLayerIsolationField,
    ViewerLayerRetirementResult,
    ViewerNativeImageColorPresentation,
    ViewerNativeWindowControlOptions,
    ViewerPayloadProjectionOptions,
)
from arraypipe.runtime.viewer.viewer_snapshot import ViewerWindowSnapshotService
from napari.layers import Image
from napari.layers.base._base_constants import Blending
from napari.utils.colormaps import ensure_colormap
from polystore.streaming.receivers.napari.image_presentation import NapariNativeImageIntensityPresentation
from polystore.streaming.receivers.napari.viewport_presentation import NapariNativeViewportPresentation
from polystore.streaming_constants import StreamingDataType
from zmqruntime.timeouts import OperationDeadline
from zmqruntime.viewer_protocol import (
    ViewerImageIntensityControlOptions,
    ViewerNativeViewportPresentation,
    ViewerProtocolStatus,
)

from openhcs.runtime.viewer.viewer_families import NapariViewer
from openhcs.runtime.napari.napari_streaming_handlers import NapariNativeWindowPresentation
from openhcs.runtime.napari.napari_viewer_models import (
    NapariBatchPayload,
    NapariWireValue,
)
from openhcs.runtime.napari.napari_viewer_server import (
    _NAPARI_COMPONENT_DISPLAY_COORDINATOR,
    NapariAcceptedControlRequest,
    NapariAcceptedStreamBatch,
    NapariAppliedFrameControlAction,
    NapariControlAction,
    NapariFeatureMeasurementControlAction,
    NapariMountedRouteControlAction,
    NapariNavigationControlAction,
    NapariResidentFrameMutationControlAction,
    NapariStreamMessageHandler,
    NapariViewerPayloadProjection,
    NapariViewerServer,
    NapariViewerStateProjection,
)


class NapariStateControlAction(NapariAppliedFrameControlAction):
    """Registered action that reports live layer and axis state."""

    message_type = ViewerControlMessageType.STATE.value

    def handle(
        self,
        server: NapariViewerServer,
        message: Mapping[str, object],
    ) -> dict[str, object]:
        try:
            viewer = server.require_viewer()
        except RuntimeError as exc:
            return ViewerControlReplyPayload(
                ViewerControlReplyHeader(
                    ViewerProtocolStatus.ERROR,
                    response_type="state_ack",
                    message=str(exc),
                )
            ).to_wire_mapping()

        request = message.get(ViewerControlResponseField.PAYLOAD.value)
        if not isinstance(request, ViewerStateControlOptions):
            raise TypeError(
                "Napari state control payload must be ViewerStateControlOptions."
            )
        return NapariViewerStateProjection(
            server=server,
            viewer=viewer,
            request=request,
        ).to_wire_mapping()


class NapariPayloadsControlAction(NapariControlAction):
    """Registered action that reports live payload records by layer and axis."""

    message_type = ViewerControlMessageType.PAYLOADS.value

    def handle(
        self,
        server: NapariViewerServer,
        message: Mapping[str, object],
    ) -> dict[str, object]:
        try:
            viewer = server.require_viewer()
        except RuntimeError as exc:
            return ViewerControlReplyPayload(
                ViewerControlReplyHeader(
                    ViewerProtocolStatus.ERROR,
                    response_type="payloads_ack",
                    message=str(exc),
                )
            ).to_wire_mapping()

        request = message.get(ViewerControlResponseField.PAYLOAD.value)
        if not isinstance(request, ViewerPayloadProjectionOptions):
            raise TypeError(
                "Napari payload control payload must be "
                "ViewerPayloadProjectionOptions."
            )
        return NapariViewerPayloadProjection(
            server=server,
            viewer=viewer,
            request=request,
        ).to_wire_mapping()


class NapariPolylineMeasurementControlAction(
    NapariFeatureMeasurementControlAction
):
    message_type = ApplicationViewerControlMessageType.MEASURE_POLYLINE.value
    request_type = ViewerPolylineControlOptions

    def measure(
        self, plane: NativeImageMeasurement, request: ViewerPolylineControlOptions
    ) -> object:
        return plane.polyline(request)


class NapariRegionMeasurementControlAction(
    NapariFeatureMeasurementControlAction
):
    message_type = ApplicationViewerControlMessageType.MEASURE_REGION.value
    request_type = ViewerRegionControlOptions

    def measure(
        self, plane: NativeImageMeasurement, request: ViewerRegionControlOptions
    ) -> object:
        return plane.region(request)


class NapariPresentationControlAction(NapariAppliedFrameControlAction):
    """Shared nominal acceptance, native apply/readback and reply lifecycle."""

    request_type: ClassVar[type]
    response_field: ClassVar[ViewerControlField]

    @abstractmethod
    def apply_presentation(self, server, request) -> ViewerDeclaredWireValue:
        """Apply through the actual native owner and return its current state."""

    def handle(
        self, server: NapariViewerServer, message: Mapping[str, object]
    ) -> dict[str, object]:
        try:
            request = message.get(ViewerControlResponseField.PAYLOAD.value)
            if not isinstance(request, self.request_type):
                raise TypeError(f"Presentation payload must be {self.request_type.__name__}.")
            snapshot = self.apply_presentation(server, request)
            response = ViewerControlReplyHeader(
                ViewerProtocolStatus.SUCCESS,
                response_type=f"{self.message_type}_ack",
            ).to_wire_mapping()
            response[self.response_field.value] = snapshot.to_wire_mapping()
            return response
        except (LookupError, OSError, RuntimeError, TypeError, ValueError) as error:
            return ViewerControlReplyHeader(
                ViewerProtocolStatus.ERROR,
                response_type=f"{self.message_type}_ack",
                message=str(error),
            ).to_wire_mapping()


class NapariViewportControlAction(NapariPresentationControlAction):
    message_type = ViewerControlMessageType.VIEWPORT.value
    request_type = ViewerNativeViewportPresentation
    response_field = ViewerControlField.NATIVE_VIEWPORT

    def apply_presentation(self, server, request):
        control = NapariNativeViewportPresentation.for_viewer(server.viewer)
        if control is None:
            raise ValueError("The viewer does not expose native 2D viewport presentation.")
        control.apply(request)
        return control.snapshot()


class NapariImageColorControlAction(
    NapariPresentationControlAction, NapariMountedRouteControlAction,
):
    """Independent exact-route and native reply capabilities compose by C3 MRO."""

    message_type = ApplicationViewerControlMessageType.IMAGE_COLOR.value
    request_type = ViewerImageColorControlOptions
    response_field = ViewerControlField.NATIVE_IMAGE_COLOR

    def apply_presentation(self, server, request):
        layer = self._mounted_layer(server, request.route_key)
        if not isinstance(layer, Image) or layer.rgb:
            raise ValueError("Color presentation requires a mounted scalar Napari Image.")
        colormap = ensure_colormap(request.presentation.colormap)
        blending = Blending(request.presentation.blending)
        layer.colormap = colormap
        layer.blending = blending
        return ViewerNativeImageColorPresentation(layer.colormap.name, layer.blending)


class NapariWindowPresentationControlAction(NapariPresentationControlAction):
    message_type = ApplicationViewerControlMessageType.WINDOW_PRESENTATION.value
    request_type = ViewerNativeWindowControlOptions
    response_field = ViewerControlField.NATIVE_WINDOW

    def apply_presentation(self, server, request):
        control = NapariNativeWindowPresentation(server.viewer.window.qt_viewer.window())
        request.apply_to(control)
        return control.snapshot()


class NapariImageIntensityControlAction(NapariMountedRouteControlAction):
    """Apply a typed native image presentation on the owning Qt thread."""

    message_type = ViewerControlMessageType.IMAGE_INTENSITY.value

    def _state_reply(
        self,
        server: NapariViewerServer,
        request: ViewerImageIntensityControlOptions,
        header: ViewerControlReplyHeader,
    ) -> dict[str, object]:
        response = NapariViewerStateProjection(
            server=server,
            viewer=server.viewer,
            request=ViewerStateControlOptions.from_overrides(
                route_key=request.route_key,
                include_component_values=False,
                include_payload_summaries=False,
            ),
        ).to_wire_mapping()
        response.update(header.to_wire_mapping())
        return response

    def handle(
        self,
        server: NapariViewerServer,
        message: Mapping[str, object],
    ) -> dict[str, object]:
        request = message.get(ViewerControlResponseField.PAYLOAD.value)
        acknowledgement = ViewerControlMessageType.IMAGE_INTENSITY.acknowledgement_type
        try:
            server.require_viewer()
            if not isinstance(request, ViewerImageIntensityControlOptions):
                raise TypeError(
                    "Image intensity payload must be ViewerImageIntensityControlOptions."
                )
            layer = self._mounted_layer(server, request.route_key)
            control = NapariNativeImageIntensityPresentation.for_layer(layer)
            if control is None:
                raise TypeError(
                    "The mounted route does not expose native image intensity controls."
                )
            control.apply(request.presentation)
            return self._state_reply(
                server,
                request,
                ViewerControlReplyHeader(
                    ViewerProtocolStatus.SUCCESS,
                    response_type=acknowledgement,
                    message="Native image presentation applied.",
                ),
            )
        except (LookupError, OSError, RuntimeError, TypeError, ValueError) as exc:
            header = ViewerControlReplyHeader(
                ViewerProtocolStatus.ERROR,
                response_type=acknowledgement,
                message=str(exc),
            )
            if server.has_viewer and isinstance(
                request, ViewerImageIntensityControlOptions
            ):
                try:
                    return self._state_reply(server, request, header)
                except (LookupError, OSError, RuntimeError, TypeError, ValueError) as snapshot_error:
                    header = ViewerControlReplyHeader(
                        ViewerProtocolStatus.ERROR,
                        response_type=acknowledgement,
                        message=f"{exc}; native state readback failed: {snapshot_error}",
                    )
            return ViewerControlReplyPayload(
                header,
            ).to_wire_mapping()


class NapariIntensityWindowControlAction(NapariMountedRouteControlAction):
    """Apply one percentile window derived from native routed image payloads."""

    message_type = ViewerControlMessageType.APPLY_INTENSITY_WINDOW.value

    def handle(
        self,
        server: NapariViewerServer,
        message: Mapping[str, object],
    ) -> dict[str, object]:
        try:
            server.require_viewer()
            request = message.get(ViewerControlResponseField.PAYLOAD.value)
            if not isinstance(request, ViewerIntensityWindowControlOptions):
                raise TypeError(
                    "Napari intensity-window payload must be "
                    "ViewerIntensityWindowControlOptions."
                )
            return self._apply(server, request)
        except (LookupError, OSError, RuntimeError, TypeError, ValueError) as exc:
            return self._error(str(exc))

    @classmethod
    def _apply(
        cls,
        server: NapariViewerServer,
        request: ViewerIntensityWindowControlOptions,
    ) -> dict[str, object]:
        route_key = request.route_key
        viewer = server.viewer
        if viewer is None:
            raise RuntimeError("Napari viewer is not available.")
        if not server.layer_route_state.has_layer(route_key):
            raise ValueError(
                f"No Napari layer is registered for route_key {route_key!r}."
            )
        layer = server.layer_route_state.layer(route_key)
        if layer not in viewer.layers:
            raise ValueError(
                f"Napari layer for route_key {route_key!r} is not mounted."
            )
        items = server.component_groups.existing_items_for(route_key)
        if not items:
            raise ValueError(
                f"Napari route {route_key!r} has no routed image payloads."
            )
        non_image_types = tuple(
            dict.fromkeys(
                item.address.stream_layer_data_type.value
                for item in items
                if item.address.stream_layer_data_type is not StreamingDataType.IMAGE
            )
        )
        if non_image_types:
            raise ValueError(
                f"Napari route {route_key!r} is not an image route; "
                f"payload types are {non_image_types!r}."
            )
        dimension_state = server.layer_route_state.dimension_state_for(route_key)
        records = cls.matched_image_records(items, dimension_state, request)
        if not records:
            raise ValueError(
                f"Napari image route {route_key!r} has no payload records matching "
                f"axis_indices {dict(request.axis_indices)!r}."
            )
        finite_payloads: list[np.ndarray] = []
        contributing_payload_count = 0
        contributing_pixel_count = 0
        matched_payload_identities: list[dict[str, object]] = []
        for item, data, components, axis_indices, aggregate_indices in records:
            matched_payload_identities.append(
                {
                    ViewerPayloadField.PATH.value: item.address.path,
                    ViewerPayloadField.COMPONENTS.value: components,
                    ViewerPayloadField.AXIS_INDICES.value: axis_indices,
                    ViewerPayloadField.AGGREGATE_AXIS_INDICES.value: aggregate_indices,
                }
            )
            if not isinstance(data, np.ndarray):
                raise TypeError(
                    f"Napari image route {route_key!r} contains a non-array payload."
                )
            try:
                finite_values = data[np.isfinite(data)].reshape(-1)
            except TypeError as exc:
                raise TypeError(
                    f"Napari image route {route_key!r} contains non-numeric data."
                ) from exc
            if not finite_values.size:
                continue
            finite_payloads.append(finite_values)
            contributing_payload_count += 1
            contributing_pixel_count += int(finite_values.size)
        if not finite_payloads:
            raise ValueError(
                f"Napari image route {route_key!r} has no finite pixel data."
            )
        pixels = np.concatenate(finite_payloads)
        resolved = np.percentile(
            pixels,
            (request.low_percentile, request.high_percentile),
        )
        low_limit, high_limit = (float(resolved[0]), float(resolved[1]))
        if (
            not np.isfinite(low_limit)
            or not np.isfinite(high_limit)
            or low_limit >= high_limit
        ):
            raise ValueError(
                "Resolved viewer intensity limits must be finite and strictly "
                f"increasing, got {(low_limit, high_limit)!r}."
            )
        if not hasattr(layer, "contrast_limits"):
            raise TypeError(
                f"Napari image route {route_key!r} does not expose native "
                "contrast_limits."
            )
        layer.contrast_limits = (low_limit, high_limit)
        response = ViewerControlReplyPayload(
            ViewerControlReplyHeader(
                ViewerProtocolStatus.SUCCESS,
                response_type="intensity_window_ack",
                message="Viewer intensity window applied.",
            )
        ).to_wire_mapping()
        response.update(
            {
                ViewerIntensityWindowField.ROUTE_KEY.value: route_key,
                ViewerIntensityWindowField.REQUESTED_PERCENTILES.value: (
                    float(request.low_percentile),
                    float(request.high_percentile),
                ),
                ViewerIntensityWindowField.AXIS_INDICES.value: dict(
                    request.axis_indices
                ),
                ViewerIntensityWindowField.RESOLVED_LIMITS.value: (
                    low_limit,
                    high_limit,
                ),
                ViewerIntensityWindowField.MATCHED_PAYLOAD_COUNT.value: len(records),
                ViewerIntensityWindowField.MATCHED_PAYLOAD_IDENTITIES.value: tuple(
                    matched_payload_identities
                ),
                ViewerIntensityWindowField.CONTRIBUTING_PAYLOAD_COUNT.value: (
                    contributing_payload_count
                ),
                ViewerIntensityWindowField.CONTRIBUTING_PIXEL_COUNT.value: (
                    contributing_pixel_count
                ),
            }
        )
        return response

    @staticmethod
    def _error(message: str) -> dict[str, object]:
        return ViewerControlReplyPayload(
            ViewerControlReplyHeader(
                ViewerProtocolStatus.ERROR,
                response_type="intensity_window_ack",
                message=message,
            )
        ).to_wire_mapping()


class NapariLayerRetirementControlAction(NapariResidentFrameMutationControlAction):
    """Qt-owned registered action; the coordinator owns the retirement recipe."""

    message_type = ApplicationViewerControlMessageType.RETIRE_LAYERS.value

    def handle(self, server, message) -> dict[str, object]:
        try:
            request = message.get(ViewerControlResponseField.PAYLOAD.value)
            if not isinstance(request, ViewerWindowLayerRetirementRequest):
                raise TypeError("Retirement requires ViewerWindowLayerRetirementRequest.")
            retired = _NAPARI_COMPONENT_DISPLAY_COORDINATOR.retire_layers(server, request)
            record = ViewerLayerRetirementResult(
                applied=True, retired_route_keys=retired,
                remaining_route_keys=tuple(server.layer_route_state.layers),
            )
            response = ViewerControlReplyHeader(
                ViewerProtocolStatus.SUCCESS, response_type="layer_retirement_ack",
            ).to_wire_mapping()
            response[ViewerControlField.RETIREMENT.value] = record.to_wire_mapping()
            return response
        except (LookupError, OSError, RuntimeError, TypeError, ValueError) as error:
            return ViewerControlReplyHeader(
                ViewerProtocolStatus.ERROR, response_type="layer_retirement_ack",
                message=str(error),
            ).to_wire_mapping()


class NapariLayerIsolationControlAction(NapariResidentFrameMutationControlAction):
    """Apply one atomic visibility and selection projection to mounted layers."""

    message_type = ViewerControlMessageType.ISOLATE_LAYERS.value

    def handle(
        self,
        server: NapariViewerServer,
        message: Mapping[str, object],
    ) -> dict[str, object]:
        try:
            server.require_viewer()
            request = message.get(ViewerControlResponseField.PAYLOAD.value)
            if not isinstance(request, ViewerLayerIsolationControlOptions):
                raise TypeError(
                    "Napari layer isolation payload must be "
                    "ViewerLayerIsolationControlOptions."
                )
            changed_route_count, missing_route_keys = self._apply(server, request)
        except (LookupError, OSError, RuntimeError, TypeError, ValueError) as exc:
            return ViewerControlReplyPayload(
                ViewerControlReplyHeader(
                    ViewerProtocolStatus.ERROR,
                    response_type="layer_isolation_ack",
                    message=str(exc),
                )
            ).to_wire_mapping()

        applied = not missing_route_keys
        response = NapariViewerStateProjection(
            server=server,
            viewer=server.viewer,
            request=ViewerStateControlOptions.from_overrides(
                include_component_values=False,
                include_payload_summaries=False,
            ),
        ).to_wire_mapping()
        response[ViewerControlResponseField.TYPE.value] = "layer_isolation_ack"
        response[ViewerControlResponseField.MESSAGE.value] = (
            "Viewer layer isolation applied."
            if applied
            else "Viewer layer isolation was not applied because routes are missing."
        )
        response[ViewerLayerIsolationField.APPLIED.value] = applied
        response[ViewerLayerIsolationField.CHANGED_ROUTE_COUNT.value] = (
            changed_route_count
        )
        response[ViewerLayerIsolationField.MISSING_ROUTE_KEYS.value] = (
            missing_route_keys
        )
        return response

    @staticmethod
    def _apply(
        server: NapariViewerServer,
        request: ViewerLayerIsolationControlOptions,
    ) -> tuple[int, tuple[str, ...]]:
        mounted_layers = tuple(
            (route_key, layer)
            for layer in server.viewer.layers
            if (route_key := server.layer_route_state.route_for_layer(layer))
            is not None
        )
        mounted_routes = frozenset(route_key for route_key, _ in mounted_layers)
        missing_route_keys = tuple(
            route_key
            for route_key in request.effective_visible_route_keys
            if route_key not in mounted_routes
        )
        if missing_route_keys:
            return 0, missing_route_keys

        navigation_action = NapariNavigationControlAction()
        prepared_navigations = tuple(
            navigation_action.prepare(server, request.navigation_for(route_key))
            for route_key, _ in mounted_layers
        )
        changed_route_count = sum(
            prepared.changes_viewer_state(server) for prepared in prepared_navigations
        )
        for prepared in prepared_navigations:
            navigation_action.apply_prepared(
                server,
                prepared,
                refresh_overlay=False,
            )
        server.display_pipeline.dimension_label_overlay.refresh()
        return changed_route_count, ()


class NapariScreenshotControlAction(
    NapariAppliedFrameControlAction, ViewerWindowSnapshotService
):
    """Registered action that captures the Napari Qt window."""

    message_type = ViewerControlMessageType.SCREENSHOT.value

    @staticmethod
    def qt_core():
        """Use Napari/Vispy's existing QtPy authority for timer and PNG device."""
        from qtpy import QtCore

        return QtCore

    def handle(
        self,
        server: NapariViewerServer,
        message: Mapping[str, object],
    ) -> dict[str, object]:
        """Snapshot capture requires the accepted local request budget."""
        raise RuntimeError("Snapshots require accepted-request dispatch, including immediate capture.")

    def dispatch_applied_frame(self, server, request: NapariAcceptedControlRequest) -> None:
        # Bind the original native response inputs and their source objects at
        # capture acceptance. A later, valid but different frame is not this one.
        viewer = server.require_viewer()
        native_frame = tuple(
            (layer, server.display_pipeline.native_data_objects(layer), layer._slice_input, layer._last_slice_id)
            for layer in viewer.layers if layer.visible
        )
        dimensions = NapariViewerStateProjection.native_dimensions(viewer).to_wire_mapping()
        super().request_capture(
            self.snapshot_request(server, request.message, request.observation_deadline),
            partial(
                request.complete_from, server, self._snapshot_native_reply,
                server, native_frame, dimensions,
            ),
            partial(request.fail_observation, server),
        )

    def validate_request(self, request: NapariAcceptedControlRequest) -> None:
        self.capture_spec(request.message)
        super().validate_request(request)

    @staticmethod
    def capture_spec(message):
        from python_introspect import validate_annotated_dataclass
        from formbridge.services.window_snapshot import WindowSnapshotCaptureSpec

        capture_spec = message.get(ViewerControlResponseField.PAYLOAD.value)
        if not isinstance(capture_spec, WindowSnapshotCaptureSpec):
            raise TypeError(
                "Napari screenshot control payload must be WindowSnapshotCaptureSpec."
            )
        # Unpickling does not run constructors and positional slot layouts can
        # differ between client and viewer versions. The original declarations
        # own validation; reject corrupted carriers before Qt dispatch.
        validate_annotated_dataclass(capture_spec)
        return capture_spec

    @staticmethod
    def snapshot_descriptor(server) -> ViewerWindowDescriptor:
        return ViewerWindowDescriptor(
            viewer_type=NapariViewer.viewer_type(), title=server.napari_window_title
        )

    @classmethod
    def snapshot_request(cls, server, message, operation_deadline: OperationDeadline):
        try:
            viewer = server.require_viewer()
        except RuntimeError as exc:
            raise ValueError(str(exc)) from exc

        from pyqt_reactive.services.window_snapshot import (
            QtWindowSnapshotRequest,
            OpenGLWidgetSnapshotRenderOwner,
        )

        capture_spec = cls.capture_spec(message)
        return QtWindowSnapshotRequest(
            widget=viewer.window.qt_viewer.window(),
            capture=capture_spec,
            subject_id=f"{NapariViewer.wire_value}_{server.port}",
            title=server.napari_window_title,
            operation_deadline=operation_deadline,
            render_owner=OpenGLWidgetSnapshotRenderOwner(
                server.viewer.window.qt_viewer.canvas.native
            ),
        )

    def _snapshot_native_reply(self, server, native_frame, dimensions, snapshot):
        viewer = server.require_viewer()
        layers = tuple(layer for layer in viewer.layers if layer.visible)
        if (
            layers != tuple(member[0] for member in native_frame)
            or any(
                not server.display_pipeline.same_native_data_objects(layer, data)
                or layer._slice_input != slice_input
                or layer._last_slice_id != request_id
                for layer, data, slice_input, request_id in native_frame
            )
            or NapariViewerStateProjection.native_dimensions(viewer).to_wire_mapping() != dimensions
        ):
            raise RuntimeError("Snapshot source frame changed during native rendering.")
        return self._native_reply(
            server, self.snapshot_reply(self.snapshot_descriptor(server), snapshot), dimensions,
        )

    @staticmethod
    def _native_reply(server, response, dimensions):
        if not server.display_pipeline.native_frame_applied():
            raise RuntimeError("Snapshot native frame changed before capture completion.")
        response[ViewerControlField.NATIVE_DIMENSIONS.value] = dimensions
        return response


class NapariBatchStreamMessageHandler(NapariStreamMessageHandler):
    """Registered stream handler for batched Napari payloads."""

    message_type = ViewerBatchMessageType.BATCH

    def accept(
        self,
        server: NapariViewerServer,
        data: Mapping[str, NapariWireValue],
    ) -> NapariAcceptedStreamBatch:
        batch_payload = NapariBatchPayload.from_json_payload(data)
        return NapariAcceptedStreamBatch(
            payload=batch_payload,
            items=tuple(
                server._accept_single_image(
                    image_info,
                    batch_payload,
                    batch_payload.viewer_display_config,
                )
                for image_info in batch_payload.images
            ),
        )
