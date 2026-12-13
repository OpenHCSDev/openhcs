"""Concrete Napari viewer control actions and batch stream message handler."""

from __future__ import annotations

from abc import abstractmethod
from collections.abc import Mapping
from functools import partial
from typing import ClassVar

from arraypipe.agent.dto.viewer import ViewerWindowDescriptor
from arraypipe.runtime.viewer.viewer_control_options import ViewerStateControlOptions
from arraypipe.runtime.viewer.viewer_control_protocol import (
    ApplicationViewerControlMessageType,
    ViewerControlField,
)
from arraypipe.runtime.viewer.viewer_controls import (
    ViewerPolylineControlOptions,
    ViewerRegionControlOptions,
)
from arraypipe.runtime.viewer.viewer_measurements import NativeImageMeasurement
from arraypipe.runtime.viewer.viewer_protocol import (
    ViewerBatchMessageType,
    ViewerControlMessageType,
    ViewerControlReplyHeader,
    ViewerControlReplyPayload,
    ViewerControlResponseField,
    ViewerDeclaredWireValue,
    ViewerImageColorControlOptions,
    ViewerNativeImageColorPresentation,
    ViewerNativeWindowControlOptions,
    ViewerPayloadProjectionOptions,
)
from arraypipe.runtime.viewer.viewer_snapshot import ViewerWindowSnapshotService
from napari.layers import Image
from napari.layers.base._base_constants import Blending
from napari.utils.colormaps import ensure_colormap
from polystore.streaming.receivers.napari.viewport_presentation import NapariNativeViewportPresentation
from zmqruntime.timeouts import OperationDeadline
from zmqruntime.viewer_protocol import (
    ViewerNativeViewportPresentation,
    ViewerProtocolStatus,
)

from openhcs.runtime.napari.napari_control_action_base import (
    NapariAcceptedControlRequest,
    NapariControlAction,
)
from openhcs.runtime.napari.napari_navigation_actions import (
    NapariAppliedFrameControlAction,
    NapariFeatureMeasurementControlAction,
    NapariMountedRouteControlAction,
)
from openhcs.runtime.napari.napari_viewer_projections import (
    NapariViewerPayloadProjection,
    NapariViewerStateProjection,
)
from openhcs.runtime.viewer.viewer_families import NapariViewer
from openhcs.runtime.napari.napari_streaming_handlers import NapariNativeWindowPresentation
from openhcs.runtime.napari.napari_viewer_models import (
    NapariBatchPayload,
    NapariWireValue,
)
from openhcs.runtime.napari.napari_viewer_server import (
    NapariAcceptedStreamBatch,
    NapariStreamMessageHandler,
    NapariViewerServer,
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
