from __future__ import annotations

import logging
import os
import sys

from arraypipe.config.streaming_config_factory import ViewerProcessLaunchConfig
from arraypipe.runtime.viewer.viewer_launch_environment import ViewerQtEnvironmentPolicy
from qtpy.QtCore import Qt, QTimer
from zmqruntime.config import TransportMode

from openhcs.application.import_authority import OpenHCSRuntimeImportAuthority
from openhcs.runtime.napari.napari_server_request import NapariViewerServerRequest
from openhcs.runtime.napari.napari_viewer_server import NapariViewerServer
# The viewer process is where napari runs; its control actions and layer display
# handlers register into the server's families here, so importing the package from
# a process without napari (the GUI) never needs napari.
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
    ViewerControlMessageType,
    ViewerControlReplyHeader,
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
import openhcs.runtime.napari.napari_intensity_control_actions  # noqa: E402, F401
import openhcs.runtime.napari.napari_layer_display_handlers  # noqa: E402, F401
import polystore
from itertools import combinations
from weakref import ref
from arraypipe.runtime.viewer.viewer_navigation_controls import ViewerNavigationControlOptions
from napari import Viewer
from qtpy.QtWidgets import QComboBox, QLabel, QPushButton, QVBoxLayout, QWidget
from openhcs.runtime.napari.napari_navigation_actions import NapariNavigationControlAction

class OpenHCSOrthogonalWidget(QWidget):
    """Project mounted semantic routes into the shared typed native command."""

    def __init__(self, server: NapariViewerServer):
        super().__init__()
        self._server = ref(server)
        self.routes = QComboBox(self)
        self.planes = QComboBox(self)
        self.apply_button = QPushButton("Apply spatial plane", self)
        self.status = QLabel(self)
        self.status.setWordWrap(True)
        layout = QVBoxLayout(self)
        for widget in (self.routes, self.planes, self.apply_button, self.status):
            layout.addWidget(widget)
        self.routes.currentIndexChanged.connect(self.refresh_planes)
        self.apply_button.clicked.connect(self.apply_plane)
        self._refresh_timer = QTimer(self)
        self._refresh_timer.setSingleShot(True)
        self._refresh_timer.timeout.connect(self.refresh)
        server.viewer.layers.events.inserted.connect((self, "queue_refresh"))
        server.viewer.layers.events.removed.connect((self, "queue_refresh"))
        server.viewer.dims.events.order.connect((self, "read_native_state"))
        server.viewer.dims.events.ndisplay.connect((self, "read_native_state"))
        server.viewer.dims.events.axis_labels.connect((self, "read_native_state"))
        self.refresh()

    def queue_refresh(self, *_args) -> None:
        """Coalesce native mount events until the route owner finishes this Qt turn."""
        self._refresh_timer.start(0)

    @property
    def server(self) -> NapariViewerServer:
        server = self._server()
        if server is None:
            raise RuntimeError('The managed OpenHCS viewer is no longer available.')
        return server.require_available()

    def refresh(self) -> None:
        selected = self.routes.currentData()
        self.routes.blockSignals(True)
        self.routes.clear()
        for route, state in self.server.layer_route_state.mounted_dimension_states():
            state.for_state_refresh(route, self)
        previous = self.routes.findData(selected)
        if previous >= 0:
            self.routes.setCurrentIndex(previous)
        self.routes.blockSignals(False)
        self.refresh_planes()

    def refresh_planes(self, *_args) -> None:
        self.planes.clear()
        route = self.routes.currentData()
        if route is not None:
            presentation = self.server.layer_route_state.route(
                route
            ).dimension_state().presentation
            if presentation is not None:
                for pair in combinations(presentation.spatial_axis_labels, 2):
                    self.planes.addItem(" / ".join(pair), pair)
        self.apply_button.setEnabled(self.planes.count() > 0)
        self.read_native_state()

    def read_native_state(self, *_args) -> None:
        dims = self.server.viewer.dims
        axes = tuple(str(dims.axis_labels[axis]) for axis in dims.displayed)
        self.status.setText(
            f"Actual native view: {' / '.join(axes)} ({dims.ndisplay}D)"
        )

    def apply_plane(self) -> None:

        route, pair = self.routes.currentData(), self.planes.currentData()
        if route is None or pair is None:
            return
        reply = NapariNavigationControlAction().handle(
            self.server,
            {
                "payload": ViewerNavigationControlOptions(
                    route_key=route, display_axes=pair
                )
            },
        )
        self.read_native_state()
        if reply["status"] != "success":
            self.status.setText(str(reply["message"]))
def make_orthogonal_widget(napari_viewer: Viewer) -> OpenHCSOrthogonalWidget:
    """Bind through the existing Qt owner graph; never infer unmanaged routes."""
    widgets = napari_viewer.window.qt_viewer.window().findChildren(
        OpenHCSOrthogonalWidget
    )
    if not widgets:
        raise ValueError(
            "OpenHCS orthogonal review requires an OpenHCS managed viewer."
        )
    server = widgets[0].server
    if server.viewer is not napari_viewer or any(
        widget.server is not server for widget in widgets
    ):
        raise ValueError(
            "Orthogonal widget graph has conflicting managed viewer ownership."
        )
    return OpenHCSOrthogonalWidget(server)



class NapariStateControlAction(NapariAppliedFrameControlAction):
    """Registered action that reports live layer and axis state."""

    message_type = ViewerControlMessageType.STATE.value

    def handle(
        self,
        server: NapariViewerServer,
        message: Mapping[str, object],
    ) -> dict[str, object]:
        return self._handle_viewer_projection(
            server,
            message,
            response_type="state_ack",
            request_type=ViewerStateControlOptions,
            type_error="Napari state control payload must be ViewerStateControlOptions.",
            projection_cls=NapariViewerStateProjection,
        )

class NapariPayloadsControlAction(NapariControlAction):
    """Registered action that reports live payload records by layer and axis."""

    message_type = ViewerControlMessageType.PAYLOADS.value

    def handle(
        self,
        server: NapariViewerServer,
        message: Mapping[str, object],
    ) -> dict[str, object]:
        return self._handle_viewer_projection(
            server,
            message,
            response_type="payloads_ack",
            request_type=ViewerPayloadProjectionOptions,
            type_error=(
                "Napari payload control payload must be "
                "ViewerPayloadProjectionOptions."
            ),
            projection_cls=NapariViewerPayloadProjection,
        )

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
        response_type = f"{self.message_type}_ack"
        try:
            request = self._require_payload(
                message,
                self.request_type,
                f"Presentation payload must be {self.request_type.__name__}.",
            )
            snapshot = self.apply_presentation(server, request)
            response = ViewerControlReplyHeader(
                ViewerProtocolStatus.SUCCESS,
                response_type=response_type,
            ).to_wire_mapping()
            response[self.response_field.value] = snapshot.to_wire_mapping()
            return response
        except (LookupError, OSError, RuntimeError, TypeError, ValueError) as error:
            return self._error_reply(response_type, str(error))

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

    @staticmethod
    def _native_frame_matches(server, layers, native_frame) -> bool:
        if layers != tuple(member[0] for member in native_frame):
            return False
        for layer, data, slice_input, request_id in native_frame:
            if not server.display_pipeline.same_native_data_objects(layer, data):
                return False
            if layer._slice_input != slice_input or layer._last_slice_id != request_id:
                return False
        return True

    def _snapshot_native_reply(self, server, native_frame, dimensions, snapshot):
        viewer = server.require_viewer()
        layers = tuple(layer for layer in viewer.layers if layer.visible)
        if (
            not self._native_frame_matches(server, layers, native_frame)
            or NapariViewerStateProjection.native_dimensions(viewer).to_wire_mapping()
            != dimensions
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

try:
    import napari
except ImportError:
    napari = None


logger = logging.getLogger(__name__)


_DEFAULT_WINDOW_SCREEN_FRACTION = 0.9


_FEATURE_TABLE_HEIGHT_FRACTION = 0.32


def _apply_default_window_layout(viewer, result_selection_dock) -> None:
    """Give the image canvas and authoritative ROI table useful space."""

    qt_window = result_selection_dock.window()
    available_geometry = qt_window.screen().availableGeometry()
    target_width = min(
        available_geometry.width(),
        max(
            qt_window.width(),
            round(available_geometry.width() * _DEFAULT_WINDOW_SCREEN_FRACTION),
        ),
    )
    target_height = min(
        available_geometry.height(),
        max(
            qt_window.height(),
            round(available_geometry.height() * _DEFAULT_WINDOW_SCREEN_FRACTION),
        ),
    )

    bottom_area = Qt.DockWidgetArea.BottomDockWidgetArea
    qt_window.setCorner(Qt.Corner.BottomLeftCorner, bottom_area)
    qt_window.setCorner(Qt.Corner.BottomRightCorner, bottom_area)
    qt_window.addDockWidget(bottom_area, result_selection_dock)
    qt_window.showNormal()
    qt_window.resize(target_width, target_height)
    qt_window.resizeDocks(
        [result_selection_dock],
        [round(target_height * _FEATURE_TABLE_HEIGHT_FRACTION)],
        Qt.Orientation.Vertical,
    )


def _apply_scope_accent_styling(result_selection_dock, scope_accent_color: str) -> None:
    """Mark one viewer with the exact accent projected by its owning UI scope."""

    from qtpy.QtGui import QColor

    accent = QColor(scope_accent_color)
    if not accent.isValid():
        raise ValueError(f"Invalid scope accent color: {scope_accent_color!r}")
    canonical_color = accent.name().lower()
    qt_window = result_selection_dock.window()
    qt_window.setProperty("openhcs_scope_accent_color", canonical_color)
    existing_style = qt_window.styleSheet()
    scope_style = f"QMainWindow {{ border: 6px solid {canonical_color}; }}"
    qt_window.setStyleSheet(f"{existing_style}\n{scope_style}".strip())


def run_napari_viewer_process(
    port: int,
    viewer_title: str,
    replace_layers: bool = False,
    log_file_path: str | None = None,
    transport_mode: TransportMode = TransportMode.IPC,
    scope_accent_color: str | None = None,
    font_dpi: int | None = None,
    listen_host: str = "127.0.0.1",
) -> None:
    """
    Napari viewer process entry point. Runs in a separate process.
    Listens for ZeroMQ messages with image data to display.

    Args:
        port: ZMQ port to listen on
        viewer_title: Title for the napari viewer window
        replace_layers: If True, replace existing layers; if False, add new layers with unique names
        log_file_path: Path to log file (for client discovery via ping/pong)
        transport_mode: ZMQ transport mode (IPC or TCP)
        scope_accent_color: Exact UI-owned scope accent used to frame this window
        font_dpi: Explicit Qt font DPI applied before viewer construction
        listen_host: Explicit TCP bind interface; defaults to local-only
    """

    logger.warning(
        "Viewer import provenance: server=%s; openhcs_root=%s; polystore=%s",
        sys.modules[NapariViewerServer.__module__].__file__,
        OpenHCSRuntimeImportAuthority.current().import_root,
        polystore.__file__,
    )
    server: NapariViewerServer | None = None
    try:
        request = NapariViewerServerRequest(
            port=port,
            viewer_title=viewer_title,
            replace_layers=replace_layers,
            log_file_path=log_file_path,
            transport_mode=transport_mode,
            process_launch=ViewerProcessLaunchConfig(
                qt_font_dpi=font_dpi,
                listen_host=listen_host,
            ),
        )

        # Create ZMQ server instance (inherits from ZMQServer ABC)
        server = NapariViewerServer(request)

        # OpenCV wheels can replace Qt's platform-plugin path when imported.
        # Reassert the active binding's authoritative path after module imports
        # and immediately before native Qt/Napari construction.
        ViewerQtEnvironmentPolicy(font_dpi=font_dpi).apply_to(os.environ)

        # Create napari viewer in this process (main thread)
        viewer = napari.Viewer(title=viewer_title, show=True)
        server.viewer = viewer

        orthogonal_widget = OpenHCSOrthogonalWidget(server)
        viewer.window.add_dock_widget(
            orthogonal_widget, name="OpenHCS Spatial Planes", area="right"
        )
        result_selection_surface = server.require_result_selection_surface()
        _apply_default_window_layout(viewer, result_selection_surface.dock)
        if scope_accent_color is not None:
            _apply_scope_accent_styling(
                result_selection_surface.dock,
                scope_accent_color,
            )
        logger.info("🔬 NAPARI PROCESS: Qt viewer construction complete")

        # Initialize layers dictionary with existing layers (for reconnection scenarios)
        for layer in viewer.layers:
            server.layer_route_state.route(layer.name).set_layer(layer)

        # Enable text overlay for dimension labels
        viewer.text_overlay.visible = True
        viewer.text_overlay.color = "white"
        viewer.text_overlay.font_size = 14

        # Use proper Qt event loop integration
        from qtpy import QtWidgets

        # Get the Qt application
        app = QtWidgets.QApplication.instance()
        if app is None:
            app = QtWidgets.QApplication(sys.argv)

        # Ensure the application DOES quit when the napari window closes
        app.setQuitOnLastWindowClosed(True)

        # Set up a QTimer for message processing
        message_service_started = False
        message_timer: QTimer | None = None
        message_service_start_error: Exception | None = None

        def fail_message_service_start(error: Exception) -> None:
            nonlocal message_service_start_error
            message_service_start_error = error
            if message_timer is not None:
                message_timer.stop()
            logger.exception("🔬 NAPARI PROCESS: Failed to start Qt message service")
            app.quit()

        def process_messages() -> None:
            nonlocal message_service_started
            if not message_service_started:
                try:
                    server.start()
                # A Qt callback cannot propagate to the launcher. Convert every
                # endpoint-start failure into the retained startup error instead.
                except Exception as error:  # noqa: BLE001
                    fail_message_service_start(error)
                    return
                message_service_started = True
                logger.info("🔬 NAPARI PROCESS: First Qt message-service callback")
                logger.info("🔬 NAPARI PROCESS: ZMQ endpoints bound")

            # The socket-owning transport thread has already copied shared-memory
            # payloads. Drain those immutable batches before control settlement so
            # a SETTLE request cannot overtake accepted display work.
            server.process_accepted_stream_messages()

            # Process control messages (ping/pong handled by ABC) on Qt because
            # viewer state and navigation remain Qt-owned.
            server.process_messages()

        # Do not publish transport endpoints until Qt has dispatched at least one
        # event and the recurring service timer is live. Endpoint presence must
        # never advertise a server that the event loop cannot yet service.
        def start_message_service() -> None:
            nonlocal message_timer
            message_timer = QTimer(app)
            try:
                message_timer.timeout.connect(process_messages)
                message_timer.start(50)
            except Exception as error:
                fail_message_service_start(error)

        QTimer.singleShot(0, start_message_service)

        logger.info("🔬 NAPARI PROCESS: Starting Qt event loop")

        # Run the Qt event loop - this keeps napari responsive
        app.exec_()
        if message_timer is not None:
            message_timer.stop()
        if message_service_start_error is not None:
            raise RuntimeError(
                "Napari Qt message service failed during startup."
            ) from message_service_start_error

    except Exception:
        logger.exception("🔬 NAPARI PROCESS: Fatal error")
        raise
    finally:
        logger.info("🔬 NAPARI PROCESS: Shutting down")
        if server is not None:
            server.stop()
