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
import openhcs.runtime.napari.napari_control_actions  # noqa: E402, F401
import openhcs.runtime.napari.napari_intensity_control_actions  # noqa: E402, F401
import openhcs.runtime.napari.napari_layer_display_handlers  # noqa: E402, F401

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
    import polystore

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
        from openhcs.runtime.napari.napari_orthogonal_widget import OpenHCSOrthogonalWidget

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
