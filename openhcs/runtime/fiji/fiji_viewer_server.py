"""
Fiji viewer server for OpenHCS.

ZMQ-based server that receives images from FijiStreamingBackend and displays them
via PyImageJ. Inherits from ZMQServer ABC for ping/pong handshake and dual-channel pattern.
"""

from __future__ import annotations

import logging
import time
from collections.abc import Callable, Mapping

import zmq
from arraypipe.axes.viewer_component_metadata import ViewerComponentNameMetadata
from arraypipe.config.streaming_config_factory import ViewerProcessLaunchConfig
from arraypipe.execution.viewer_contract_types import ViewerSettleProgress
from arraypipe.runtime.viewer.viewer_control_actions import ViewerServerPort
from arraypipe.runtime.viewer.viewer_control_protocol import ApplicationViewerServerABC
from polystore.imagej_runtime import FIJI_IMAGEJ_RUNTIME

from openhcs.application import OpenHCS
from openhcs.runtime.fiji.fiji_batch_dispatch import (
    FijiBatchDispatcher,
    FijiViewerServerHost,
)
from openhcs.runtime.fiji.fiji_dimension_overlays import FijiDimensionOverlayController
from openhcs.runtime.fiji.fiji_hyperstack_builder import FijiHyperstackBuilder
from openhcs.runtime.fiji.fiji_window_state import FijiWindowRegistry
from openhcs.runtime.fiji.fiji_wire_models import FijiHyperstackCoordinates
from openhcs.runtime.fiji.fiji_wire_payloads import (
    FijiControlAction,
    FijiImagePayload,
    FijiViewerServerLaunchConfig,
    FijiWireValue,
)
from openhcs.runtime.viewer.fiji_display_settings import FijiDisplaySettings
from openhcs.runtime.viewer.viewer_families import FijiViewer

logger = logging.getLogger(__name__)


class FijiViewerServer(
    ViewerServerPort, ApplicationViewerServerABC, FijiViewerServerHost
):
    """
    ZMQ server for Fiji viewer that receives images from clients.

    Inherits from ZMQServer ABC to get ping/pong, port management, etc.
    Uses REP socket to receive images from pipeline clients.
    Displays images via PyImageJ.
    """

    _server_type = FijiViewer.wire_value

    DEBOUNCE_DELAY_MS = 500
    MAX_DEBOUNCE_WAIT_MS = 2000

    def __init__(self, launch_config: FijiViewerServerLaunchConfig):
        """Initialize Fiji viewer server."""
        self.launch_config = launch_config
        super().__init__(
            launch_config.port,
            viewer_type=FijiViewer.wire_value,
            host=launch_config.process_launch.listen_host,
            log_file_path=launch_config.log_file_path,
            data_socket_type=zmq.REP,
            transport_mode=launch_config.transport_mode,
            config=launch_config.resolved_zmq_config,
        )
        self.application = OpenHCS.endpoint_application()
        self.ij = None
        self._shutdown_requested = False
        self.windows = FijiWindowRegistry()
        self.batch_processor = FijiBatchDispatcher(self)
        self._overlays = FijiDimensionOverlayController(
            windows=self.windows,
            hyperstack_lock=self.batch_processor.hyperstack_lock,
            ij_gateway=lambda: self.ij,
        )
        self._hyperstack_builder = FijiHyperstackBuilder(self, self._overlays)

    def _wait_for_swing_ui_ready(self, timeout: float = 5.0) -> bool:
        """Wait for Java Swing UI to be fully initialized."""
        import scyjava as sj

        start_time = time.time()
        while time.time() - start_time < timeout:
            try:
                UIManager = sj.jimport("javax.swing.UIManager")
                look_and_feel = UIManager.getLookAndFeel()
                if look_and_feel is not None:
                    ui_defaults = UIManager.getDefaults()
                    list_ui = ui_defaults.get("ListUI")
                    if list_ui is not None:
                        logger.info(
                            "🔬 FIJI SERVER: Java Swing UI is ready (UIDefaults populated)"
                        )
                        return True
                    logger.debug(
                        "🔬 FIJI SERVER: Waiting for UIDefaults to populate..."
                    )
            except Exception as e:
                logger.debug(f"🔬 FIJI SERVER: Waiting for Swing UI: {e}")
            time.sleep(0.1)

        logger.warning("🔬 FIJI SERVER: Timeout waiting for Swing UI initialization")
        return False

    def start(self):
        """Start server and initialize PyImageJ."""
        try:
            import imagej
            import scyjava as sj

            logger.info("🔬 FIJI SERVER: Initializing PyImageJ...")

            if not self.launch_config.display_enabled:
                self.ij = FIJI_IMAGEJ_RUNTIME.initialize(
                    imagej,
                    sj,
                    mode="headless",
                )
                logger.info("🔬 FIJI SERVER: PyImageJ initialized in headless mode")
            else:
                try:
                    self.ij = FIJI_IMAGEJ_RUNTIME.initialize(
                        imagej,
                        sj,
                        mode="interactive",
                    )
                    self.ij.ui().showUI()
                    logger.info(
                        "🔬 FIJI SERVER: PyImageJ initialized in interactive mode with UI shown"
                    )
                    if not self._wait_for_swing_ui_ready(timeout=5.0):
                        logger.warning(
                            "🔬 FIJI SERVER: Swing UI may not be fully initialized, proceeding anyway"
                        )
                except OSError as e:
                    if any(
                        str(arg) == "Cannot enable interactive mode" for arg in e.args
                    ):
                        logger.warning(
                            "🔬 FIJI SERVER: Interactive mode failed (likely macOS), using headless mode"
                        )
                        self.ij = FIJI_IMAGEJ_RUNTIME.initialize(
                            imagej,
                            sj,
                            mode="headless",
                        )
                        logger.info(
                            "🔬 FIJI SERVER: PyImageJ initialized in headless mode"
                        )
                    else:
                        raise
        except ImportError:
            raise ImportError(
                "PyImageJ not available. Install with: pip install 'openhcs[viz]'"
            )

        super().start()

    def stop(self) -> None:
        """Stop transport resources, then close the process-owned ImageJ JVM."""
        gateway = self.ij
        self.ij = None
        try:
            super().stop()
        finally:
            if gateway is not None:
                import scyjava as sj

                FIJI_IMAGEJ_RUNTIME.shutdown(gateway, sj)

    control_actions = FijiControlAction
    viewer_display_name = "Fiji"

    @property
    def process_launch(self) -> ViewerProcessLaunchConfig:
        return self.launch_config.process_launch

    def shut_down_after_reply(self) -> None:
        logger.info("🔬 FIJI SERVER: shutdown requested, closing after acknowledgement")
        self._shutdown_requested = True

    def clear_stream_state(self) -> None:
        logger.info(
            "🔬 FIJI SERVER: Clearing dimension values (had %d windows)",
            self.windows.count_with_dimensions(),
        )
        self.batch_processor.settlement.reset()
        self.windows.clear_dimensions_and_labels()

    def settle_progress(self) -> ViewerSettleProgress:
        return self.batch_processor.settlement.progress()

    def settle_failure_message(self) -> str | None:
        return self.batch_processor.settlement.failure_message()

    def handle_data_message(self, message: Mapping[str, FijiWireValue]):
        """Handle incoming image data - called by process_messages()."""

    def display_image(self, image_data, metadata: dict) -> None:
        """Display a single image payload (no-op; Fiji uses batch processing)."""
        return

    def _build_single_hyperstack(
        self,
        window_key: str,
        images: list[FijiImagePayload],
        display_config: FijiDisplaySettings,
        coordinates: FijiHyperstackCoordinates,
        component_names_metadata: ViewerComponentNameMetadata | None = None,
        work_unit_completed: Callable[[], None] | None = None,
    ) -> None:
        """Build or update one ImageJ hyperstack from streamed image payloads."""
        self._hyperstack_builder.build_single_hyperstack(
            window_key,
            images,
            display_config,
            coordinates,
            component_names_metadata=component_names_metadata,
            work_unit_completed=work_unit_completed,
        )

    def request_shutdown(self):
        """Request graceful shutdown."""
        self._shutdown_requested = True
        self.stop()
