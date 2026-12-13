"""Composition root for the OpenHCS GUI's UI bridge."""

from __future__ import annotations

from arraypipe.qt.services.ui_bridge_composition_root import (
    ArrayPipeUiBridgeCompositionRoot,
)

import openhcs.pyqt_gui.services.ui_bridge_live_measurements  # noqa: F401  (provider set)
import openhcs.pyqt_gui.services.ui_bridge_plate_manager  # noqa: F401  (provider set)
import openhcs.pyqt_gui.services.ui_bridge_windows  # noqa: F401  (provider set)

from openhcs.pyqt_gui.services.ui_agent_bridge import OpenHCSUiAgentBridgeService


class OpenHCSUiBridgeCompositionRoot(ArrayPipeUiBridgeCompositionRoot):
    """Build an OpenHCS UI bridge service from registered provider sets."""

    bridge_service_class = OpenHCSUiAgentBridgeService
