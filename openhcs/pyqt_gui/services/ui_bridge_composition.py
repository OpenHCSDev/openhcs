"""Composition root for the OpenHCS GUI's UI bridge."""

from __future__ import annotations

from typing import TYPE_CHECKING

import openhcs.pyqt_gui.services.ui_bridge_live_overview  # noqa: F401  (provider set)
import openhcs.pyqt_gui.services.ui_bridge_pipeline_editor  # noqa: F401  (provider set)
import openhcs.pyqt_gui.services.ui_bridge_plate_manager  # noqa: F401  (provider set)
import openhcs.pyqt_gui.services.ui_bridge_windows  # noqa: F401  (provider set)
import pyqt_reactive.bridge.object_state_documents  # noqa: F401  (provider set)



