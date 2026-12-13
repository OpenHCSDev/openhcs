"""OpenHCS-specific managed windows extending ArrayPipe's generic window bases."""

from __future__ import annotations

from arraypipe.qt.windows.managed_windows import (
    DatasetBrowserWindow,
    DatasetManagerWindow,
    ZMQServerManagerWindow,
)

from openhcs.agent.ui_bridge_identities import ImageBrowserWindowIdentity
from openhcs.pyqt_gui.widgets.plate_manager import PlateManagerWidget


class PlateManagerWindow(DatasetManagerWindow):
    """Floating OpenHCS plate list rendering the main window's session."""

    manager_widget_class = PlateManagerWidget


class OpenHCSZMQServerManagerWindow(ZMQServerManagerWindow):
    """Floating ZMQ server manager with OpenHCS Napari/Fiji title."""

    window_widget_title = "ZMQ Servers (Execution + UI Bridge + Napari + Fiji)"


class ImageBrowserWindow(DatasetBrowserWindow):
    """Floating microscopy image browser synchronized with the plate manager."""

    window_identity = ImageBrowserWindowIdentity
