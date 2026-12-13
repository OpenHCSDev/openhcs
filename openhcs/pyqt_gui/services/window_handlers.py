"""OpenHCS window factory registration backed by ArrayPipe's generic authority."""

from __future__ import annotations

from arraypipe.qt.services.window_handlers import (
    ArrayPipeWindowCreationAuthority,
    register_arraypipe_window_handlers,
)

from openhcs.pyqt_gui.config import UIConfig, save_ui_config_sync
from openhcs.pyqt_gui.widgets.plate_manager import PlateManagerWidget


class OpenHCSWindowCreationAuthority(ArrayPipeWindowCreationAuthority):
    """OpenHCS binding for ArrayPipe scope-to-window construction."""

    dataset_manager_type = PlateManagerWidget
    ui_config_type = UIConfig

    def save_ui_config(self, new_config: UIConfig) -> bool:
        return save_ui_config_sync(new_config)


def register_openhcs_window_handlers() -> None:
    """Register all OpenHCS window handlers with ScopeWindowRegistry."""
    register_arraypipe_window_handlers(OpenHCSWindowCreationAuthority())
