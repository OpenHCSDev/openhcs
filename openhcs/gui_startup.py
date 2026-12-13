"""OpenHCS desktop startup entry point delegating to ``arraypipe.desktop.gui_startup``.

This module intentionally imports only stdlib and ``arraypipe.desktop.gui_startup``
at module load time so PySide6 is never imported before the early progress child
process paints.
"""
from __future__ import annotations

from dataclasses import dataclass

from arraypipe.desktop.gui_startup import run_gui_startup
from arraypipe.desktop.gui_startup_window import GuiStartupAppSpec

STARTUP_HANDOFF_EVENT_ENVIRONMENT = "OPENHCS_STARTUP_HANDOFF_EVENT"


@dataclass(frozen=True)
class _OpenHCSGuiStartupSpec(GuiStartupAppSpec):
    """OpenHCS branding hooks for the shared ArrayPipe startup progress dialog."""

    def add_brand_mark(self, brand_row: object) -> None:
        from PySide6.QtCore import QSize
        from PySide6.QtWidgets import QLabel

        from openhcs.pyqt_gui.branding import openhcs_brand_pixmap
        from openhcs.resources.brand import BrandAsset

        brand_mark = QLabel()
        brand_mark.setObjectName("startupBrandMark")
        brand_mark.setPixmap(openhcs_brand_pixmap(BrandAsset.MARK, QSize(104, 64)))
        brand_mark.setFixedSize(104, 64)
        brand_row.addWidget(brand_mark)

    def apply_window_icon(self, app: object, window: object) -> None:
        from openhcs.pyqt_gui.branding import openhcs_application_icon

        application_icon = openhcs_application_icon()
        app.setWindowIcon(application_icon)
        window.setWindowIcon(application_icon)


OPENHCS_STARTUP_SPEC = _OpenHCSGuiStartupSpec(
    display_name="OpenHCS",
    subtitle="Preparing the high-content screening workspace",
    launch_module_name="openhcs.pyqt_gui.launch",
    child_module_name="openhcs.gui_startup",
    progress_env_var="OPENHCS_STARTUP_PROGRESS",
    handoff_event_env_var=STARTUP_HANDOFF_EVENT_ENVIRONMENT,
    gui_extra_name="gui",
)


def main() -> int | None:
    """Launch the early progress surface, then run the authoritative GUI path."""
    return run_gui_startup(OPENHCS_STARTUP_SPEC)


if __name__ == "__main__":
    raise SystemExit(main())
