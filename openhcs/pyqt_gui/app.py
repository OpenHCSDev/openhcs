"""OpenHCS PySide6 Application."""

from __future__ import annotations

import sys
from pathlib import Path

from arraypipe.qt.app import ArrayPipeQtApp
from PySide6.QtGui import QIcon

from openhcs.pyqt_gui.branding import openhcs_application_icon
from openhcs.pyqt_gui.config import UIConfig
from openhcs.pyqt_gui.main import OpenHCSMainWindow
from openhcs.pyqt_gui.widgets.plate_manager import PlateManagerWidget


class OpenHCSPyQtApp(ArrayPipeQtApp):
    """OpenHCS desktop PySide6 application backed by ArrayPipeQtApp."""

    main_window_class = OpenHCSMainWindow
    dataset_manager_type = PlateManagerWidget
    ui_config_type = UIConfig
    organization_name = "OpenHCS Development Team"
    organization_domain = "openhcs.org"

    def application_icon(self) -> QIcon:
        return openhcs_application_icon()

    def jedi_project_paths(self) -> tuple[Path, Path]:
        pkg_root = Path(__file__).resolve().parents[1]
        repo_root = pkg_root.parent if pkg_root.name == "openhcs" else pkg_root
        return (pkg_root, repo_root)


if __name__ == "__main__":
    print(
        "Use 'python -m openhcs.pyqt_gui' or 'python -m openhcs.pyqt_gui.launch' to start the GUI"
    )
    sys.exit(1)
