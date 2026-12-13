#!/usr/bin/env python3
"""OpenHCS PySide6 GUI Launcher."""

from __future__ import annotations

import argparse
import sys

from openhcs.pyqt_gui import apply_early_silent_log_level
from openhcs.utils.environment import OpenHCSProcessEnvironment

apply_early_silent_log_level()

from arraypipe.desktop.gui_startup import GuiStartupProgressReporterABC
from arraypipe.qt.launch import (
    DEFAULT_OPTIONAL_GUI_DEPS,
    build_gui_argument_parser,
    launch_arraypipe_gui,
)
from openhcs import __version__ as OPENHCS_VERSION

OPENHCS_OPTIONAL_GUI_DEPS: dict[str, str] = {
    **DEFAULT_OPTIONAL_GUI_DEPS,
    "cupy": "GPU acceleration",
}


def parse_arguments() -> argparse.Namespace:
    """Parse OpenHCS PySide6 GUI command-line arguments."""
    return build_gui_argument_parser(
        description="OpenHCS PySide6 GUI - High-Content Screening Platform",
        version_text=f"OpenHCS PySide6 GUI {OPENHCS_VERSION}",
    ).parse_args()


def main(
    *,
    arguments: argparse.Namespace | None = None,
    startup_progress: GuiStartupProgressReporterABC | None = None,
) -> int:
    """Main entry point for the OpenHCS PySide6 GUI launcher."""
    from openhcs.pyqt_gui.app import OpenHCSPyQtApp
    from openhcs.pyqt_gui.config import load_cached_ui_config_sync

    return launch_arraypipe_gui(
        app_class=OpenHCSPyQtApp,
        load_ui_config=load_cached_ui_config_sync,
        arguments=arguments,
        description="OpenHCS PySide6 GUI - High-Content Screening Platform",
        optional_deps=OPENHCS_OPTIONAL_GUI_DEPS,
        enable_cpu_only_mode=OpenHCSProcessEnvironment.enable_cpu_only_mode,
        cpu_only_mode=OpenHCSProcessEnvironment.cpu_only_mode,
        startup_progress=startup_progress,
    )


if __name__ == "__main__":
    sys.exit(main())
