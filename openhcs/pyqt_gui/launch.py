#!/usr/bin/env python3
"""OpenHCS PySide6 GUI Launcher."""

from __future__ import annotations

import argparse
import logging
from pathlib import Path
import sys

from openhcs.desktop.update import UPDATE_SESSION_ARGUMENT, DesktopRestartSession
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


def _add_openhcs_arguments(parser: argparse.ArgumentParser) -> None:
    parser.add_argument(
        UPDATE_SESSION_ARGUMENT,
        type=Path,
        help=argparse.SUPPRESS,
    )


def parse_arguments() -> argparse.Namespace:
    """Parse OpenHCS PySide6 GUI command-line arguments."""
    return build_gui_argument_parser(
        description="OpenHCS PySide6 GUI - High-Content Screening Platform",
        version_text=f"OpenHCS PySide6 GUI {OPENHCS_VERSION}",
        extra_arguments=_add_openhcs_arguments,
    ).parse_args()


def _restore_desktop_update_session(app, args: argparse.Namespace) -> None:
    restore_update_session = args.restore_update_session
    session = (
        DesktopRestartSession(restore_update_session)
        if restore_update_session is not None
        else DesktopRestartSession.pending()
    )
    if not session.directory.exists():
        return
    dialogs = app.main_window.service_adapter
    try:
        consumed_session = session.consume()
    except Exception as error:  # noqa: BLE001 - Qt presentation boundary
        logging.exception("Failed to restore the saved update session")
        session.present_restore_failure(dialogs, error)
        return
    try:
        restore_outcome = consumed_session.restore(app.main_window)
    except Exception as error:  # noqa: BLE001 - UI recovery boundary
        logging.exception("Failed to restore the saved update session")
        consumed_session.present_restore_failure(dialogs, error)
    else:
        restore_outcome.present(dialogs)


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
        extra_arguments=_add_openhcs_arguments,
        optional_deps=OPENHCS_OPTIONAL_GUI_DEPS,
        enable_cpu_only_mode=OpenHCSProcessEnvironment.enable_cpu_only_mode,
        cpu_only_mode=OpenHCSProcessEnvironment.cpu_only_mode,
        on_main_window_ready=_restore_desktop_update_session,
        startup_progress=startup_progress,
    )


if __name__ == "__main__":
    sys.exit(main())
