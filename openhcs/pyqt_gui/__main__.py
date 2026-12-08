#!/usr/bin/env python3
"""
OpenHCS PySide6 GUI - Module Entry Point

Allows running the PySide6 GUI directly with:
    python -m openhcs.pyqt_gui

This is a convenience wrapper around the launch script.
"""

import sys

from openhcs.gui_startup import main as startup_main
from openhcs.pyqt_gui import apply_early_silent_log_level

apply_early_silent_log_level()


def main():
    """Main entry point with graceful error handling for missing GUI dependencies."""

    return startup_main()


if __name__ == "__main__":
    sys.exit(main())
