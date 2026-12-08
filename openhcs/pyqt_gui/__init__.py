"""OpenHCS PyQt desktop application."""

import logging
import sys

def apply_early_silent_log_level() -> None:
    """Disable logging before heavy imports when ``--log-level SILENT`` is passed."""
    if "--log-level" in sys.argv:
        log_level_idx = sys.argv.index("--log-level")
        if log_level_idx + 1 < len(sys.argv) and sys.argv[log_level_idx + 1] == "SILENT":
            logging.disable(logging.CRITICAL)
            root_logger = logging.getLogger()
            root_logger.setLevel(logging.CRITICAL + 1)


# CRITICAL: Check for SILENT mode BEFORE any OpenHCS imports
# This must be at MODULE LEVEL to run before main.py is imported
apply_early_silent_log_level()

from python_introspect import lazy_exports  # noqa: E402

__all__ = lazy_exports(
    globals(),
    {
        "openhcs.pyqt_gui.main": ("OpenHCSMainWindow",),
        "openhcs.pyqt_gui.app": ("OpenHCSPyQtApp",),
    },
)
