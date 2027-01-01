"""Operate an installed OpenHCS GUI through MCP outside the source checkout."""

from __future__ import annotations

import os
from collections.abc import Sequence

os.environ.setdefault("OPENHCS_CPU_ONLY", "true")

import openhcs  # noqa: E402, F401
from arraypipe.qt.installed_smoke import (  # noqa: E402
    INSTALLED_GUI_SMOKE_TIMING,
    main as _installed_gui_smoke_main,
)


def main(argv: Sequence[str] | None = None) -> int:
    return _installed_gui_smoke_main(
        argv,
        default_app_spec="openhcs.application:OpenHCS",
        default_qt_app_spec="openhcs.pyqt_gui.app:OpenHCSPyQtApp",
        default_app_argv=("--no-gpu",),
    )


if __name__ == "__main__":
    raise SystemExit(main())
