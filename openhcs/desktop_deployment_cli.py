"""Command-line entry point for the installer-managed OpenHCS desktop deployment."""

from __future__ import annotations

import openhcs  # noqa: F401
from arraypipe.desktop.deployment import main

if __name__ == "__main__":
    raise SystemExit(main())
