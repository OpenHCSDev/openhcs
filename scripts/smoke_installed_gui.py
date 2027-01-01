"""Operate an installed OpenHCS GUI through MCP outside the source checkout."""

from __future__ import annotations

import argparse
import faulthandler
import json
import os
import tempfile
from collections.abc import Sequence
from pathlib import Path
from types import SimpleNamespace

INSTALLED_GUI_SMOKE_TIMING = SimpleNamespace(
    operation_timeout_seconds=600.0,
    process_exit_grace_seconds=30.0,
    subprocess_timeout_seconds=630.0,
)


def main(argv: Sequence[str] | None = None) -> int:
    faulthandler.enable()
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--forbid-import-root",
        type=Path,
        required=True,
        help="Source checkout that must not own the imported openhcs package.",
    )
    parser.add_argument(
        "--evidence-directory",
        type=Path,
        required=True,
        help="Directory that receives validated native GUI screenshot evidence.",
    )
    parser.add_argument(
        "--timeout-seconds",
        type=float,
        default=INSTALLED_GUI_SMOKE_TIMING.operation_timeout_seconds,
        help="Maximum time for painted GUI readiness and live MCP operation.",
    )
    args = parser.parse_args(argv)
    os.environ["OPENHCS_CPU_ONLY"] = "true"
    from arraypipe.qt.installed_smoke import run_installed_gui_smoke

    original_working_directory = Path.cwd()
    evidence_directory = args.evidence_directory.resolve()
    with tempfile.TemporaryDirectory(prefix="openhcs-installed-gui-") as directory:
        working_directory = Path(directory).resolve()
        os.chdir(working_directory)
        try:
            result = run_installed_gui_smoke(
                qt_app_spec="openhcs.pyqt_gui.app:OpenHCSPyQtApp",
                evidence_directory=evidence_directory,
                forbidden_root=args.forbid_import_root,
                timeout_seconds=args.timeout_seconds,
                app_argv=("--no-gpu",),
            )
            payload = {
                **result.payload(working_directory=working_directory),
                "openhcs_version": result.application_version,
            }
        finally:
            os.chdir(original_working_directory)
    print(json.dumps(payload, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
