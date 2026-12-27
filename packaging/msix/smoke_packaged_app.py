"""Packaged MSIX runtime smoke probe executed inside Invoke-CommandInDesktopPackage."""

from __future__ import annotations

import faulthandler
import importlib
from importlib.metadata import entry_points
import os
from pathlib import Path
import sys
import tempfile
import time
import traceback


def main() -> int:
    result_path = Path(sys.argv[1])
    progress_path = Path(sys.argv[2])
    stacks_path = Path(sys.argv[3])
    os.environ["QT_QPA_PLATFORM"] = "offscreen"

    with (
        stacks_path.open("w", encoding="utf-8") as stacks_handle,
        progress_path.open("w", encoding="utf-8", buffering=1) as log_handle,
    ):
        faulthandler.dump_traceback_later(480, file=stacks_handle)
        started = time.perf_counter()
        try:
            for mod_name in (
                "numpy",
                "scipy",
                "pandas",
                "skimage",
                "PySide6.QtWidgets",
                "openhcs",
                "openhcs.pyqt_gui.main",
                "openhcs.mcp.entrypoints",
            ):
                importlib.import_module(mod_name)
                log_handle.write(
                    f"{time.perf_counter() - started:7.1f}s imported {mod_name}\n"
                )

            for group, ep_name in (
                ("console_scripts", "openhcs"),
                ("gui_scripts", "openhcs-gui"),
                ("console_scripts", "openhcs-mcp"),
            ):
                (ep,) = entry_points(group=group, name=ep_name)
                ep.load()
                log_handle.write(
                    f"{time.perf_counter() - started:7.1f}s loaded entrypoint {group}:{ep_name}\n"
                )

            import openhcs
            from polystore.bioformats_java import BioFormatsJavaContext

            report = f"imports ok {openhcs.__version__} {sys.executable}"
            fake_plane = (
                Path(tempfile.mkdtemp()) / "plane&sizeX=64&sizeY=48.fake"
            )
            fake_plane.touch()
            with BioFormatsJavaContext.instance().open_reader(fake_plane) as reader:
                plane = reader.read_plane(series_index=0, plane_index=0)
            log_handle.write(
                f"{time.perf_counter() - started:7.1f}s read a Bio-Formats plane\n"
            )
            report += f"\nbioformats ok {plane.shape} {plane.dtype}"
        except BaseException:
            report = traceback.format_exc()
        finally:
            faulthandler.cancel_dump_traceback_later()

    partial_path = Path(f"{result_path}.partial")
    partial_path.write_text(report, encoding="utf-8")
    os.replace(partial_path, result_path)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
