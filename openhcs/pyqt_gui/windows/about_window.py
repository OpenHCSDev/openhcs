"""Native About window for the OpenHCS desktop application."""

from __future__ import annotations

from PySide6.QtCore import QSize
from PySide6.QtGui import QPixmap

from arraypipe.qt.windows.about_window import AboutApplicationWindow

from openhcs.agent.ui_bridge_identities import AboutOpenHCSWindowIdentity
from openhcs.pyqt_gui.branding import openhcs_brand_pixmap
from openhcs.resources.brand import BrandAsset


class AboutOpenHCSWindow(AboutApplicationWindow):
    """Present OpenHCS-owned identity, links, and runtime version details."""

    object_name_prefix = "about_openhcs"

    def resolve_window_title(self) -> str:
        return AboutOpenHCSWindowIdentity.require_title()

    def brand_pixmap(self, size: QSize) -> QPixmap | None:
        return openhcs_brand_pixmap(BrandAsset.MARK, size)

    def application_description(self) -> str:
        return (
            "Open High-Content Screening\n"
            "Composable image-analysis pipelines for microscopy experiments."
        )

    def application_links_html(self) -> str:
        return (
            '<a href="https://openhcs.readthedocs.io/">Documentation</a>'
            " &nbsp;·&nbsp; "
            '<a href="https://github.com/OpenHCSDev/OpenHCS">Source code</a>'
            " &nbsp;·&nbsp; "
            '<a href="https://github.com/OpenHCSDev/OpenHCS/issues">Report an issue</a>'
        )

    def license_line(self) -> str:
        return "MIT License · Copyright © 2026 Tristan Simas"
