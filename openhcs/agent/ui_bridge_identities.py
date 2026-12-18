"""OpenHCS-specific UI bridge identities (microscopy windows)."""

from __future__ import annotations

from enum import StrEnum

from arraypipe.authoring.ui_identities import (
    AboutApplicationWindowIdentity,
    DatasetBrowserWindowIdentity,
)


class ImageBrowserWindowIdentity(DatasetBrowserWindowIdentity):
    value = "image_browser"
    title = "Image Browser"


class AboutOpenHCSWindowIdentity(AboutApplicationWindowIdentity):
    value = "about_openhcs"
    title = "About OpenHCS"


class OpenHCSSystemMonitorAction(StrEnum):
    """OpenHCS-owned System Monitor actions layered onto the generic monitor bar."""

    TEST_PLATE = "test_plate"

    @property
    def label(self) -> str:
        return "Test Plate"

    @property
    def tooltip(self) -> str:
        return "Generate synthetic test plate"


