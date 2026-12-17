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

    label: str
    tooltip: str

    def __new__(cls, value: str, label: str, tooltip: str) -> "OpenHCSSystemMonitorAction":
        member = str.__new__(cls, value)
        member._value_ = value
        member.label = label
        member.tooltip = tooltip
        return member

    TEST_PLATE = ("test_plate", "Test Plate", "Generate synthetic test plate")


