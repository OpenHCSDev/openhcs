"""OpenHCS-specific UI bridge identities (microscopy windows)."""

from __future__ import annotations

from formbridge.bridge.identities import UiStableWindowIdentityDeclaration


class ImageBrowserWindowIdentity(UiStableWindowIdentityDeclaration):
    value = "image_browser"
    title = "Image Browser"


class AboutOpenHCSWindowIdentity(UiStableWindowIdentityDeclaration):
    value = "about_openhcs"
    title = "About OpenHCS"
