"""OpenHCS's registered UI bridge identities: its windows, widgets, documents and surfaces."""

from __future__ import annotations

from formbridge.bridge.identities import (
    UiStableWidgetIdentityDeclaration,
    UiStableWindowIdentityDeclaration,
)


class MainWindowWidgetIdentity(UiStableWidgetIdentityDeclaration):
    value = "main_window"
    title = "OpenHCS"


class ImageBrowserWindowIdentity(UiStableWindowIdentityDeclaration):
    value = "image_browser"
    title = "Image Browser"


class GlobalConfigWindowIdentity(UiStableWindowIdentityDeclaration):
    value = "global_config"
    title = "Configure OpenHCS"
    manager_scope_alias = ""


class AboutOpenHCSWindowIdentity(UiStableWindowIdentityDeclaration):
    value = "about_openhcs"
    title = "About OpenHCS"
