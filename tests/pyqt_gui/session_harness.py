"""Headless Qt dialog recorder and widget cleanup helpers for GUI journeys."""

from __future__ import annotations

import asyncio
import inspect
from dataclasses import dataclass, field

from pyqt_reactive.theming import ColorScheme


@dataclass
class HeadlessGuiServices:
    """Headless service adapter recording dialogs during offscreen Qt journeys."""

    errors: list[str] = field(default_factory=list)
    directory_choices: list[str] = field(default_factory=list)
    main_window: object | None = None
    global_config: object | None = None
    file_manager: object | None = None

    def get_file_manager(self):
        return self.file_manager

    def get_current_color_scheme(self) -> ColorScheme:
        return ColorScheme()

    def show_error_dialog(self, message: str) -> None:
        self.errors.append(message)

    def show_cached_directory_dialog(self, **_kwargs) -> list[str]:
        return list(self.directory_choices)

    def set_global_config(self, config) -> None:
        self.global_config = config

    def execute_async_operation(self, async_func, *args, **kwargs) -> None:
        """Run widget-started work to completion on the calling thread."""
        result = async_func(*args, **kwargs)
        if inspect.iscoroutine(result):
            asyncio.run(result)


def release_widgets(app, *widgets) -> None:
    """Delete widgets and process their deferred deletion before returning."""
    import shiboken6
    from PySide6.QtCore import QCoreApplication, QEvent

    app.processEvents()
    for widget in widgets:
        if shiboken6.isValid(widget):
            widget.setParent(None)
            widget.deleteLater()
    for widget in widgets:
        if shiboken6.isValid(widget):
            QCoreApplication.sendPostedEvents(
                widget, QEvent.Type.DeferredDelete.value
            )
    QCoreApplication.sendPostedEvents(None, QEvent.Type.DeferredDelete.value)
    app.processEvents()
