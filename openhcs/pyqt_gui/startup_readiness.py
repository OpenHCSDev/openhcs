"""PyQt GUI main-window startup readiness state machine."""

from __future__ import annotations

import logging
from collections.abc import Callable

from PySide6 import QtCore


logger = logging.getLogger(__name__)


class StartupReadinessState:
    """One state of the main-window readiness boundary; each owns its transitions.

    The base answers every event by staying put.
    """

    @staticmethod
    def deferred_initialization_complete(readiness: MainWindowStartupReadiness) -> None:
        return None

    @staticmethod
    def painted(readiness: MainWindowStartupReadiness) -> None:
        return None

    @staticmethod
    def report_painted_ready(readiness: MainWindowStartupReadiness) -> None:
        return None

    @staticmethod
    def fail(readiness: MainWindowStartupReadiness, error: BaseException) -> None:
        readiness._finish()
        readiness._report_failure(error)


class WaitingForDeferredInitialization(StartupReadinessState):
    @staticmethod
    def deferred_initialization_complete(readiness: MainWindowStartupReadiness) -> None:
        readiness._state = WaitingForInitializedPaint
        readiness._main_window.update()


class WaitingForInitializedPaint(StartupReadinessState):
    @staticmethod
    def painted(readiness: MainWindowStartupReadiness) -> None:
        readiness._state = PaintCompletionQueued
        QtCore.QTimer.singleShot(0, readiness._report_painted_ready)


class PaintCompletionQueued(StartupReadinessState):
    @staticmethod
    def report_painted_ready(readiness: MainWindowStartupReadiness) -> None:
        readiness._finish()
        logger.info("OpenHCS main window painted and ready")
        readiness._report_ready()


class StartupReadinessFinished(StartupReadinessState):
    @staticmethod
    def fail(readiness: MainWindowStartupReadiness, error: BaseException) -> None:
        return None


class MainWindowStartupReadiness(QtCore.QObject):
    """Report readiness only after initialized main-window content is painted."""

    def __init__(
        self,
        main_window,
        *,
        on_ready: Callable[[], None] | None,
        on_failure: Callable[[BaseException], None] | None,
    ) -> None:
        super().__init__(main_window)
        self._main_window = main_window
        self._on_ready = on_ready
        self._on_failure = on_failure
        self._state: type[StartupReadinessState] = WaitingForDeferredInitialization
        main_window.installEventFilter(self)

    def deferred_initialization_complete(self) -> None:
        """Arm readiness for the first paint containing deferred UI state."""
        self._state.deferred_initialization_complete(self)

    def fail(self, error: BaseException) -> None:
        """Terminate the readiness boundary with its originating failure."""
        self._state.fail(self, error)

    def eventFilter(self, watched, event) -> bool:  # noqa: N802
        if watched is self._main_window and event.type() == QtCore.QEvent.Type.Close:
            self._finish()
            return super().eventFilter(watched, event)
        if watched is self._main_window and event.type() == QtCore.QEvent.Type.Paint:
            self._state.painted(self)
        return super().eventFilter(watched, event)

    def _report_painted_ready(self) -> None:
        self._state.report_painted_ready(self)

    def _report_failure(self, error: BaseException) -> None:
        if self._on_failure is not None:
            self._on_failure(error)

    def _report_ready(self) -> None:
        if self._on_ready is None:
            return
        try:
            self._on_ready()
        except Exception as error:
            if self._on_failure is None:
                raise
            self._on_failure(error)

    def _finish(self) -> None:
        self._state = StartupReadinessFinished
        self._main_window.removeEventFilter(self)
        self.setParent(None)
