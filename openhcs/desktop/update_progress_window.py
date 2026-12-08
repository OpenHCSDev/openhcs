from __future__ import annotations

import argparse
import json
import queue
import subprocess
import threading
from abc import ABC, abstractmethod
from collections.abc import Callable
from dataclasses import asdict, dataclass
from enum import Enum
from pathlib import Path


class DesktopUpdatePhase(Enum):
    """Closed worker phases projected to the detached progress surface."""

    WAITING_FOR_APPLICATION = "Waiting for OpenHCS to close"
    PREPARING_ENVIRONMENT = "Preparing a replacement environment"
    INSTALLING = "Installing the OpenHCS update"
    VERIFYING = "Verifying the updated environment"
    REFRESHING_DESKTOP = "Refreshing launchers and application icons"
    RESTARTING = "Restarting OpenHCS"


class DesktopUpdateProgressMode(Enum):
    """Tk progress modes used by the detached update lifecycle."""

    ACTIVE = "indeterminate"
    COMPLETE = "determinate"


class DesktopUpdateFailureResponse(ABC):
    """The user's answer to a failed update, sent from the progress UI."""

    @staticmethod
    @abstractmethod
    def recover(
        error_message: str,
        arguments: argparse.Namespace,
        *,
        launch_spec: ResolvedProcessLaunchSpec,
        restart_executable: str | None,
    ) -> None:
        """Carry out this failure recovery answer."""


class ReopenAfterFailedUpdate(DesktopUpdateFailureResponse):
    @staticmethod
    def recover(
        error_message: str,
        arguments: argparse.Namespace,
        *,
        launch_spec: ResolvedProcessLaunchSpec,
        restart_executable: str | None,
    ) -> None:
        restart_error = _restart_saved_session(
            arguments,
            launch_spec=launch_spec,
            restart_executable=restart_executable,
        )
        if restart_error is not None:
            _write_update_error(
                arguments.error_file,
                f"{error_message}\n\n{restart_error}",
            )


class ExitAfterFailedUpdate(DesktopUpdateFailureResponse):
    @staticmethod
    def recover(
        error_message: str,
        arguments: argparse.Namespace,
        *,
        launch_spec: ResolvedProcessLaunchSpec,
        restart_executable: str | None,
    ) -> None:
        del error_message, arguments, launch_spec, restart_executable
        return None


class DesktopUpdateProgressUnavailable(RuntimeError):
    """Raised before mutation when the detached progress surface cannot start."""


class DesktopUpdateProgressEventABC(ABC):
    """One nominal progress event that owns its presentation dispatch."""

    @abstractmethod
    def apply(self, window: DesktopUpdateProgressWindow) -> None:
        """Apply this event to the detached progress window."""


@dataclass(frozen=True, slots=True)
class DesktopUpdatePhaseEvent(DesktopUpdateProgressEventABC):
    """Present one declared update phase."""

    phase: DesktopUpdatePhase

    def apply(self, window: DesktopUpdateProgressWindow) -> None:
        window._present_phase(self.phase)


@dataclass(frozen=True, slots=True)
class DesktopUpdateOutputEvent(DesktopUpdateProgressEventABC):
    """Append one line emitted by the active update command."""

    message: str

    def apply(self, window: DesktopUpdateProgressWindow) -> None:
        window._append_output(self.message)


@dataclass(frozen=True, slots=True)
class DesktopUpdateFailureEvent(DesktopUpdateProgressEventABC):
    """Present one terminal update failure."""

    message: str

    def apply(self, window: DesktopUpdateProgressWindow) -> None:
        window._show_failure(self.message)


@dataclass(frozen=True, slots=True)
class DesktopUpdateCompleteEvent(DesktopUpdateProgressEventABC):
    """Present successful publication and restart."""

    message: str = "OpenHCS updated successfully"

    def apply(self, window: DesktopUpdateProgressWindow) -> None:
        window._show_complete(self.message)


@dataclass(frozen=True, slots=True)
class DesktopUpdateProgressTheme:
    """Environment-independent colours for the update progress window."""

    window_bg: str
    panel_bg: str
    text_primary: str
    text_secondary: str
    text_accent: str
    border_color: str
    button_bg: str
    button_text: str
    error_color: str
    progress_color: str

    def write(self, path: Path) -> None:
        path.write_text(json.dumps(asdict(self), sort_keys=True), encoding="utf-8")

    @classmethod
    def read(cls, path: Path) -> DesktopUpdateProgressTheme:
        payload = json.loads(path.read_text(encoding="utf-8"))
        if not isinstance(payload, dict):
            raise TypeError("Desktop update progress theme must be a JSON object.")
        return cls(**payload)


class DesktopUpdateProgressReporterABC(ABC):
    """Progress operations consumed by the authoritative update worker."""

    @abstractmethod
    def phase(self, phase: DesktopUpdatePhase) -> None:
        """Present one declared update phase."""

    @abstractmethod
    def output(self, message: str) -> None:
        """Present one line emitted by the active update command."""

    @abstractmethod
    def failure(self, message: str) -> type[DesktopUpdateFailureResponse]:
        """Present a failure and return the user's declared recovery action."""

    @abstractmethod
    def complete(self) -> None:
        """Close the progress surface after the replacement is published."""


@dataclass(frozen=True, slots=True)
class ResolvedProcessLaunchSpec:
    """Already-resolved subprocess arguments supplied by the running GUI."""

    creationflags: int
    start_new_session: bool

    def popen_arguments(self) -> dict[str, bool | int]:
        arguments: dict[str, bool | int] = {}
        if self.creationflags:
            arguments["creationflags"] = self.creationflags
        if self.start_new_session:
            arguments["start_new_session"] = True
        return arguments


def _restart(
    executable: str,
    arguments: list[str],
    *,
    session_directory: Path,
    restore_option: str,
    launch_spec: ResolvedProcessLaunchSpec,
) -> str | None:
    command = [
        executable,
        *arguments,
        restore_option,
        str(session_directory),
    ]
    kwargs: dict[str, object] = {
        "close_fds": True,
        "stdin": subprocess.DEVNULL,
        "stdout": subprocess.DEVNULL,
        "stderr": subprocess.DEVNULL,
    }
    kwargs.update(launch_spec.popen_arguments())
    try:
        subprocess.Popen(command, **kwargs)
    except OSError as exc:
        return f"OpenHCS could not reopen after the update: {exc}"
    return None


class DesktopUpdateProgressWindow(DesktopUpdateProgressReporterABC):
    """Branded Tk progress UI owned by the detached, external worker process."""

    _VISIBLE_LOG_LINE_LIMIT = 500

    @classmethod
    def create(
        cls,
        *,
        theme_document: Path,
        brand_document: Path,
    ) -> DesktopUpdateProgressWindow:
        try:
            return cls(
                theme=DesktopUpdateProgressTheme.read(theme_document),
                brand_document=brand_document,
            )
        except Exception as exc:
            raise DesktopUpdateProgressUnavailable(
                "OpenHCS could not open the detached update progress window. "
                "The environment was not modified. Reopen OpenHCS to recover "
                "the saved session and view details."
            ) from exc

    def __init__(
        self,
        *,
        theme: DesktopUpdateProgressTheme,
        brand_document: Path,
    ) -> None:
        import tkinter as tk
        from tkinter import ttk

        self._tk = tk
        self._events: queue.Queue[DesktopUpdateProgressEventABC] = queue.Queue()
        self._actions: queue.Queue[type[DesktopUpdateFailureResponse]] = queue.Queue()
        self._theme = theme
        self._completed = False
        self._failed = False
        self._root = tk.Tk()
        self._root.title("Updating OpenHCS")
        self._root.configure(background=theme.window_bg)
        self._root.geometry("720x460")
        self._root.minsize(600, 360)

        self._brand_image = tk.PhotoImage(file=str(brand_document))
        display_scale = max(
            1,
            max(self._brand_image.width(), self._brand_image.height()) // 64,
        )
        self._display_brand_image = self._brand_image.subsample(
            display_scale,
            display_scale,
        )
        self._root.iconphoto(True, self._brand_image)

        style = ttk.Style(self._root)
        style.theme_use("clam")
        style.configure(
            "OpenHCS.Horizontal.TProgressbar",
            background=theme.progress_color,
            troughcolor=theme.panel_bg,
            bordercolor=theme.border_color,
            lightcolor=theme.progress_color,
            darkcolor=theme.progress_color,
        )
        style.configure(
            "OpenHCS.TButton",
            background=theme.button_bg,
            foreground=theme.button_text,
            bordercolor=theme.border_color,
            padding=(14, 7),
        )
        style.map(
            "OpenHCS.TButton",
            background=[("active", theme.text_accent)],
            foreground=[("active", theme.window_bg)],
        )

        content = tk.Frame(self._root, background=theme.window_bg, padx=24, pady=22)
        content.grid(row=0, column=0, sticky="nsew")
        self._root.rowconfigure(0, weight=1)
        self._root.columnconfigure(0, weight=1)
        content.columnconfigure(1, weight=1)
        content.rowconfigure(3, weight=1)

        logo = tk.Label(
            content,
            image=self._display_brand_image,
            background=theme.window_bg,
        )
        logo.grid(row=0, column=0, rowspan=2, padx=(0, 16), sticky="nw")
        heading = tk.Label(
            content,
            text="OpenHCS Update",
            background=theme.window_bg,
            foreground=theme.text_accent,
            font=("TkDefaultFont", 17, "bold"),
            anchor="w",
        )
        heading.grid(row=0, column=1, sticky="ew")
        self._phase_label = tk.Label(
            content,
            text=DesktopUpdatePhase.WAITING_FOR_APPLICATION.value,
            background=theme.window_bg,
            foreground=theme.text_primary,
            font=("TkDefaultFont", 11),
            anchor="w",
        )
        self._phase_label.grid(row=1, column=1, pady=(4, 14), sticky="ew")

        self._progress_bar = ttk.Progressbar(
            content,
            mode=DesktopUpdateProgressMode.ACTIVE.value,
            style="OpenHCS.Horizontal.TProgressbar",
        )
        self._progress_bar.grid(
            row=2,
            column=0,
            columnspan=2,
            pady=(0, 14),
            sticky="ew",
        )
        self._progress_bar.start(12)

        output_frame = tk.Frame(
            content,
            background=theme.panel_bg,
            highlightbackground=theme.border_color,
            highlightthickness=1,
        )
        output_frame.grid(row=3, column=0, columnspan=2, sticky="nsew")
        output_frame.rowconfigure(0, weight=1)
        output_frame.columnconfigure(0, weight=1)
        self._output = tk.Text(
            output_frame,
            background=theme.panel_bg,
            foreground=theme.text_secondary,
            insertbackground=theme.text_primary,
            borderwidth=0,
            padx=10,
            pady=8,
            wrap="word",
            state="disabled",
        )
        self._output.grid(row=0, column=0, sticky="nsew")
        scrollbar = ttk.Scrollbar(
            output_frame,
            orient="vertical",
            command=self._output.yview,
        )
        scrollbar.grid(row=0, column=1, sticky="ns")
        self._output.configure(yscrollcommand=scrollbar.set)

        footer = tk.Frame(content, background=theme.window_bg)
        footer.grid(row=4, column=0, columnspan=2, pady=(14, 0), sticky="ew")
        footer.columnconfigure(0, weight=1)
        self._status_label = tk.Label(
            footer,
            text="The installation log will appear here.",
            background=theme.window_bg,
            foreground=theme.text_secondary,
            anchor="w",
        )
        self._status_label.grid(row=0, column=0, sticky="ew")
        button_frame = tk.Frame(footer, background=theme.window_bg)
        button_frame.grid(row=0, column=1, sticky="e")
        self._reopen_button = ttk.Button(
            button_frame,
            text="Reopen OpenHCS",
            style="OpenHCS.TButton",
            command=lambda: self._finish_with(ReopenAfterFailedUpdate),
        )
        self._exit_button = ttk.Button(
            button_frame,
            text="Exit",
            style="OpenHCS.TButton",
            command=lambda: self._finish_with(ExitAfterFailedUpdate),
        )
        self._root.protocol("WM_DELETE_WINDOW", self._on_close)

    def phase(self, phase: DesktopUpdatePhase) -> None:
        self._events.put(DesktopUpdatePhaseEvent(phase))

    def output(self, message: str) -> None:
        self._events.put(DesktopUpdateOutputEvent(message))

    def failure(self, message: str) -> type[DesktopUpdateFailureResponse]:
        self._events.put(DesktopUpdateFailureEvent(message))
        return self._actions.get()

    def complete(self) -> None:
        self._events.put(DesktopUpdateCompleteEvent())

    def run(self, operation: Callable[[], int]) -> int:
        """Run orchestration off the Tk main thread and return its exit code."""

        results: queue.Queue[int] = queue.Queue(maxsize=1)

        def execute() -> None:
            results.put(operation())

        worker = threading.Thread(
            target=execute,
            name="openhcs-desktop-update",
            daemon=True,
        )
        worker.start()
        self._root.after(40, self._poll_events)
        self._root.mainloop()
        if worker.is_alive():
            self._actions.put(ExitAfterFailedUpdate)
        worker.join(timeout=5)
        if worker.is_alive() or results.empty():
            return 1
        return results.get_nowait()

    def _append_output(self, message: str) -> None:
        self._output.configure(state="normal")
        self._output.insert("end", f"{message}\n")
        line_count = int(self._output.index("end-1c").split(".", maxsplit=1)[0])
        if line_count > self._VISIBLE_LOG_LINE_LIMIT:
            excess = line_count - self._VISIBLE_LOG_LINE_LIMIT
            self._output.delete("1.0", f"{excess + 1}.0")
        self._output.see("end")
        self._output.configure(state="disabled")

    def _show_failure(self, message: str) -> None:
        self._failed = True
        self._progress_bar.stop()
        self._phase_label.configure(
            text="Update failed",
            foreground=self._theme.error_color,
        )
        self._status_label.configure(
            text="Recovery files were preserved. Reopen OpenHCS to view details.",
            foreground=self._theme.error_color,
        )
        self._append_output(message)
        self._reopen_button.grid(row=0, column=0, padx=(0, 8))
        self._exit_button.grid(row=0, column=1)

    def _present_phase(self, phase: DesktopUpdatePhase) -> None:
        self._phase_label.configure(
            text=phase.value,
            foreground=self._theme.text_primary,
        )
        self._status_label.configure(
            text="Update in progress",
            foreground=self._theme.text_secondary,
        )

    def _show_complete(self, message: str) -> None:
        self._completed = True
        self._progress_bar.stop()
        self._progress_bar.configure(
            mode=DesktopUpdateProgressMode.COMPLETE.value,
            value=100,
        )
        self._phase_label.configure(
            text=message,
            foreground=self._theme.text_accent,
        )
        self._status_label.configure(text="OpenHCS is reopening.")
        self._root.after(700, self._root.destroy)

    def _poll_events(self) -> None:
        while True:
            try:
                event = self._events.get_nowait()
            except queue.Empty:
                break
            event.apply(self)
        self._root.after(40, self._poll_events)

    def _finish_with(self, action: type[DesktopUpdateFailureResponse]) -> None:
        self._actions.put(action)
        self._root.destroy()

    def _on_close(self) -> None:
        if self._failed:
            self._finish_with(ExitAfterFailedUpdate)
        elif self._completed:
            self._root.destroy()
        else:
            self._root.iconify()


def _write_update_error(path: Path, message: str) -> None:
    path.write_text(message, encoding="utf-8")


def _restart_saved_session(
    arguments: argparse.Namespace,
    *,
    launch_spec: ResolvedProcessLaunchSpec,
    restart_executable: str | None = None,
) -> str | None:
    return _restart(
        (
            arguments.restart_executable
            if restart_executable is None
            else restart_executable
        ),
        arguments.restart_argument,
        session_directory=arguments.session_directory,
        restore_option=arguments.restore_option,
        launch_spec=launch_spec,
    )
