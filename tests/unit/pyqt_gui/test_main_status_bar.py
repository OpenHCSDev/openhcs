from __future__ import annotations

import gc
from types import SimpleNamespace
from weakref import ref

from objectstate.object_state import ObjectStateRegistry
from PySide6.QtCore import QCoreApplication, QEvent, Signal
from PySide6.QtWidgets import QApplication, QMainWindow
from formbridge.services.zmq_server_scan_service import EndpointObservationSnapshot
from pyqt_reactive.theming import ColorScheme
from zmqruntime.messages import PongResponse, ServerRole

from openhcs.pyqt_gui.main import OpenHCSMainWindow
from openhcs.pyqt_gui.services.main_window_workflows import MainWindowEmbeddedWidgets


class _MainWindowStatusBarHarness(QMainWindow):
    status_message = Signal(str)

    def _on_object_state_unregistered(self, _scope_id, _state) -> None:
        pass


class _MainWindowLifecycleHarness(_MainWindowStatusBarHarness):
    _close_object_state_subscriptions = (
        OpenHCSMainWindow._close_object_state_subscriptions
    )

    def closeEvent(self, event) -> None:
        OpenHCSMainWindow.closeEvent(self, event)


def _configure_status_bar_harness(window) -> None:
    window.service_adapter = SimpleNamespace(get_current_color_scheme=ColorScheme)
    window.session = SimpleNamespace(require_definition_mutation_allowed=lambda: None)
    window.button_refreshes = []
    for name in ("plate_manager_widget", "pipeline_editor_widget"):
        setattr(
            window,
            name,
            SimpleNamespace(
                update_button_states=lambda name=name: window.button_refreshes.append(
                    name
                )
            ),
        )
    window.embedded_widgets = MainWindowEmbeddedWidgets()
    window.floating_windows = {}
    window.ui_bridge_lifecycle = SimpleNamespace(close=lambda: None)
    OpenHCSMainWindow.setup_status_bar(window)


def test_status_messages_remain_in_permanent_right_lane(monkeypatch, tmp_path) -> None:
    monkeypatch.setenv("QT_QPA_PLATFORM", "offscreen")
    monkeypatch.setenv("XDG_CACHE_HOME", str(tmp_path / "cache"))
    monkeypatch.setenv("XDG_DATA_HOME", str(tmp_path / "data"))
    monkeypatch.setenv("XDG_CONFIG_HOME", str(tmp_path / "config"))
    monkeypatch.setenv("MPLCONFIGDIR", str(tmp_path / "mpl"))

    app = QApplication.instance() or QApplication([])
    window = _MainWindowStatusBarHarness()
    _configure_status_bar_harness(window)
    window.resize(1024, 600)
    window.show()
    app.processEvents()

    try:
        message = "Imported pipeline successfully"
        window.status_message.emit(message)
        app.processEvents()

        assert window.statusBar().currentMessage() == ""
        assert window._status_message_label.text() == message
        assert window.bottom_control_panel.isVisible()
        assert (
            window.bottom_control_panel.geometry().right()
            < window._status_message_label.geometry().left()
        )
    finally:
        window.time_travel_widget.close()
        window.close()
        app.processEvents()


def test_endpoint_and_application_status_have_one_visual_owner(
    monkeypatch,
    tmp_path,
) -> None:
    monkeypatch.setenv("QT_QPA_PLATFORM", "offscreen")
    monkeypatch.setenv("XDG_CACHE_HOME", str(tmp_path / "cache"))
    monkeypatch.setenv("XDG_DATA_HOME", str(tmp_path / "data"))
    monkeypatch.setenv("XDG_CONFIG_HOME", str(tmp_path / "config"))
    monkeypatch.setenv("MPLCONFIGDIR", str(tmp_path / "mpl"))

    app = QApplication.instance() or QApplication([])
    window = _MainWindowStatusBarHarness()
    _configure_status_bar_harness(window)
    window.runtime_context = SimpleNamespace(
        ui_config=SimpleNamespace(zmq=SimpleNamespace(default_port=7777))
    )
    window.resize(1024, 600)
    window.show()
    app.processEvents()

    try:
        application_message = "Imported pipeline successfully"
        window.status_message.emit(application_message)
        OpenHCSMainWindow._apply_zmq_endpoint_snapshot(
            window,
            EndpointObservationSnapshot.from_responses(
                (
                    PongResponse(
                        port=7777,
                        control_port=8777,
                        ready=True,
                        server="ExecutionServer",
                        server_role=ServerRole.EXECUTION,
                    ),
                )
            ),
        )
        app.processEvents()

        assert window._status_message_label.text() == application_message
        assert window._zmq_status_indicator._label.text() == "ZMQ: Connected"
        assert window.button_refreshes == ["plate_manager_widget", "pipeline_editor_widget"]
        assert (
            window._zmq_status_indicator.toolTip()
            == "Execution endpoint 7777: Connected"
        )
    finally:
        window.time_travel_widget.close()
        window.close()
        app.processEvents()


def test_reopened_main_window_has_one_live_status_subscription(
    monkeypatch,
    tmp_path,
) -> None:
    monkeypatch.setenv("QT_QPA_PLATFORM", "offscreen")
    monkeypatch.setenv("XDG_CACHE_HOME", str(tmp_path / "cache"))
    monkeypatch.setattr("PySide6.QtCore.QTimer.singleShot", lambda *_args: None)
    app = QApplication.instance() or QApplication([])

    def build_window() -> _MainWindowLifecycleHarness:
        window = _MainWindowLifecycleHarness()
        _configure_status_bar_harness(window)
        OpenHCSMainWindow._connect_object_state_lifecycle(window)
        window.dock_layout_store = SimpleNamespace(save=lambda _window: None)
        window.shortcut_lifecycle = SimpleNamespace(close=lambda: None)
        window.lifecycle_workflow = SimpleNamespace(close=lambda: None)
        return window

    saved_history = list(ObjectStateRegistry._on_history_changed_callbacks)
    saved_time_travel = list(ObjectStateRegistry._on_time_travel_complete_callbacks)
    saved_unregister = list(ObjectStateRegistry._on_unregister_callbacks)
    ObjectStateRegistry._on_history_changed_callbacks[:] = []
    ObjectStateRegistry._on_time_travel_complete_callbacks[:] = []
    ObjectStateRegistry._on_unregister_callbacks[:] = []
    try:
        first = build_window()
        first_widget = first.time_travel_widget
        first_ref = ref(first)
        first_widget_ref = ref(first_widget)
        assert len(ObjectStateRegistry._on_history_changed_callbacks) == 1
        assert len(ObjectStateRegistry._on_time_travel_complete_callbacks) == 1
        assert len(ObjectStateRegistry._on_unregister_callbacks) == 1

        first.show()
        app.processEvents()
        first.close()
        app.processEvents()
        assert ObjectStateRegistry._on_history_changed_callbacks == []
        assert ObjectStateRegistry._on_time_travel_complete_callbacks == []
        assert ObjectStateRegistry._on_unregister_callbacks == []

        second = build_window()
        assert [
            callback.__self__
            for callback in ObjectStateRegistry._on_history_changed_callbacks
        ] == [second.time_travel_widget]
        assert [
            callback.__self__
            for callback in ObjectStateRegistry._on_time_travel_complete_callbacks
        ] == [second.time_travel_navigator]
        assert [
            callback.__self__ for callback in ObjectStateRegistry._on_unregister_callbacks
        ] == [second]

        second.close()
        first.deleteLater()
        second.deleteLater()
        del first_widget
        del first
        del second
        QCoreApplication.sendPostedEvents(None, QEvent.Type.DeferredDelete)
        app.processEvents()
        gc.collect()
        assert first_ref() is None
        assert first_widget_ref() is None
    finally:
        ObjectStateRegistry._on_history_changed_callbacks[:] = saved_history
        ObjectStateRegistry._on_time_travel_complete_callbacks[:] = saved_time_travel
        ObjectStateRegistry._on_unregister_callbacks[:] = saved_unregister
