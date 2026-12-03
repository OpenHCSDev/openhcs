from __future__ import annotations

from dataclasses import dataclass

import pytest
from PySide6.QtWidgets import QDialog, QMessageBox

from objectstate import (
    ObjectState,
    ObjectStateRegistry,
)
from openhcs.core.config.pipeline_config import GlobalPipelineConfig
from pyqt_reactive.windows.config_window import (
    ConfigSaveParticipant,
    ConfigWindowTabSpec,
)

from openhcs.pyqt_gui.windows.config_window import OpenHCSConfigWindow


@dataclass(frozen=True)
class _FirstConfig:
    value: int = 1


@dataclass(frozen=True)
class _SecondConfig:
    value: int = 1


@pytest.fixture(autouse=True)
def _clear_object_state_registry():
    ObjectStateRegistry.clear()
    yield
    ObjectStateRegistry.clear()


@pytest.fixture
def suppress_save_dialog(monkeypatch):
    messages: list[str] = []
    monkeypatch.setattr(
        QMessageBox,
        "critical",
        lambda _parent, _title, message: messages.append(message),
    )
    return messages


def _dispose_window(window: OpenHCSConfigWindow, qapp) -> None:
    window.before_managed_close()
    window.deleteLater()
    qapp.processEvents()


def test_save_guard_rejection_has_no_transaction_side_effects(
    qapp,
    suppress_save_dialog,
) -> None:
    state = ObjectState(_FirstConfig(), scope_id="guard")
    ObjectStateRegistry.register(state, _skip_snapshot=True)
    effects: list[tuple[str, object]] = []

    def reject_mutation() -> None:
        raise RuntimeError("mutation rejected")

    window = OpenHCSConfigWindow(
        tabs=(
            ConfigWindowTabSpec(
                state=state,
                save_participant=ConfigSaveParticipant(
                    apply=lambda value: effects.append(("apply", value)),
                    rollback=lambda value: effects.append(("rollback", value)),
                ),
                before_mutation=reject_mutation,
            ),
        ),
        scope_id="guard",
    )

    try:
        state.update_parameter("value", 2)
        qapp.processEvents()
        token_before = ObjectStateRegistry.get_token()
        saved_before = state.saved_object
        parameters_before = dict(state.parameters)
        dirty_before = state.is_raw_dirty

        window.save_config(close_window=False)

        assert ObjectStateRegistry.get_token() == token_before
        assert state.saved_object is saved_before
        assert state.parameters == parameters_before
        assert state.is_raw_dirty is dirty_before
        assert effects == []
        assert suppress_save_dialog == [
            "Failed to save configuration:\nmutation rejected"
        ]
    finally:
        _dispose_window(window, qapp)


def test_failure_after_first_mark_saved_restores_every_state_exactly(
    qapp,
    monkeypatch,
    suppress_save_dialog,
) -> None:
    first_saved = _FirstConfig()
    second_saved = _SecondConfig()
    first_state = ObjectState(first_saved, scope_id="first")
    second_state = ObjectState(second_saved, scope_id="second")
    ObjectStateRegistry.register(first_state, _skip_snapshot=True)
    ObjectStateRegistry.register(second_state, _skip_snapshot=True)
    window = OpenHCSConfigWindow(
        tabs=(
            ConfigWindowTabSpec(state=first_state),
            ConfigWindowTabSpec(state=second_state),
        ),
        scope_id="",
    )

    try:
        first_state.update_parameter("value", 2)
        second_state.update_parameter("value", 3)
        first_parameters = dict(first_state.parameters)
        second_parameters = dict(second_state.parameters)
        monkeypatch.setattr(
            second_state,
            "mark_saved",
            lambda: (_ for _ in ()).throw(RuntimeError("second mark_saved failed")),
        )

        window.save_config(close_window=False)

        assert first_state.saved_object is first_saved
        assert second_state.saved_object is second_saved
        assert first_state.parameters == first_parameters
        assert second_state.parameters == second_parameters
        assert first_state.is_raw_dirty is True
        assert second_state.is_raw_dirty is True
        assert suppress_save_dialog == [
            "Failed to save configuration:\nsecond mark_saved failed"
        ]
    finally:
        _dispose_window(window, qapp)


def test_participant_failure_compensates_attempted_effects_in_reverse_order(
    qapp,
    suppress_save_dialog,
) -> None:
    first_saved = _FirstConfig()
    second_saved = _SecondConfig()
    first_state = ObjectState(first_saved, scope_id="first")
    second_state = ObjectState(second_saved, scope_id="second")
    ObjectStateRegistry.register(first_state, _skip_snapshot=True)
    ObjectStateRegistry.register(second_state, _skip_snapshot=True)
    effects: list[tuple[str, object]] = []

    def fail_second(value: object) -> None:
        effects.append(("apply_second", value))
        raise RuntimeError("second participant failed")

    window = OpenHCSConfigWindow(
        tabs=(
            ConfigWindowTabSpec(
                state=first_state,
                save_participant=ConfigSaveParticipant(
                    apply=lambda value: effects.append(("apply_first", value)),
                    rollback=lambda value: effects.append(("rollback_first", value)),
                ),
            ),
            ConfigWindowTabSpec(
                state=second_state,
                save_participant=ConfigSaveParticipant(
                    apply=fail_second,
                    rollback=lambda value: effects.append(("rollback_second", value)),
                ),
            ),
        ),
        scope_id="",
    )

    try:
        first_state.update_parameter("value", 2)
        second_state.update_parameter("value", 3)

        window.save_config(close_window=False)

        assert [name for name, _value in effects] == [
            "apply_first",
            "apply_second",
            "rollback_second",
            "rollback_first",
        ]
        assert first_state.saved_object is first_saved
        assert second_state.saved_object is second_saved
        assert first_state.is_raw_dirty is True
        assert second_state.is_raw_dirty is True
        assert suppress_save_dialog == [
            "Failed to save configuration:\nsecond participant failed"
        ]
    finally:
        _dispose_window(window, qapp)


def test_postcommit_window_failure_does_not_roll_back_commit(
    qapp,
    monkeypatch,
    suppress_save_dialog,
) -> None:
    state = ObjectState(_FirstConfig(), scope_id="postcommit")
    ObjectStateRegistry.register(state, _skip_snapshot=True)
    applied: list[object] = []
    rolled_back: list[object] = []
    window = OpenHCSConfigWindow(
        tabs=(
            ConfigWindowTabSpec(
                state=state,
                save_participant=ConfigSaveParticipant(
                    apply=applied.append,
                    rollback=rolled_back.append,
                ),
            ),
        ),
        scope_id="postcommit",
    )

    try:
        state.update_parameter("value", 2)
        monkeypatch.setattr(
            window,
            "accept_committed_state",
            lambda: (_ for _ in ()).throw(RuntimeError("postcommit close failed")),
        )

        window.save_config()

        assert state.saved_object == _FirstConfig(value=2)
        assert state.is_raw_dirty is False
        assert applied == [state.saved_object]
        assert rolled_back == []
        assert suppress_save_dialog == []
    finally:
        _dispose_window(window, qapp)


def test_inactive_tab_factory_failure_is_visible_and_rejects_window(
    qapp,
    monkeypatch,
) -> None:
    first_state = ObjectState(_FirstConfig(), scope_id="first")
    second_state = ObjectState(_SecondConfig(), scope_id="second")
    messages: list[str] = []
    monkeypatch.setattr(
        QMessageBox,
        "critical",
        lambda _parent, _title, message: messages.append(message),
    )
    original_materialize = OpenHCSConfigWindow._materialize_tab

    def materialize_or_fail(self, tab):
        if tab.spec.label == "_SecondConfig":
            raise RuntimeError("inactive tab build failed")
        return original_materialize(self, tab)

    monkeypatch.setattr(OpenHCSConfigWindow, "_materialize_tab", materialize_or_fail)
    window = OpenHCSConfigWindow(
        tabs=(
            ConfigWindowTabSpec(state=first_state),
            ConfigWindowTabSpec(state=second_state),
        ),
        scope_id="",
    )

    window.show()
    qapp.processEvents()
    first_view = window._tabs[0].view
    assert first_view is not None
    assert window._tabs[1].view is None

    window._tab_body.set_current_index(1)
    qapp.processEvents()

    assert window._tab_body.current_index() == 0
    assert window._tabs[0].view is first_view
    assert window._tabs[1].view is None
    assert window.result() == QDialog.DialogCode.Rejected
    assert messages == ["Failed to construct _SecondConfig:\ninactive tab build failed"]


def test_progressive_form_build_failure_is_visible_and_rejects_window(
    qapp,
    monkeypatch,
) -> None:
    state = ObjectState(_FirstConfig(), scope_id="progressive")
    messages: list[str] = []
    monkeypatch.setattr(
        QMessageBox,
        "critical",
        lambda _parent, _title, message: messages.append(message),
    )
    window = OpenHCSConfigWindow(
        tabs=(ConfigWindowTabSpec(state=state),),
        scope_id="progressive",
    )
    window.show()
    qapp.processEvents()

    window.active_tab.form_manager.form_build_failed.emit(
        RuntimeError("later row failed")
    )
    qapp.processEvents()

    assert window.result() == QDialog.DialogCode.Rejected
    assert messages == ["Failed to construct _FirstConfig:\nlater row failed"]


def test_closing_progressive_config_cancels_deferred_form_work(
    qapp,
    monkeypatch,
) -> None:
    state = ObjectState(GlobalPipelineConfig(), scope_id="progressive-close")
    messages: list[str] = []
    monkeypatch.setattr(
        QMessageBox,
        "critical",
        lambda _parent, _title, message: messages.append(message),
    )
    window = OpenHCSConfigWindow(
        tabs=(ConfigWindowTabSpec(state=state),),
        scope_id="progressive-close",
    )
    manager = window.active_tab.form_manager

    assert manager.form_build_complete is False

    window.close()
    for _ in range(10):
        qapp.processEvents()

    assert manager.form_build_cancelled is True
    assert manager.form_build_failure is None
    assert messages == []
