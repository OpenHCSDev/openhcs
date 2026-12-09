"""Session views: frozen states every client renders, and the operations they bind.

A view's state is derived on demand from ObjectState and the session's runtime
state; no client caches it. A renderer binds one button per entry of the
view's ``operations`` and asks the operation whether it is available.
"""
from __future__ import annotations


from abc import ABC, abstractmethod
from typing import ClassVar

from metaclass_registry import AutoRegisterMeta
from formbridge.bridge.identities import UiStableWidgetIdentityDeclaration
from objectstate.object_state import ObjectStateRegistry

from openhcs.agent.dto.session import (
    DatasetListState,
    DatasetRowState,
    OutputRelation,
    PipelineStepState,
    PipelineStepsState,
)
from openhcs.agent.ui_bridge_identities import (
    PipelineEditorWidgetIdentity,
    DatasetListWidgetIdentity,
)
from openhcs.authoring.session.dataset_activity import DatasetActivity, output_relations
from openhcs.authoring.session.datasets import DatasetRow
from openhcs.authoring.session.operations import SessionOperation
from openhcs.authoring.session.operations.datasets import (
    AddDatasets,
    CompileDatasets,
    DeleteDatasets,
    EditDatasetConfig,
    InitializeDatasets,
    RunDatasets,
    ShowDatasetCode,
    ShowDatasetImages,
    ShowLiveResults,
)
from openhcs.authoring.session.operations.pipelines import (
    InitializedDatasetOperation,
)
from openhcs.core.callable.function_reference import FunctionReferenceTransportAuthority
from openhcs.ui.shared.plate_scope_identity import PipelineScopeIdentity

from openhcs.authoring.session.session import Session
class SessionView(ABC, metaclass=AutoRegisterMeta):
    """One frozen state a client renders, and the operations it offers."""

    __registry_key__ = "view_id"
    __skip_if_no_key__ = True

    view_id: ClassVar[str | None] = None
    window: ClassVar[type[UiStableWidgetIdentityDeclaration]]
    """The stable UI window that renders this view."""
    state: ClassVar[type]
    operations: ClassVar[tuple[type[SessionOperation], ...]]

    @classmethod
    @abstractmethod
    def state_of(cls, session: Session) -> object: ...

    @classmethod
    def available_operations(
        cls,
        session: Session,
        selection: tuple[str, ...],
    ) -> tuple[type[SessionOperation], ...]:
        """Operations (as each slot resolves now) available for ``selection``."""

        return tuple(
            operation
            for slot in cls.operations
            if (operation := slot.resolved(session)).available(
                session, operation.request_for_selection(session, selection)
            )
            is None
        )


# ---------------------------------------------------------------------------
# Dataset list
# ---------------------------------------------------------------------------


class DatasetListView(SessionView):
    view_id = "dataset_list"
    window = DatasetListWidgetIdentity
    state = DatasetListState
    operations = (
        AddDatasets,
        DeleteDatasets,
        EditDatasetConfig,
        InitializeDatasets,
        CompileDatasets,
        RunDatasets,
        ShowDatasetCode,
        ShowLiveResults,
        ShowDatasetImages,
    )

    @classmethod
    def state_of(cls, session: Session) -> DatasetListState:
        rows = tuple(session.dataset_rows())
        relations = output_relations(rows, session.global_config.path_planning_config)
        selected = set(session.selected_scope_ids)
        return DatasetListState(
            rows=tuple(
                cls.row_state(
                    session,
                    row,
                    relations[row.scope.scope_id],
                    row.scope.scope_id in selected,
                )
                for row in rows
            ),
            selected_scope_ids=session.selected_scope_ids,
            execution_state=session.execution_state.value,
            available_operation_ids=tuple(
                operation.operation_id
                for operation in cls.available_operations(
                    session, session.selected_scope_ids
                )
            ),
            event_sequence=session.event_log.last_sequence,
        )

    @staticmethod
    def row_state(
        session: Session,
        row: DatasetRow,
        relation: OutputRelation,
        selected: bool,
    ) -> DatasetRowState:
        activity = DatasetActivity(session, row.scope.scope_id)
        orchestrator_state = activity.orchestrator_state
        terminal = activity.terminal_status
        runtime = activity.runtime
        debug_phase = activity.debug_phase
        finished_id, finished = next(
            (
                (execution_id, finished)
                for execution_id, finished in reversed(
                    session.finished_executions.items()
                )
                if finished.scope_id == row.scope.scope_id
            ),
            (None, None),
        )
        return DatasetRowState(
            scope_id=row.scope.scope_id,
            name=row.scope.display_name,
            root=row.root,
            pipeline_path=row.pipeline_path,
            selected=selected,
            initialized=activity.initialized,
            compiled=row.scope.scope_id in session.compiled,
            init_pending=row.scope.scope_id in session.init_pending,
            compile_pending=row.scope.scope_id in session.compile_pending,
            execution_active=activity.execution_active,
            status_prefix=activity.status_prefix,
            orchestrator_state=(
                None if orchestrator_state is None else orchestrator_state.name
            ),
            execution_id=activity.execution_id,
            terminal_status=None if terminal is None else terminal.name,
            runtime_state=None if runtime is None else runtime.state.state_name,
            runtime_percent=None if runtime is None else runtime.percent,
            queue_position=None if runtime is None else runtime.queue_position,
            output_scope_id=relation.output_scope_id,
            output_root=relation.output_root,
            source_scope_id=relation.source_scope_id,
            source_root=relation.source_root,
            debug_phase=None if debug_phase is None else debug_phase.name,
            debug_session_id=activity.debug_session_id,
            finished_execution_id=finished_id,
            finished_execution_error=(
                None if finished is None else finished.record.error
            ),
        )


# ---------------------------------------------------------------------------
# Pipeline steps
# ---------------------------------------------------------------------------


def _function_entries(function_spec) -> tuple:
    if function_spec is None:
        return ()
    entries = tuple(function_spec) if isinstance(function_spec, list) else (function_spec,)
    functions = []
    for entry in entries:
        function = entry[0] if isinstance(entry, tuple) else entry
        if callable(function):
            functions.append(function)
    return tuple(functions)


def _function_name(function) -> str:
    return getattr(function, "__name__", type(function).__name__)


def _function_id(function) -> str | None:
    try:
        return FunctionReferenceTransportAuthority.function_reference(
            function
        ).composite_key
    except (LookupError, RuntimeError, TypeError, ValueError):
        return None


class PipelineStepsView(SessionView):
    view_id = "pipeline_steps"
    window = PipelineEditorWidgetIdentity
    state = PipelineStepsState
    operations = tuple(
        operation
        for operation in SessionOperation.__registry__.values()
        if issubclass(operation, InitializedDatasetOperation)
    )

    @classmethod
    def state_of(
        cls,
        session: Session,
        scope_id: str,
        selected_step_scope_ids: tuple[str, ...] = (),
    ) -> PipelineStepsState:
        """One dataset's steps ("" for no dataset)."""

        if not scope_id:
            return PipelineStepsState(
                scope_id=None,
                pipeline_scope_id=None,
                event_sequence=session.event_log.last_sequence,
            )
        selected = set(selected_step_scope_ids)
        steps = []
        for index, step in enumerate(session.pipeline_steps(scope_id)):
            step_scope_id = session.step_scope_id(scope_id, step)
            state = ObjectStateRegistry.get_by_scope(step_scope_id)
            functions = _function_entries(step.function_spec())
            steps.append(
                PipelineStepState(
                    step_scope_id=step_scope_id,
                    index=index,
                    name=step.name,
                    enabled=step.enabled,
                    selected=step_scope_id in selected,
                    dirty=bool(state.dirty_fields) if state is not None else False,
                    default_diff=(
                        bool(state.signature_diff_fields) if state is not None else False
                    ),
                    description=step.description,
                    debug_pause=step.debug_pause,
                    function_names=tuple(_function_name(f) for f in functions),
                    function_ids=tuple(
                        function_id
                        for f in functions
                        if (function_id := _function_id(f)) is not None
                    ),
                )
            )
        return PipelineStepsState(
            scope_id=scope_id,
            pipeline_scope_id=PipelineScopeIdentity.from_plate_scope(scope_id).scope_id,
            steps=tuple(steps),
            event_sequence=session.event_log.last_sequence,
        )
