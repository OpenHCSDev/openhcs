from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path

from openhcs.agent.dto.session import OutputRelation
from openhcs.authoring.session.dataset_status import PlateStatusPresenter
from openhcs.authoring.session.datasets import DatasetRow
from openhcs.authoring.session.session import Session
from openhcs.core.config.pipeline_config import PathPlanningConfig
from openhcs.core.orchestrator.orchestrator import PipelineOrchestrator
from openhcs.core.pipeline.path_planner import PipelinePathPlanner


def output_relations(
    rows: tuple[DatasetRow, ...],
    default_path_config: PathPlanningConfig,
) -> dict[str, OutputRelation]:
    """Which rows are outputs of which, from each row's path planning config."""

    row_by_root = {row.root: row for row in rows}
    output_root_by_source: dict[str, str] = {}
    source_by_output_root: dict[str, DatasetRow] = {}
    for row in rows:
        orchestrator = PipelineOrchestrator.registered_at(row.scope.scope_id)
        path_config = (
            orchestrator.get_effective_config().path_planning_config
            if orchestrator is not None
            else default_path_config
        )
        output_root = str(
            PipelinePathPlanner.build_output_dataset_root(Path(row.root), path_config)
        )
        if output_root == row.root:
            continue
        output_root_by_source[row.scope.scope_id] = output_root
        if output_root in row_by_root:
            source_by_output_root[output_root] = row

    relations: dict[str, OutputRelation] = {}
    for row in rows:
        source = source_by_output_root.get(row.root)
        output_root = output_root_by_source.get(row.scope.scope_id)
        output_row = None if output_root is None else row_by_root.get(output_root)
        relations[row.scope.scope_id] = OutputRelation(
            output_scope_id=output_root if output_row is None else output_row.scope.scope_id,
            output_root=output_root,
            source_scope_id=None if source is None else source.scope.scope_id,
            source_root=None if source is None else source.root,
        )
    return relations


@dataclass(frozen=True, slots=True)
class DatasetActivity:
    """One row's work, read from the session's runtime state."""

    session: Session
    scope_id: str

    @property
    def initialized(self) -> bool:
        return self.session.is_initialized(self.scope_id)

    @property
    def terminal_status(self):
        return self.session.batch.terminal_status(self.scope_id)

    @property
    def orchestrator_state(self):
        terminal = self.terminal_status
        if terminal is not None:
            return terminal.orchestrator_state
        orchestrator = PipelineOrchestrator.registered_at(self.scope_id)
        return None if orchestrator is None else orchestrator.state

    @property
    def execution_id(self) -> str | None:
        return self.session.batch.execution_id(self.scope_id)

    @property
    def runtime(self):
        execution_id = self.execution_id
        if self.terminal_status is not None or execution_id is None:
            return None
        return self.session.runtime_projection.get_subject(
            subject_id=self.scope_id, execution_id=execution_id
        )

    @property
    def execution_active(self) -> bool:
        runtime = self.runtime
        return self.terminal_status is None and (
            self.session.batch.is_active(self.scope_id)
            or (runtime is not None and not runtime.is_terminal)
        )

    @property
    def debug_phase(self):
        if (
            self.session.debug_sessions.get(self.scope_id) is None
            and self.session.debug_terminal_summaries.get(self.scope_id) is None
        ):
            return None
        return self.session.debug_context(self.scope_id).phase

    @property
    def debug_session_id(self) -> str | None:
        active = self.session.debug_sessions.get(self.scope_id)
        if active is not None:
            return active.debug_session_id
        summary = self.session.debug_terminal_summaries.get(self.scope_id)
        return None if summary is None else summary.debug_session_id

    @property
    def status_prefix(self) -> str:
        phase = self.debug_phase
        if phase is not None and phase.status_prefix:
            return phase.status_prefix
        if self.runtime is not None:
            return self.runtime.formatted_status
        pending_prefix = PlateStatusPresenter.pending_status_prefix(
            is_init_pending=self.scope_id in self.session.init_pending,
            is_compile_pending=self.scope_id in self.session.compile_pending,
            is_execution_active=self.execution_active,
        )
        if pending_prefix is not None:
            return pending_prefix
        if self.terminal_status is not None:
            return self.terminal_status.status_prefix
        return "" if self.orchestrator_state is None else self.orchestrator_state.status_prefix
