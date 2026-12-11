"""What the step editor edits (``StepEdit``) and the family its tabs belong to."""

from __future__ import annotations

import logging
from collections.abc import Callable
from dataclasses import dataclass
from typing import ClassVar, cast

from arraypipe.authoring.session.step_edit import StepEditState
from arraypipe.config.pipeline_config import SourceBindingsConfig
from arraypipe.execution.session_events import SessionEventObserver
from arraypipe.orchestrator.orchestrator import PipelineOrchestrator
from arraypipe.source.source_binding_context import SourceBindingContext
from arraypipe.steps.function_step import FunctionStep
from arraypipe.util.artifact_inspection import CompiledArtifactInspection
from pyqt_reactive.windows.tabbed_editor_window import EditedObject, EditorTab, SaveRefused


logger = logging.getLogger(__name__)


def _nothing_to_do(*_args: object) -> None:
    """Default for the hooks a caller may leave out."""


class StepEditorTab(SessionEventObserver, EditorTab):
    """A tab of the step editor. Subclass it to add a tab; the window needs no change."""

    @property
    def edit(self) -> StepEdit:
        return cast(StepEdit, self.window.edited)

    def set_step_index(self, index: int) -> None:
        """The step moved to another position in its pipeline."""
        del index

    def pipeline_step_replaced(self, step: FunctionStep) -> None:
        """Another editor replaced the pipeline's step object with ``step``."""
        del step


@dataclass(eq=False)
class StepEdit(StepEditState, EditedObject):
    """One ``FunctionStep`` of a plate's pipeline while it is being edited."""

    tab_family: ClassVar[type[EditorTab]] = StepEditorTab

    orchestrator: PipelineOrchestrator
    is_new: bool = False
    list_position: int | None = None
    on_save: Callable[[FunctionStep], None] = _nothing_to_do
    before_mutation: Callable[[], None] = _nothing_to_do
    source_bindings: SourceBindingsConfig | None = None
    source_binding_context: SourceBindingContext | None = None
    function_invocation_badge_provider: Callable[[str, int, Callable], str | None] | None = None
    compiled_artifact_inspection_provider: Callable[
        [str], CompiledArtifactInspection | None
    ] = _nothing_to_do

    def title(self) -> str:
        name = str(self._state.get_current_values()["name"])
        if self.list_position is not None:
            name = f"{self.list_position + 1}. {name}"
        return f"{'New' if self.is_new else 'Edit'} Step: {name}"

    def save_label(self) -> str:
        return "Create" if self.is_new else "Save"

    def require_mutation_allowed(self) -> None:
        self.before_mutation()

    def compiled_inspection(self) -> CompiledArtifactInspection | None:
        """The plate's current compiled artifact inspection, if it has been compiled."""
        return self.compiled_artifact_inspection_provider(self.plate_scope)

    def save(self) -> FunctionStep:
        saved = self.object_session().to_object(update_delegate=False)
        step_name = saved.name
        if not step_name or not step_name.strip():
            raise SaveRefused("Step name cannot be empty.")
        self.is_new = False
        self.step = saved
        self.pipeline_step = saved
        self.on_save(saved)
        return saved
