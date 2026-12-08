"""Nominal declarations for PipelineEditor debug-session actions."""

from __future__ import annotations

from abc import ABC, abstractmethod
from dataclasses import dataclass
from typing import TYPE_CHECKING, ClassVar

from metaclass_registry import AutoRegisterMeta

from formbridge.contracts import AgentError
from python_introspect import to_jsonable

from openhcs.authoring.session.operations import SkipIfNoKeyLabelMixin
from openhcs.core.debug.debug_runtime import DebugCommand, DebugCommandType
from openhcs.core.debug.debug_runtime import (
    ChooseSourceGroupDebugCommand,
    RandomSourceGroupDebugCommand,
    RestartDebugCommand,
    RunDebugCommand,
    RunToPauseDebugCommand,
    StepDebugCommand,
    StopDebugCommand,
    ToggleDebugCommand,
)

from openhcs.core.debug.debug_session_projection import DebugSessionProjectionContext


@dataclass(frozen=True, slots=True, kw_only=True)
class DebugActionDisabledReason(AgentError):
    """Agent/UI facing disabled reason for one debug action."""

    def as_agent_error(self) -> AgentError:
        return AgentError(code=self.code, message=self.message, hint=self.hint)

    @classmethod
    def for_missing_target(cls) -> DebugActionDisabledReason:
        return cls(
            code="debug_target_required",
            message="Debug controls require a selected plate.",
            hint=(
                "Use datasets.state to select a plate, initialize it, compile it, "
                "then read pipeline_debug_toolbar.session."
            ),
        )

    @classmethod
    def for_uninitialized_target(cls) -> DebugActionDisabledReason:
        return cls(
            code="debug_initialization_required",
            message="Debug controls require an initialized selected plate.",
            hint="Run the selected-plate init workflow before invoking debug controls.",
        )

    @classmethod
    def for_uncompiled_target(cls) -> DebugActionDisabledReason:
        return cls(
            code="debug_compile_required",
            message="Debug controls require a compiled selected plate.",
            hint="Run the selected-plate compile workflow before invoking debug controls.",
        )

    @classmethod
    def for_missing_debug_session(
        cls,
        label: str,
        *,
        requirement: str = "an active debug session",
    ) -> DebugActionDisabledReason:
        return cls(
            code="debug_session_required",
            message=f"{label} requires {requirement}.",
            hint=f"Run or step the compiled pipeline in debug mode before invoking {label!r}.",
        )


class DebugToolbarPlacement(ABC, metaclass=AutoRegisterMeta):
    """Where the debug toolbar shows an action; ``name`` is its UI-bridge spelling."""

    __registry_key__ = "name"
    __skip_if_no_key__ = True
    __registry__: ClassVar[dict[str, type[DebugToolbarPlacement]]] = {}

    name: ClassVar[str | None] = None
    shown: ClassVar[bool] = True
    """Actions placed here get a toolbar button."""
    panel_order: ClassVar[int] = 0
    """Position of this placement's button panel in the toolbar."""

    @classmethod
    def panels(cls) -> tuple[type[DebugToolbarPlacement], ...]:
        """The placements the toolbar renders as button panels, in order."""

        return tuple(
            sorted(
                (_item for placement in cls.__registry__.values() for _item in placement.answer_shown()),
                key=lambda placement: placement.panel_order,
            )
        )

    @classmethod
    def answer_shown(cls):
        """Answer shown branch on openhcs.pyqt_gui.widgets.shared.services.pipeline_debug_actions.DebugToolbarPlacement."""
        return (cls,)


class PrimaryPanel(DebugToolbarPlacement):
    name = "primary"
    panel_order = 0


class SessionPanel(DebugToolbarPlacement):
    name = "session"
    panel_order = 1


class InspectorPanel(DebugToolbarPlacement):
    name = "inspector"
    panel_order = 2


class OffToolbar(DebugToolbarPlacement):
    """Actions invoked through the editor or the UI bridge, without a button."""

    name = "hidden"
    shown = False

    @classmethod
    def answer_shown(cls):
        return ()


class DebugActionWorkflow(ABC):
    """What a debug action runs through in the editor: a debug command, or a runtime inspection."""

    @abstractmethod
    def run_command(self, command_type: type[DebugCommandType]) -> None: ...

    @abstractmethod
    def show_runtime_inspection(self) -> None: ...


class DebugActionSignals(ABC):
    """What a debug action emits through: a debug command, or a runtime inspection request."""

    @abstractmethod
    def request_command(self, command: DebugCommand) -> None: ...

    @abstractmethod
    def request_runtime_inspection(self) -> None: ...


class PipelineDebugActionDeclarationBase(
    SkipIfNoKeyLabelMixin,
    ABC,
    metaclass=AutoRegisterMeta,
):
    """Single semantic owner for one PipelineEditor debug action."""

    __registry__: ClassVar[
        dict[
            type[DebugCommandType] | str,
            type[PipelineDebugActionDeclarationBase],
        ]
    ] = {}
    __registry_key__ = "identity"

    identity: ClassVar[type[DebugCommandType] | str | None] = None
    """The debug command this action sends, or an auxiliary action's id."""
    toolbar_placement: ClassVar[type[DebugToolbarPlacement]] = OffToolbar
    toolbar_order: ClassVar[int] = 0
    side_effects: ClassVar[tuple[str, ...]] = ("starts_or_controls_debug_execution",)
    requires_active_debug_session: ClassVar[bool] = False
    requires_active_or_pending_execution: ClassVar[bool] = False
    enabled_during_pending_execution: ClassVar[bool] = False

    @classmethod
    def action_id(cls) -> str:
        return to_jsonable(cls.require_identity())

    @classmethod
    def require_identity(cls) -> type[DebugCommandType] | str:
        if cls.identity is None:
            raise ValueError(
                f"{cls.__name__} does not declare a debug action identity."
            )
        return cls.identity

    @classmethod
    def is_toolbar_action(cls) -> bool:
        return cls.toolbar_placement.shown

    @classmethod
    def toolbar_actions(cls) -> tuple[type[PipelineDebugActionDeclarationBase], ...]:
        return tuple(
            sorted(
                (
                    declaration
                    for declaration in cls.__registry__.values()
                    if declaration.is_toolbar_action()
                ),
                key=lambda declaration: (
                    declaration.toolbar_placement.panel_order,
                    declaration.toolbar_order,
                    declaration.action_id(),
                ),
            )
        )

    @classmethod
    def for_action_id(
        cls, action_id: str
    ) -> type[PipelineDebugActionDeclarationBase]:
        for declaration in cls.__registry__.values():
            if declaration.action_id() == action_id:
                return declaration
        raise ValueError(f"Unknown PipelineEditor debug action: {action_id!r}")

    @classmethod
    def for_command_type(
        cls,
        command_type: type[DebugCommandType],
    ) -> type[PipelineDebugCommandActionDeclaration]:
        declaration = cls.__registry__.get(command_type)
        if declaration is None:
            raise ValueError(f"Unhandled debug command route: {command_type.name}")
        if not issubclass(declaration, PipelineDebugCommandActionDeclaration):
            raise TypeError(
                f"Debug action {command_type.name!r} is not a command declaration."
            )
        return declaration

    @classmethod
    def label_for(cls, context: DebugSessionProjectionContext) -> str:
        del context
        return cls.label

    @classmethod
    def tooltip_for(cls, context: DebugSessionProjectionContext) -> str:
        del context
        return cls.tooltip

    @classmethod
    def availability_override(
        cls,
        context: DebugSessionProjectionContext,
    ) -> DebugActionDisabledReason | None:
        del context
        return None

    @classmethod
    @abstractmethod
    def invoke(cls, workflow: DebugActionWorkflow) -> None:
        """Invoke this action through the nominal editor workflow."""

    @classmethod
    @abstractmethod
    def emit_from(cls, signals: DebugActionSignals) -> None:
        """Emit this action through the toolbar's signals."""

    @classmethod
    def answer_requires_active_debug_session(cls, context: DebugSessionProjectionContext) -> DebugActionDisabledReason | None:
        """Answer requires_active_debug_session branch on openhcs.pyqt_gui.widgets.shared.services.pipeline_debug_actions.PipelineDebugActionDeclarationBase."""
        return None

    @classmethod
    def answer_enabled_during_pending_execution(cls) -> DebugActionDisabledReason | None:
        """Answer enabled_during_pending_execution branch on openhcs.pyqt_gui.widgets.shared.services.pipeline_debug_actions.PipelineDebugActionDeclarationBase."""
        return DebugActionDisabledReason(code='debug_execution_pending', message='A debug execution is queued or running, but no paused debug session is available yet.', hint='Poll pipeline_debug_toolbar.session and datasets.state; use Stop debug session if the queued execution is stuck.')

    @classmethod
    def answer_requires_active_or_pending_execution(cls, context: DebugSessionProjectionContext) -> DebugActionDisabledReason | None:
        """Answer requires_active_or_pending_execution branch on openhcs.pyqt_gui.widgets.shared.services.pipeline_debug_actions.PipelineDebugActionDeclarationBase."""
        return cls.answer_requires_active_debug_session(context)


class PipelineDebugCommandActionDeclaration(PipelineDebugActionDeclarationBase):
    """Debug action backed by a core DebugCommandType."""

    identity: ClassVar[type[DebugCommandType] | None] = None

    @classmethod
    def command_type(cls) -> type[DebugCommandType]:
        return cls.require_identity()

    @classmethod
    def invoke(cls, workflow: DebugActionWorkflow) -> None:
        workflow.run_command(cls.command_type())

    @classmethod
    def emit_from(cls, signals: DebugActionSignals) -> None:
        signals.request_command(DebugCommand(cls.command_type()))


class PipelineDebugAuxiliaryActionDeclaration(PipelineDebugActionDeclarationBase):
    """Debug action owned by the toolbar but not represented by DebugCommandType."""

    identity: ClassVar[str | None] = None
    side_effects: ClassVar[tuple[str, ...]] = ("opens_debug_runtime_inspector",)
    confirmation_required: ClassVar[bool] = False

    @classmethod
    def invoke(cls, workflow: DebugActionWorkflow) -> None:
        workflow.show_runtime_inspection()

    @classmethod
    def emit_from(cls, signals: DebugActionSignals) -> None:
        signals.request_runtime_inspection()


class ToggleDebugModeAction(PipelineDebugCommandActionDeclaration):
    identity = ToggleDebugCommand
    label = "Debug"
    tooltip = "Debug toolbar active. Use Debug, Step, Pause, Restart, or Inspect."

    @classmethod
    def invoke(cls, workflow: DebugActionWorkflow) -> None:
        workflow.show_status(cls.tooltip)


class StartOrContinueDebugAction(PipelineDebugCommandActionDeclaration):
    identity = RunDebugCommand
    toolbar_placement = PrimaryPanel
    toolbar_order = 10
    label = "Debug"
    tooltip = "Start or continue debug execution for the selected plate"

    @classmethod
    def label_for(cls, context: DebugSessionProjectionContext) -> str:
        return context.for_context_label_for(cls)


class StepDebugAction(PipelineDebugCommandActionDeclaration):
    identity = StepDebugCommand
    toolbar_placement = PrimaryPanel
    toolbar_order = 20
    label = "Step"
    tooltip = "Run one debug step"


class RunToPauseDebugAction(PipelineDebugCommandActionDeclaration):
    identity = RunToPauseDebugCommand
    toolbar_placement = PrimaryPanel
    toolbar_order = 30
    label = "Run to Pause"
    tooltip = "Run until the next pause marker"

    @classmethod
    def availability_override(
        cls,
        context: DebugSessionProjectionContext,
    ) -> DebugActionDisabledReason | None:
        if not context.pause_boundaries.has_pause_boundaries:
            return DebugActionDisabledReason(
                code="debug_pause_boundary_required",
                message="Run to Pause requires at least one debug-pause step.",
                hint=(
                    "Enable debug_pause on a pipeline step before invoking "
                    "Run to Pause."
                ),
            )
        return None


class ActiveDebugSessionRequiredMixin:
    """Mixin for debug actions that require an active debug session."""

    requires_active_debug_session = True

    @classmethod
    def answer_requires_active_debug_session(
        cls,
        context: DebugSessionProjectionContext,
    ) -> DebugActionDisabledReason | None:
        return context.active_session_disabled_reason(
            DebugActionDisabledReason,
            cls.label,
        )


class RestartDebugAction(
    ActiveDebugSessionRequiredMixin, PipelineDebugCommandActionDeclaration
):
    identity = RestartDebugCommand
    toolbar_placement = SessionPanel
    toolbar_order = 40
    label = "Restart"
    tooltip = "Restart the current debug session"


class InspectRuntimeValuesAction(
    ActiveDebugSessionRequiredMixin, PipelineDebugAuxiliaryActionDeclaration
):
    identity = "runtime_values"
    toolbar_placement = InspectorPanel
    toolbar_order = 10
    label = "Inspect Runtime"
    tooltip = "Inspect live runtime values for the paused debug worker"


class ChooseSourceGroupDebugAction(PipelineDebugCommandActionDeclaration):
    identity = ChooseSourceGroupDebugCommand
    toolbar_placement = SessionPanel
    toolbar_order = 10
    label = "Choose source group"
    tooltip = "Choose a well/image set for debug execution"


class StopDebugSessionAction(PipelineDebugCommandActionDeclaration):
    identity = StopDebugCommand
    toolbar_placement = SessionPanel
    toolbar_order = 20
    label = "Stop debug session"
    tooltip = "Stop the active debug execution"
    requires_active_or_pending_execution = True
    enabled_during_pending_execution = True

    @classmethod
    def invoke(cls, workflow: DebugActionWorkflow) -> None:
        workflow.stop_command()

    @classmethod
    def answer_enabled_during_pending_execution(cls) -> DebugActionDisabledReason | None:
        return None

    @classmethod
    def answer_requires_active_or_pending_execution(
        cls,
        context: DebugSessionProjectionContext,
    ) -> DebugActionDisabledReason | None:
        disabled = context.active_session_disabled_reason(
            DebugActionDisabledReason,
            cls.label,
            requirement="an active or pending debug execution",
        )
        if disabled is not None:
            return disabled
        return cls.answer_requires_active_debug_session(context)


class RandomSourceGroupDebugAction(PipelineDebugCommandActionDeclaration):
    identity = RandomSourceGroupDebugCommand
    label = "Random source group"
    tooltip = "Choose a random well/image set for debug execution"


__all__ = (
    "ChooseSourceGroupDebugAction",
    "DebugActionDisabledReason",
    "DebugToolbarPlacement",
    "InspectRuntimeValuesAction",
    "PipelineDebugActionDeclarationBase",
    "PipelineDebugAuxiliaryActionDeclaration",
    "PipelineDebugCommandActionDeclaration",
    "RandomSourceGroupDebugAction",
    "RestartDebugAction",
    "RunToPauseDebugAction",
    "StartOrContinueDebugAction",
    "StepDebugAction",
    "StopDebugSessionAction",
    "ToggleDebugModeAction",
)
