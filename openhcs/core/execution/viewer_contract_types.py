from __future__ import annotations

from abc import ABC, abstractmethod
from collections.abc import Mapping
from dataclasses import dataclass
from enum import Enum
from typing import Annotated, ClassVar, Self

from annotated_types import Ge
from arraypipe.dataset_sources.discovery import load_domain_extensions
from arraypipe.registry import KeyedAutoRegistry
from pydantic import StrictBool, StrictInt
from python_introspect.validation import validate_annotated_dataclass

from zmqruntime.messages import WireView
from zmqruntime.viewer_protocol import ViewerControlResponseField, ViewerProtocolStatus



class ViewerSettlePhase(KeyedAutoRegistry, registry_key="name"):
    """Where one viewer's incremental settlement stands.

    Each phase is a subclass; ``name`` is its wire spelling.
    """

    __registry__: ClassVar[dict[str, type[ViewerSettlePhase]]] = {}
    failed: ClassVar[bool] = False

    idle_completion_percent: ClassVar[float] = 0.0
    """Completion reported when there were no updates to settle."""

    @classmethod
    def validate(cls, progress: ViewerSettleProgress) -> None:
        """Reject progress this phase cannot report."""

    @classmethod
    def handle_begin_next(cls, owner):
        """Dispatch behavior for begin_next."""
        return None

    @classmethod
    def require_not_running_for_retirement(cls, *, requested: bool) -> None:
        """Reject layer retirement while a requested settlement is running."""
        del requested

    @classmethod
    def require_not_running_for_pending_update(cls) -> None:
        """Reject queuing a new pending layer update while settlement is running."""

    @classmethod
    def advance_settlement_progress(cls, display_pipeline) -> None:
        """Advance display-pipeline settlement when a settlement is running."""
        del display_pipeline

    @classmethod
    def finish_settlement_wait(cls, viewer, progress: ViewerSettleProgress) -> bool:
        """Log and report whether settlement wait has finished."""
        del viewer, progress
        return False


class SettlementComplete(ViewerSettlePhase):
    name = "complete"
    idle_completion_percent = 100.0

    @classmethod
    def finish_settlement_wait(cls, viewer, progress: ViewerSettleProgress) -> bool:
        viewer.log_settled_progress(progress)
        return True

    @classmethod
    def validate(cls, progress: ViewerSettleProgress) -> None:
        if progress.intake_item_active:
            raise ValueError("Completed settlement cannot have active intake.")
        if progress.completed_update_count != progress.total_update_count:
            raise ValueError('Completed viewer settlement must have no active route and all updates completed.')
        else:
            progress.when_routing()


class ViewerPersistenceMode(Enum):
    """Viewer lifecycle ownership mode derived from streaming persistence."""

    PERSISTENT = ("persistent", False)
    NON_PERSISTENT = ("non-persistent", True)

    def __new__(
        cls,
        value: str,
        execution_session_owns_process: bool,
    ) -> Self:
        member = object.__new__(cls)
        member._value_ = value
        member.execution_session_owns_process = execution_session_owns_process
        return member

    @classmethod
    def from_flag(cls, persistent: bool) -> Self:
        if persistent:
            return cls.PERSISTENT
        return cls.NON_PERSISTENT


@dataclass(frozen=True, slots=True)
class ViewerControlResponse:
    """Typed view of a viewer control-message response."""

    payload: Mapping[str, object]

    @property
    def status(self) -> ViewerProtocolStatus:
        status_value = self.payload.get(ViewerControlResponseField.STATUS.value)
        if status_value is None:
            raise ValueError("Viewer control response is missing a status field.")
        return ViewerProtocolStatus(str(status_value))

    def require_succeeded(
        self,
        message: str,
        *,
        error: type[Exception] = RuntimeError,
    ) -> ViewerControlResponse:
        if self.status is not ViewerProtocolStatus.SUCCESS:
            raise error(message)
        return self

    def dispatch_outcome(self, *, on_success, on_failure):
        if self.status is ViewerProtocolStatus.SUCCESS:
            return on_success()
        return on_failure()


@dataclass(frozen=True, slots=True)
class ViewerSettleProgress(WireView):
    """Typed progress for one viewer's incremental settlement cycle.

    It travels as declared fields beside the control reply's header.
    """

    phase: type[ViewerSettlePhase]
    completed_update_count: Annotated[StrictInt, Ge(0)]
    total_update_count: Annotated[StrictInt, Ge(0)]
    active_route: str | None = None
    active_route_work_unit_count: Annotated[StrictInt, Ge(0)] = 0
    active_route_work_unit_active: StrictBool = False
    processed_intake_item_count: Annotated[StrictInt, Ge(0)] = 0
    intake_item_active: StrictBool = False

    @property
    def routing(self) -> bool:
        """An update is being routed to a layer."""
        return False

    def __post_init__(self) -> None:
        validate_annotated_dataclass(self)
        if self.completed_update_count > self.total_update_count:
            raise ValueError(
                "Viewer settle progress counts must satisfy 0 <= completed <= total."
            )
        if self.active_route is None and self.active_route_work_unit_count:
            raise ValueError(
                "Viewer settle work-unit progress requires an active route."
            )
        if self.active_route is None and self.active_route_work_unit_active:
            raise ValueError(
                "Viewer settle active work-unit state requires an active route."
            )
        self.phase.validate(self)

    @classmethod
    def complete(cls, total_update_count: int = 0) -> ViewerSettleProgress:
        """Return terminal successful settlement progress."""

        return cls(
            phase=SettlementComplete,
            completed_update_count=total_update_count,
            total_update_count=total_update_count,
        )

    @property
    def progress_marker(self) -> tuple[int, int, int]:
        return (
            self.processed_intake_item_count,
            self.completed_update_count,
            self.active_route_work_unit_count,
        )

    @property
    def work_unit_active(self) -> bool:
        return self.intake_item_active or self.active_route_work_unit_active

    def heartbeat_due(self, elapsed_seconds: float, interval_seconds: float) -> bool:
        """An unchanged observation is re-published only while work is running."""
        return self.work_unit_active and elapsed_seconds >= interval_seconds

    @property
    def completion_percent(self) -> float:
        if self.total_update_count:
            return 100.0 * self.completed_update_count / self.total_update_count
        return self.phase.idle_completion_percent

    @classmethod
    def classified(cls, phase: type[ViewerSettlePhase], completed_update_count: Annotated[StrictInt, Ge(0)], total_update_count: Annotated[StrictInt, Ge(0)], active_route: str | None = None, active_route_work_unit_count: Annotated[StrictInt, Ge(0)] = 0, active_route_work_unit_active: StrictBool = False, processed_intake_item_count: Annotated[StrictInt, Ge(0)] = 0, intake_item_active: StrictBool = False) -> ViewerSettleProgress:
        return (
            RoutingViewerSettleProgress(phase=phase, completed_update_count=completed_update_count, total_update_count=total_update_count, active_route=active_route, active_route_work_unit_count=active_route_work_unit_count, active_route_work_unit_active=active_route_work_unit_active, processed_intake_item_count=processed_intake_item_count, intake_item_active=intake_item_active)
            if active_route is not None
            else cls(phase=phase, completed_update_count=completed_update_count, total_update_count=total_update_count, active_route=active_route, active_route_work_unit_count=active_route_work_unit_count, active_route_work_unit_active=active_route_work_unit_active, processed_intake_item_count=processed_intake_item_count, intake_item_active=intake_item_active)
        )

    def when_routing(self) -> None:
        """Handle routing branch on ViewerSettleProgress."""
        pass


@dataclass(frozen=True, slots=True)
class RoutingViewerSettleProgress(ViewerSettleProgress):
    """ViewerSettleProgress subtype where routing holds."""

    @property
    def routing(self) -> bool:
        return True

    def when_routing(self) -> None:
        raise ValueError('Completed viewer settlement must have no active route and all updates completed.')


class StreamingVisualizerProvider(ABC):
    """Active runtime provider that launches or reuses managed visualizers."""

    _active_provider: ClassVar[type[StreamingVisualizerProvider]]

    @classmethod
    def activate(cls) -> type[StreamingVisualizerProvider]:
        """Select this subclass as the active visualizer provider."""
        StreamingVisualizerProvider._active_provider = cls
        return cls

    @classmethod
    def active(cls) -> type[StreamingVisualizerProvider]:
        """Return the active visualizer provider, loading domain extensions if needed."""
        return cls._active_provider.resolve_active()

    @classmethod
    def resolve_active(cls) -> type[StreamingVisualizerProvider]:
        return cls

    @classmethod
    def require_configured(cls) -> type[StreamingVisualizerProvider]:
        return cls

    @staticmethod
    @abstractmethod
    def get_or_create_visualizer(
        *,
        filemanager,
        config,
        visualizer_config=None,
        transport_config=None,
        fresh: bool = True,
        ready_timeout: float = 30.0,
        launch_context=None,
    ):
        """Return an existing or freshly launched managed visualizer."""


class UnconfiguredStreamingVisualizerProvider(StreamingVisualizerProvider):
    """Sentinel provider that loads active domain extensions before failing loud."""

    @classmethod
    def resolve_active(cls) -> type[StreamingVisualizerProvider]:
        load_domain_extensions()
        return StreamingVisualizerProvider._active_provider.require_configured()

    @classmethod
    def require_configured(cls) -> type[StreamingVisualizerProvider]:
        raise RuntimeError(
            "No StreamingVisualizerProvider was activated by domain extensions."
        )

    @staticmethod
    def get_or_create_visualizer(
        *,
        filemanager,
        config,
        visualizer_config=None,
        transport_config=None,
        fresh: bool = True,
        ready_timeout: float = 30.0,
        launch_context=None,
    ):
        del filemanager, config, visualizer_config, transport_config, fresh, ready_timeout, launch_context
        raise RuntimeError("No StreamingVisualizerProvider is active in this process.")


StreamingVisualizerProvider._active_provider = UnconfiguredStreamingVisualizerProvider
