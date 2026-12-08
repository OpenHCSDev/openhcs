"""Request, result and state DTOs of the OpenHCS session operations."""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass, field
from typing import Any

from openhcs.agent.dto.common import NamedStepDescriptorFields, SCHEMA_VERSION
from formbridge.contracts import AgentDataclassCliRequest, AgentError, AgentWarning
from enum import Enum

from python_introspect import validate_annotated_dataclass
from zmqruntime.config import PositiveInteger

from openhcs.runtime.runtime_util.observation_export_scope import ZMQRuntimeObservationExportScope

RuntimeObservationExportScopeName = Enum(
    ZMQRuntimeObservationExportScope.__name__,
    [(name.upper(), name) for name in ZMQRuntimeObservationExportScope.__registry__],
    type=str,
    module=__name__,
)
"""Boundary view of the export-scope registry, for agent request fields.

It keeps the MCP schema's published name and description for the field.
"""
RuntimeObservationExportScopeName.__doc__ = ZMQRuntimeObservationExportScope.__doc__.splitlines()[0]
RuntimeObservationExportScopeName.scope = property(
    lambda member: ZMQRuntimeObservationExportScope.named(member.value)
)


@dataclass(frozen=True, slots=True)
class NoArgumentsRequest(AgentDataclassCliRequest):
    """An operation that needs nothing beyond the session."""


@dataclass(frozen=True, slots=True)
class DatasetRootsRequest(AgentDataclassCliRequest):
    """Dataset root directories to add; each root may offer several rows."""

    roots: tuple[str, ...] = ()
    execution_root: str | None = None
    """A separately prepared execution root for a single source root: the row
    keeps the source root as its identity and executes on the prepared root."""

    def declared_roots(self) -> tuple[str, ...]:
        """Return every root directory declared on this request."""
        return (*self.roots, *filter(None, (self.execution_root,)))

    def has_conflicting_execution_root(self) -> bool:
        """Whether an explicit execution_root is paired with a non-singleton root list."""
        return self.execution_root is not None and len(self.roots) != 1


@dataclass(frozen=True, slots=True)
class DatasetTargetsRequest(AgentDataclassCliRequest):
    """The dataset scope ids an operation acts on."""

    scope_ids: tuple[str, ...]


@dataclass(frozen=True, slots=True)
class DatasetRunRequest(AgentDataclassCliRequest):
    """Datasets to compile and execute in one batch.

    ``runtime_observation_export_path`` (writable under the agent path policy)
    exports runtime evidence; ``runtime_observation_export_scope`` is
    ``values`` (full values) or ``outcomes`` (no array values).
    """

    scope_ids: tuple[str, ...]
    runtime_observation_export_path: str | None = None
    runtime_observation_export_scope: RuntimeObservationExportScopeName = (
        RuntimeObservationExportScopeName.VALUES
    )
    submit_timeout_ms: PositiveInteger | None = None
    """Bound on each execution submission; the transport default when unset."""
    wait_timeout_ms: PositiveInteger | None = None
    """Bound on the batch after submission; when it passes, the session
    force-stops the batch and publishes RunTimedOut."""

    def __post_init__(self) -> None:
        validate_annotated_dataclass(self)

    def submit_prepared_pipeline(self, client: object, prepared: object) -> object:
        """Submit ``prepared`` with this request's timeout, or the client default."""
        if self.submit_timeout_ms is None:
            return client.submit_prepared_pipeline(prepared)
        return client.submit_prepared_pipeline_with_timeout(
            prepared,
            timeout_ms=int(self.submit_timeout_ms),
        )


@dataclass(frozen=True, slots=True)
class StopExecutionRequest(AgentDataclassCliRequest):
    """Stop the running batch; ``force`` kills the execution server."""

    force: bool = False


@dataclass(frozen=True, slots=True)
class DatasetPipelineSourceRequest(AgentDataclassCliRequest):
    """Replace one dataset's pipeline with a complete PipelineDocument source."""

    scope_id: str
    pipeline_source: str


@dataclass(frozen=True, slots=True)
class SessionEventsRequest(AgentDataclassCliRequest):
    """Events published after ``after_sequence``, waiting up to the timeout."""

    after_sequence: int = 0
    timeout_seconds: float = 0.0


@dataclass(frozen=True, slots=True)
class SessionOperationResult:
    """What one operation did: completed, accepted (work continues) or rejected."""

    operation_id: str
    status: str
    target_scope_ids: tuple[str, ...] = ()
    event_sequence: int = 0
    errors: tuple[AgentError, ...] = ()
    warnings: tuple[AgentWarning, ...] = ()
    schema_version: str = SCHEMA_VERSION

    @property
    def accepted(self) -> bool:
        return not self.errors


@dataclass(frozen=True, slots=True)
class SessionEventSummary:
    sequence: int
    kind: str
    scope_id: str
    message: str


@dataclass(frozen=True, slots=True)
class SessionEventBatch:
    events: tuple[SessionEventSummary, ...]
    last_sequence: int
    errors: tuple[AgentError, ...] = ()
    schema_version: str = SCHEMA_VERSION


@dataclass(frozen=True, slots=True)
class OutputRelation:
    """Source/output relation of one row, from its path planning."""

    output_scope_id: str | None = None
    output_root: str | None = None
    source_scope_id: str | None = None
    source_root: str | None = None

    def resolve_source_scope(self, registry: Any) -> Any | None:
        """Resolve the source scope object when this relation points back to a source."""
        if self.source_scope_id is None:
            return None
        return registry.get_object(self.source_scope_id)


@dataclass(frozen=True, kw_only=True)
class DatasetExecutionLifecycleFields:
    """Shared initialization, compilation, execution id, and terminal status."""

    initialized: bool
    compiled: bool
    execution_id: str | None
    terminal_status: str | None


@dataclass(frozen=True, slots=True, kw_only=True)
class DatasetRowState(DatasetExecutionLifecycleFields, OutputRelation):
    """One dataset row as every client sees it."""

    scope_id: str
    name: str
    root: str
    pipeline_path: str | None
    selected: bool
    init_pending: bool
    compile_pending: bool
    execution_active: bool
    status_prefix: str
    orchestrator_state: str | None
    runtime_state: str | None
    runtime_percent: float | None
    queue_position: int | None
    debug_phase: str | None = None
    debug_session_id: str | None = None
    finished_execution_id: str | None = None
    """The dataset's latest finished ordinary execution (its evidence id)."""
    finished_execution_error: str | None = None
    """The server's error for that execution, when it did not complete."""
    scope_accent_color: str | None = None

    @property
    def queued(self) -> bool:
        return self.queue_position is not None

    @property
    def has_terminal_status(self) -> bool:
        return self.terminal_status is not None

    def for_row_overview_sections(self):
        """Handle row presence for PlateManagerStateSurfaceProvider.overview_sections."""
        if self.queue_position is not None:
            return 1
        return 0


@dataclass(frozen=True, slots=True)
class DatasetListState:
    """The session's dataset list."""

    rows: tuple[DatasetRowState, ...]
    selected_scope_ids: tuple[str, ...]
    execution_state: str
    available_operation_ids: tuple[str, ...] = ()
    event_sequence: int = 0
    schema_version: str = SCHEMA_VERSION


@dataclass(frozen=True, slots=True, kw_only=True)
class PipelineStepState(NamedStepDescriptorFields):
    step_scope_id: str | None
    index: int
    enabled: bool
    selected: bool
    dirty: bool
    default_diff: bool
    function_names: tuple[str, ...] = ()
    function_ids: tuple[str, ...] = ()


@dataclass(frozen=True, slots=True)
class PipelineStepsState:
    """The current dataset's pipeline steps."""

    scope_id: str | None
    pipeline_scope_id: str | None
    steps: tuple[PipelineStepState, ...] = field(default=())
    event_sequence: int = 0
    schema_version: str = SCHEMA_VERSION


@dataclass(frozen=True, slots=True)
class DatasetRequest(AgentDataclassCliRequest):
    """The one dataset an operation acts on."""

    scope_id: str


@dataclass(frozen=True, slots=True)
class PipelineStepTargetsRequest(AgentDataclassCliRequest):
    """Steps of one dataset's pipeline, by their ObjectState scope ids."""

    scope_id: str
    step_scope_ids: tuple[str, ...]


@dataclass(frozen=True, slots=True)
class PipelineFileRequest(AgentDataclassCliRequest):
    """Load one dataset's pipeline from a pipeline file (any registered format)."""

    scope_id: str
    path: str
