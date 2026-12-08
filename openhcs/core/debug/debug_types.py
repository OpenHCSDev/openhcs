from __future__ import annotations

from abc import ABC
from dataclasses import dataclass
from enum import Enum
from typing import Any, ClassVar, Mapping, Self

import numpy as np
from metaclass_registry import AutoRegisterMeta
from zmqruntime.messages import ResponseType, TypedWireMessage, WireView

from openhcs.core.artifacts.kinds import ArtifactType
from openhcs.core.artifacts.plans import ArtifactPlan
from openhcs.core.debug.debug_view_models import DebugCursorFields, DebugViewModel
from openhcs.core.payload.runtime_plane_projection import (
    DebugValueFactProvider,
    RuntimePlaneAxisProjector,
    RuntimePlaneAxisValueProjection,
)


class DebugWorkerState(ABC, metaclass=AutoRegisterMeta):
    """Where one persistent debug worker stands; each state is a subclass."""

    __registry_key__ = "name"
    __skip_if_no_key__ = True
    __registry__: ClassVar[dict[str, type[DebugWorkerState]]] = {}

    name: ClassVar[str | None] = None

    @classmethod
    def handle_handle_wait_at_boundary(cls) -> bool:
        """Dispatch behavior for handle_wait_at_boundary."""
        return False


class RunningDebugWorker(DebugWorkerState):
    name = "running"


class PausedDebugWorker(DebugWorkerState):
    name = "paused"

    @classmethod
    def handle_handle_wait_at_boundary(cls) -> bool:
        return True


class StoppedDebugWorker(DebugWorkerState):
    name = "stopped"


@dataclass(frozen=True, kw_only=True)
class DebugCursor(DebugCursorFields):
    """Invocation-aware debug cursor."""

    @classmethod
    def from_invocation(
        cls,
        *,
        step_index: int,
        step_scope_id: str | None,
        invocation: CompiledFunctionInvocation,
        pattern_group_identity: str | None = None,
    ) -> DebugCursor:
        return cls(
            step_index=step_index,
            step_scope_id=step_scope_id,
            group_key=invocation.key.group_key,
            invocation_key=DebugCursor.invocation_key_text(invocation),
            pattern_group_identity=pattern_group_identity,
        )

    @staticmethod
    def invocation_key_text(invocation: CompiledFunctionInvocation) -> str:
        key = invocation.key
        return f"{key.group_key}:{key.position}:{key.function_name}"

    @staticmethod
    def invocation_key_parts_text(
        *,
        group_key: str,
        position: int,
        function_name: str,
    ) -> str:
        return f"{group_key}:{position}:{function_name}"

    def matches_invocation_key_parts(
        self,
        *,
        group_key: str,
        position: int,
        function_name: str,
    ) -> bool:
        if self.invocation_key is None:
            return False
        return (
            self.group_key == group_key
            and self.invocation_key
            == self.invocation_key_parts_text(
                group_key=group_key,
                position=position,
                function_name=function_name,
            )
        )

    def for_cursor_from_context(self):
        """Handle cursor presence for DebugSessionPanelText.from_context."""
        return f'step {self.step_index}' if self.step_scope_id is None else f'step {self.step_index} / {self.step_scope_id}'


@dataclass(frozen=True)
class DebugArtifactIdentity:
    """Stable logical identity for matching debug artifacts across replay runs."""

    name: str
    kind: type[ArtifactType]
    group_keys: tuple[str | None, ...] = (None,)
    producer_step_index: str | None = None
    producer_step_scope_id: str | None = None
    producer_step_name: str | None = None
    settings_digest: str | None = None

    @classmethod
    def from_artifact_plan(cls, plan: ArtifactPlan) -> DebugArtifactIdentity:
        output_plan = plan.handle_from_artifact_plan()
        return cls(
            name=plan.name,
            kind=plan.artifact_type,
            group_keys=plan.group_scope.keys,
            producer_step_index=(
                None if output_plan is None else output_plan.for_output_plan_from_artifact_plan()
            ),
            producer_step_scope_id=(
                None if output_plan is None else output_plan.producer_step_scope_id
            ),
            producer_step_name=(
                None if output_plan is None else output_plan.producer_step_name
            ),
            settings_digest=cls.settings_digest_for_plan(plan),
        )

    @staticmethod
    def settings_digest_for_plan(plan: ArtifactPlan) -> str | None:
        return plan.handle_settings_digest_for_plan()


@dataclass(frozen=True)
class DebugInvocationParameter:
    """JSON-safe parameter projection for one compiled function invocation."""

    name: str
    value_repr: str

    @classmethod
    def from_value(
        cls,
        *,
        name: str,
        value: object,
        plane_projector: RuntimePlaneAxisProjector | None = None,
    ) -> DebugInvocationParameter:
        """Project one bound call value without materializing or repr-ing payloads."""

        value_type = f"{type(value).__module__}.{type(value).__qualname__}"
        facts: list[str] = []
        projection_facts: tuple[str, ...] = ()
        projection: RuntimePlaneAxisValueProjection | None = None

        if isinstance(value, DebugValueFactProvider):
            facts, projection = value.debug_value_facts(plane_projector)
        elif isinstance(value, np.ndarray):
            facts = [f"shape={value.shape!r}", f"dtype={str(value.dtype)!r}"]
        elif isinstance(value, Enum):
            facts.append(f"member={value.name}")
        elif isinstance(value, str):
            facts.extend((f"value={value[:128]!r}", f"length={len(value)}"))
        elif value is None or isinstance(value, (int, float, bool)):
            facts.append(f"value={value!r}")
        elif isinstance(value, (Mapping, tuple, list, set, frozenset)):
            facts.append(f"item_count={len(value)}")

        if projection is not None:
            plane_coordinate = projection.plane_coordinate_label()
            projection_facts = (
                f"plane_axis={projection.axis.name!r}",
                f"plane_index={plane_coordinate}",
                f"axis_size={projection.axis_size}",
                f"source_alias_count={len(projection.source_aliases)}",
            )
        facts = [*projection_facts, *facts]

        value_text = value_type if not facts else f"{value_type}({', '.join(facts)})"
        if len(value_text) > 512:
            value_text = f"{value_text[:509]}..."
        return cls(name=name, value_repr=value_text)

    @classmethod
    def from_kwargs(
        cls,
        kwargs: Mapping[str, Any],
        *,
        plane_projector: RuntimePlaneAxisProjector | None = None,
    ) -> tuple[DebugInvocationParameter, ...]:
        return tuple(
            cls.from_value(
                name=str(name),
                value=value,
                plane_projector=plane_projector,
            )
            for name, value in sorted(kwargs.items(), key=lambda item: str(item[0]))
        )


@dataclass(frozen=True)
class DebugControlReplyStatus(WireView):
    """The envelope every debug control reply carries beside its fields."""

    status: ResponseType
    error: str | None = None


@dataclass(frozen=True)
class DebugControlResponse(WireView):
    """A successful debug control response: ``status: ok`` beside its fields."""

    def to_control_response(self) -> dict[str, Any]:
        return {"status": ResponseType.OK.value, **self.to_dict()}

    @classmethod
    def from_control_response(cls, payload: Mapping[str, Any]) -> Self:
        reply = DebugControlReplyStatus.from_dict(payload)
        if reply.status is not ResponseType.OK:
            raise RuntimeError(reply.error or str(dict(payload)))
        return cls.from_dict(payload)


@dataclass(frozen=True, kw_only=True)
class DebugSessionRequest(ABC):
    """Base request carrying a non-empty debug session id."""

    debug_session_id: str

    def __post_init__(self) -> None:
        self.validate_required_non_empty_values()

    @property
    def required_non_empty_values(self) -> tuple[tuple[str, str | None], ...]:
        return (("debug_session_id", self.debug_session_id),)

    def validate_required_non_empty_values(self) -> None:
        for field_name, value in self.required_non_empty_values:
            if not value:
                raise ValueError(f"{field_name} cannot be empty.")


@dataclass(frozen=True, kw_only=True)
class SnapshotStoreRefSnapshotStoreBackendMixin:
    """Shared snapshot_store_ref and snapshot_store_backend declarations."""

    snapshot_store_ref: str | None = None
    snapshot_store_backend: str | None = None


@dataclass(frozen=True)
class DebugSnapshotReadRequest(DebugSessionRequest, TypedWireMessage):
    """Control-channel request for reading one debug snapshot from the server."""

    wire_type: ClassVar[str] = "openhcs_debug_read_snapshot"

    snapshot_id: str
    snapshot_store_ref: str
    snapshot_store_backend: str | None = None

    @property
    def required_non_empty_values(self) -> tuple[tuple[str, str | None], ...]:
        return (
            ("debug_session_id", self.debug_session_id),
            ("snapshot_id", self.snapshot_id),
            ("snapshot_store_ref", self.snapshot_store_ref),
        )


@dataclass(frozen=True)
class DebugArtifactExportResponse(DebugControlResponse):
    """Control-channel response containing the server-side export path."""

    exported_ref: str


@dataclass(frozen=True)
class DebugRuntimeInspectionRequest(DebugSessionRequest, TypedWireMessage):
    """Control-channel request for a paused worker runtime inspection view."""

    wire_type: ClassVar[str] = "openhcs_debug_inspect_runtime"


@dataclass(frozen=True)
class DebugRuntimeInspectionResponse(DebugControlResponse):
    """Control-channel response containing a renderer-independent debug view."""

    view_model: DebugViewModel


@dataclass(frozen=True, kw_only=True)
class DebugSessionExecutionFieldsMixin(SnapshotStoreRefSnapshotStoreBackendMixin):
    """Shared debug session id, snapshot store, and selected source group fields."""

    debug_session_id: str
    selected_source_group: str | None = None


@dataclass(frozen=True)
class DebugStoreManifest:
    """The snapshots one debug session's store holds."""

    debug_session_id: str
    snapshot_ids: tuple[str, ...] = ()
