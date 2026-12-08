"""Shared nominal viewer protocol values for streaming visualizers."""

from __future__ import annotations

import logging
from abc import ABC, abstractmethod
from collections.abc import Mapping
from dataclasses import dataclass
from enum import Enum
from typing import Annotated, Self, TypeVar

from annotated_types import Gt, Le

from python_introspect import (
    JsonObject,
    dataclass_from_mapping,
    to_jsonable,
)
from openhcs.core.util.jsonable import Jsonable
from python_introspect.validation import validate_annotated_dataclass
from pydantic import StrictInt
from polystore.backend_registry import register_cleanup_callback

from openhcs.runtime.viewer.viewer_lifecycle import (
    _EXECUTION_OWNED_VIEWER_PROCESSES,
    ManagedViewerLifecycleMixin,
)
from zmqruntime.config import NonBlankString
from zmqruntime.streaming import VisualizerProcessManager
from zmqruntime.viewer_state import ViewerReuseAdmissionABC
from zmqruntime.viewer_protocol import (
    ViewerBatchContextWireField as ViewerBatchContextWireField,
)
from zmqruntime.viewer_protocol import (
    ViewerBatchMessageType as ViewerBatchMessageType,
)
from zmqruntime.viewer_protocol import (
    ViewerBatchWireField as ViewerBatchWireField,
)
from zmqruntime.viewer_protocol import (
    ViewerControlMessageType as ViewerControlMessageType,
)
from zmqruntime.viewer_protocol import (
    ViewerControlReplyHeader as ViewerControlReplyHeader,
)
from zmqruntime.viewer_protocol import (
    ViewerControlReplyPayload as ViewerControlReplyPayload,
)
from zmqruntime.viewer_protocol import (
    ViewerDeclaredWireValue,
    ViewerControlResponseField,
    ViewerTransportEndpoint,
)

from openhcs.core.config.streaming_config_factory import ViewerProcessLaunchConfig
from openhcs.runtime.viewer.viewer_controls import (
    ViewerIntensityWindowControlOptions as ViewerIntensityWindowControlOptions,
)
from openhcs.runtime.viewer.viewer_controls import (
    ViewerPayloadControlOptions as ViewerPayloadControlOptions,
)
from openhcs.runtime.viewer.viewer_controls import (
    ViewerPayloadProjectionOptions as ViewerPayloadProjectionOptions,
)
from openhcs.runtime.viewer.viewer_navigation_controls import (
    ViewerLayerIsolationControlOptions as ViewerLayerIsolationControlOptions,
    ViewerNavigationControlOptions as ViewerNavigationControlOptions,
)
ViewerOptionalT = TypeVar("ViewerOptionalT")

logger = logging.getLogger(__name__)
register_cleanup_callback(_EXECUTION_OWNED_VIEWER_PROCESSES.stop_all)


class ViewerFieldAbsent:
    """An omitted protocol field, distinct from JSON null, false and zero."""

    __slots__ = ()

    def __copy__(self) -> Self:
        return self

    def __deepcopy__(self, memo) -> Self:
        return self

    @classmethod
    def __get_pydantic_core_schema__(cls, source_type, handler):
        from pydantic_core import core_schema

        return core_schema.is_instance_schema(cls)

    @classmethod
    def __get_pydantic_json_schema__(cls, schema, handler):
        # Absence is legal only as an omitted field, never as a JSON value.
        return {"not": {}}


VIEWER_FIELD_ABSENT = ViewerFieldAbsent()


class ViewerProjectionRecord(ViewerDeclaredWireValue, Jsonable):
    """Declaration-derived descent and sparse wire projection for native records."""

    @classmethod
    def __get_pydantic_core_schema__(cls, source_type, handler):
        """Use original nested declaration descent before native validation."""
        from pydantic_core import core_schema

        def descend(value):
            if isinstance(value, Mapping):
                try:
                    return cls.from_wire_mapping(value)
                except TypeError as error:
                    raise ValueError(str(error)) from error
            return value

        return core_schema.no_info_before_validator_function(
            descend, super().__get_pydantic_core_schema__(source_type, handler),
        )

    def __post_init__(self) -> None:
        validate_annotated_dataclass(self)
        self.validate_record()

    def validate_record(self) -> None:
        """Cooperative capability validation terminates at the record owner."""

    @classmethod
    def from_wire_mapping(cls, payload: Mapping[str, object]) -> Self:
        return dataclass_from_mapping(cls, payload)

    def to_wire_mapping(self) -> JsonObject:
        return {
            name: value for name, value in super().to_wire_mapping().items()
            if value is not VIEWER_FIELD_ABSENT
        } | self.wire_overrides()

    def wire_overrides(self) -> JsonObject:
        """Independent capabilities project only their owned nested records."""
        return {}

    @staticmethod
    def optional(value: ViewerOptionalT | ViewerFieldAbsent) -> ViewerOptionalT | None:
        """Project an absent declaration to a nullable presentation value."""
        return None if value is VIEWER_FIELD_ABSENT else value

    def to_jsonable(self) -> JsonObject:
        return to_jsonable(self.to_wire_mapping())


@dataclass(frozen=True)
class ViewerNativeImageColorPresentation(ViewerProjectionRecord):
    """Native extensible colormap and blending names, not source channel identity."""

    colormap: NonBlankString
    blending: NonBlankString


@dataclass(frozen=True)
class ViewerImageColorControlOptions(ViewerProjectionRecord):
    route_key: NonBlankString
    presentation: ViewerNativeImageColorPresentation


@dataclass(frozen=True)
class ViewerNativeWindowGeometry(ViewerProjectionRecord):
    """Qt logical client geometry; actual screen acceptance belongs to native Qt."""

    x: StrictInt
    y: StrictInt
    width: Annotated[StrictInt, Gt(0), Le(16777215)]
    height: Annotated[StrictInt, Gt(0), Le(16777215)]


@dataclass(frozen=True)
class ViewerNativeWindowControlOptions(ViewerProjectionRecord):
    """Read, focus or position the exact already-running detached window."""

    geometry: ViewerNativeWindowGeometry | None = None
    focus: bool = False

    def apply_to(self, presentation: ViewerNativeWindowPresentation) -> None:
        """The declaration owns which requested native effects run and their order."""
        if self.geometry is not None:
            presentation.position(self.geometry)
        if self.focus:
            presentation.focus()


@dataclass(frozen=True)
class ViewerNativeWindowState(ViewerProjectionRecord):
    geometry: ViewerNativeWindowGeometry
    visible: bool
    active: bool
    minimized: bool

    def wire_overrides(self):
        return {**super().wire_overrides(), "geometry": self.geometry.to_wire_mapping()}


class ViewerNativeWindowPresentation(ABC):
    """A running viewer's detached native window: focus it, place it, read its state."""

    @abstractmethod
    def focus(self) -> None: ...

    @abstractmethod
    def position(self, geometry: ViewerNativeWindowGeometry) -> None: ...

    @abstractmethod
    def snapshot(self) -> ViewerNativeWindowState: ...


class ViewerLayerIsolationField(str, Enum):
    """Atomic layer-isolation response fields."""

    APPLIED = "applied"
    CHANGED_ROUTE_COUNT = "changed_route_count"
    MISSING_ROUTE_KEYS = "missing_route_keys"


@dataclass(frozen=True, kw_only=True)
class ViewerLayerRetirementResult(ViewerProjectionRecord):
    """One native retirement observation, projected into the agent envelope."""

    applied: bool = False
    retired_route_keys: tuple[str, ...] = ()
    remaining_route_keys: tuple[str, ...] = ()


class ViewerIntensityWindowField(str, Enum):
    """Route-global image intensity-window response fields."""

    ROUTE_KEY = "route_key"
    REQUESTED_PERCENTILES = "requested_percentiles"
    AXIS_INDICES = "axis_indices"
    RESOLVED_LIMITS = "resolved_limits"
    MATCHED_PAYLOAD_COUNT = "matched_payload_count"
    MATCHED_PAYLOAD_IDENTITIES = "matched_payload_identities"
    CONTRIBUTING_PAYLOAD_COUNT = "contributing_payload_count"
    CONTRIBUTING_PIXEL_COUNT = "contributing_pixel_count"


class ViewerLayerField(str, Enum):
    """Viewer layer-state response payload fields."""

    ROUTE_KEY = "route_key"
    PRODUCER_IDENTITIES = "producer_identities"
    TITLE = "title"
    MOUNTED = "mounted"
    ITEM_COUNT = "item_count"
    DATA_TYPES = "data_types"
    COMPONENT_VALUES = "component_values"
    PAYLOAD_SUMMARIES = "payload_summaries"
    AXIS_LABELS = "axis_labels"
    STACK_AXES = "stack_axes"
    AXIS_OFFSETS = "axis_offsets"
    SCALAR_LABELS = "scalar_labels"
    LABELS = "labels"
    COMPONENT_VALUE_COUNT = "component_value_count"
    COMPONENT_VALUES_TRUNCATED = "component_values_truncated"
    PAYLOAD_SUMMARY_COUNT = "payload_summary_count"
    PAYLOAD_SUMMARIES_TRUNCATED = "payload_summaries_truncated"
    AXIS_COMPONENT_VALUES = "axis_component_values"
    ROUTED_COMPONENT_VALUES = "routed_component_values"
    ROUTED_COMPONENT_COORDINATES = "routed_component_coordinates"
    DATA_SHAPE = "data_shape"
    NATIVE_TRANSFORM = "native_transform"
    NATIVE_INTENSITY = "native_intensity"
    VISIBLE = "visible"
    SELECTED = "selected"
    FEATURE_ROW_COUNT = "feature_row_count"
    SELECTED_DATA_INDICES = "selected_data_indices"
    PENDING_UPDATE = "pending_update"
    PAYLOADS = "payloads"


class ViewerDescriptorField(str, Enum):
    """Viewer descriptor payload fields."""

    TYPE = "type"
    TITLE = "title"


@dataclass(frozen=True, slots=True)
class ViewerProcessLaunchReuseCheck(ViewerReuseAdmissionABC):
    """Admit a new OpenHCS launch request inside atomic managed acquisition."""

    requested: ViewerProcessLaunchConfig

    def require_reusable(self, visualizer: VisualizerProcessManager) -> None:
        if not isinstance(visualizer, ManagedViewerLifecycleMixin):
            raise TypeError("OpenHCS reuse requires a managed OpenHCS lifecycle.")
        if not visualizer.matches_requested_process_launch(self.requested):
            raise RuntimeError(
                f"{visualizer.viewer_process_label} viewer on port "
                f"{visualizer.required_port} does not match the requested "
                f"process launch {self.requested!r}. The existing viewer is "
                "unchanged; explicitly request a fresh viewer to replace it."
            )
