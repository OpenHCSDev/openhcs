"""Shared nominal viewer protocol values for streaming visualizers."""

from __future__ import annotations

import logging
import os
import platform
import re
import subprocess
import sys
import threading
import time
from abc import ABC, abstractmethod
from collections.abc import Callable, Iterable, Mapping, MutableMapping
from dataclasses import dataclass, field, replace
from enum import Enum
from pathlib import Path
from typing import TYPE_CHECKING, Annotated, ClassVar, Self, TypeAlias, TypeVar, cast

from annotated_types import Gt, Le

from metaclass_registry import AutoRegisterMeta
from python_introspect import (
    JsonObject,
    JsonScalar,
    JsonValue,
    dataclass_from_mapping,
    to_jsonable,
)
from openhcs.core.util.jsonable import Jsonable
from python_introspect.validation import validate_annotated_dataclass
from pydantic import StrictInt
from polystore.backend_registry import register_cleanup_callback
from polystore.streaming_constants import StreamingDataType
from openhcs.agent.dto.viewer_window_control_request import ViewerWindowControlRequest
from openhcs.mcp.client_registration import NameFailedMixin
from openhcs.runtime.viewer.viewer_component_coordinates import ViewerComponentMetadataPayload
from openhcs.runtime.viewer.viewer_contract_types import (
    ViewerControlResponse,
    ViewerPersistenceMode,
    ViewerSettlePhase,
    ViewerSettleProgress,
)
import zmq
from zmqruntime.process_launch import BackgroundProcessLaunchPolicy
from zmqruntime.client import EndpointProcessGroup, endpoint_process

_VIEWER_CONTROL_TRANSPORT_ERRORS: tuple[type[Exception], ...] = (
    zmq.ZMQError,
    OSError,
    TimeoutError,
    RuntimeError,
    ValueError,
    TypeError,
    KeyError,
)
from zmqruntime.config import NonBlankString, TransportMode, ZMQConfig
from zmqruntime.messages import (
    ControlRequestHeader,
    ControlMessageType,
    EndpointApplicationCompatibility,
    EndpointApplicationCompatibilityError,
    PongResponse,
)
from zmqruntime.streaming import StreamingVisualizerServer, VisualizerProcessManager
from zmqruntime.transport import resolve_transport_mode
from zmqruntime.timeouts import OperationDeadline
from zmqruntime.viewer_state import ViewerReuseAdmissionABC
from openhcs.runtime.runtime_util.import_authority import (
    OpenHCSRuntimeImportAuthority,
)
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
    ViewerSourceSpatialDomainPayload,
    ViewerControlResponseField,
    ViewerTransportEndpoint,
)

from openhcs.core.source.source_metadata import SourceVoxelSpacing
from openhcs.core.execution.execution_visualizer import ExecutionVisualizerABC
from openhcs.core.config.streaming_config_declarations import ViewerFamily
from openhcs.core.config.streaming_config_factory import (
    StreamingViewerRuntimeConfig,
    ViewerProcessLaunchConfig,
)
from openhcs.core.util.xdg_paths import get_openhcs_log_dir
from openhcs.runtime.viewer.viewer_controls import (
    ViewerIntensityWindowControlOptions as ViewerIntensityWindowControlOptions,
)
from openhcs.runtime.viewer.viewer_controls import (
    ViewerLayerIsolationControlOptions as ViewerLayerIsolationControlOptions,
)
from openhcs.runtime.viewer.viewer_controls import (
    ViewerNavigationControlOptions as ViewerNavigationControlOptions,
)
from openhcs.runtime.viewer.viewer_controls import (
    ViewerPayloadControlOptions as ViewerPayloadControlOptions,
)
from openhcs.runtime.viewer.viewer_controls import (
    ViewerPayloadProjectionOptions as ViewerPayloadProjectionOptions,
)
from openhcs.runtime.viewer.viewer_controls import (
    ViewerScalar,
    ViewerShapePayloadProjection,
    ViewerStateControlOptions,
)
from openhcs.runtime.zmq.zmq_application import OPENHCS_ENDPOINT_APPLICATION

ViewerComponentValue: TypeAlias = ViewerScalar | tuple[ViewerScalar, ...]
NaturalTokenKey: TypeAlias = tuple[int, int | str]
NaturalTextKey: TypeAlias = tuple[NaturalTokenKey, ...]
ComponentValueSortKey: TypeAlias = tuple[int, int | float | NaturalTextKey, str, str]
ComponentTupleSortKey: TypeAlias = tuple[ComponentValueSortKey, ...]
ViewerLaunchLiteral: TypeAlias = str | int | float | bool | None
ViewerOptionalT = TypeVar("ViewerOptionalT")

logger = logging.getLogger(__name__)
_EXECUTION_OWNED_VIEWER_PROCESSES = EndpointProcessGroup()
register_cleanup_callback(_EXECUTION_OWNED_VIEWER_PROCESSES.stop_all)


class SettlementRunning(ViewerSettlePhase):
    name = "running"

    @classmethod
    def handle_begin_next(cls, owner):
        if owner.active_route is not None:
            raise RuntimeError(f'Napari settlement route {owner.active_route!r} is already active.')
        route_key, update = owner.updates[owner.completed_update_count]
        owner.active_route = route_key
        owner.active_route_work_unit_count = 0
        owner.active_route_work_unit_active = False
        return (route_key, update)

    @classmethod
    def require_not_running_for_retirement(cls, *, requested: bool) -> None:
        if requested:
            raise RuntimeError("Cannot retire layers during active settlement.")

    @classmethod
    def require_not_running_for_pending_update(cls) -> None:
        raise RuntimeError(
            "Cannot queue a Napari layer update while settlement is active."
        )

    @classmethod
    def advance_settlement_progress(cls, display_pipeline) -> None:
        display_pipeline.settlement_progress()


class SettlementFailed(NameFailedMixin, ViewerSettlePhase):
    pass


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


@dataclass(frozen=True, kw_only=True)
class ViewerArrayStatistics(ViewerProjectionRecord):
    shape: tuple[StrictInt, ...] | ViewerFieldAbsent = VIEWER_FIELD_ABSENT
    dtype: str | ViewerFieldAbsent = VIEWER_FIELD_ABSENT
    size: StrictInt | ViewerFieldAbsent = VIEWER_FIELD_ABSENT
    nonzero_count: StrictInt | ViewerFieldAbsent = VIEWER_FIELD_ABSENT
    min: JsonScalar | ViewerFieldAbsent = VIEWER_FIELD_ABSENT
    max: JsonScalar | ViewerFieldAbsent = VIEWER_FIELD_ABSENT
    nonzero_min_coordinate: tuple[StrictInt, ...] | ViewerFieldAbsent = VIEWER_FIELD_ABSENT
    nonzero_max_coordinate: tuple[StrictInt, ...] | ViewerFieldAbsent = VIEWER_FIELD_ABSENT
    nonzero_example_coordinates: tuple[tuple[StrictInt, ...], ...] | ViewerFieldAbsent = VIEWER_FIELD_ABSENT
    nonzero_coordinate_omission_reason: str | ViewerFieldAbsent = VIEWER_FIELD_ABSENT

    @property
    def known_nonzero_count(self) -> int | None:
        return self.optional(self.nonzero_count)

    def require_positive_shape(self, *, rank: int) -> tuple[int, ...]:
        if self.shape is VIEWER_FIELD_ABSENT:
            raise ValueError("Array evidence requires an explicit shape.")
        if len(self.shape) != rank:
            raise ValueError(f"Array evidence requires exactly {rank} axes.")
        if min(self.shape, default=0) <= 0:
            raise ValueError("Array evidence requires positive axis extents.")
        return self.shape


@dataclass(frozen=True, kw_only=True)
class ViewerShapeCoordinateBounds(ViewerProjectionRecord):
    """The wire result of the original ShapeCoordinateBounds algorithm."""

    min_yx: tuple[float, float]
    max_yx: tuple[float, float]
    coordinate_count: StrictInt


@dataclass(frozen=True, kw_only=True)
class ViewerShapeStatistics(ViewerProjectionRecord):
    item_count: StrictInt | ViewerFieldAbsent = VIEWER_FIELD_ABSENT
    shape_payload_count: StrictInt | ViewerFieldAbsent = VIEWER_FIELD_ABSENT
    missing_source_spatial_shape_count: StrictInt | ViewerFieldAbsent = VIEWER_FIELD_ABSENT
    shape_coordinate_count: StrictInt | ViewerFieldAbsent = VIEWER_FIELD_ABSENT
    shape_out_of_source_bounds_count: StrictInt | ViewerFieldAbsent = VIEWER_FIELD_ABSENT
    shape_coordinate_bounds_yx: ViewerShapeCoordinateBounds | ViewerFieldAbsent = VIEWER_FIELD_ABSENT

    def returned_member_count(self, returned_count: int) -> int:
        return (returned_count if self.shape_payload_count is VIEWER_FIELD_ABSENT
                else self.shape_payload_count)

    def wire_overrides(self) -> JsonObject:
        overrides = super().wire_overrides()
        if self.shape_coordinate_bounds_yx is not VIEWER_FIELD_ABSENT:
            overrides["shape_coordinate_bounds_yx"] = self.shape_coordinate_bounds_yx.to_wire_mapping()
        return overrides


@dataclass(frozen=True, kw_only=True)
class ViewerSourceSpatialSummary(ViewerProjectionRecord):
    source_voxel_spacing: SourceVoxelSpacing | None | ViewerFieldAbsent = VIEWER_FIELD_ABSENT

    spatial_origin_yx: tuple[StrictInt, StrictInt] | None | ViewerFieldAbsent = VIEWER_FIELD_ABSENT
    source_spatial_shape_yx: tuple[StrictInt, StrictInt] | None | ViewerFieldAbsent = VIEWER_FIELD_ABSENT

    @property
    def voxel_spacing(self) -> SourceVoxelSpacing:
        """Retain declared calibration, with unspecified spacing for legacy records."""
        return self.optional(self.source_voxel_spacing) or SourceVoxelSpacing()

    @property
    def source_domain(self) -> ViewerSourceSpatialDomainPayload:
        return ViewerSourceSpatialDomainPayload(
            origin_yx=self.optional(self.spatial_origin_yx),
            source_shape_yx=self.optional(self.source_spatial_shape_yx),
        )

    def require_uncropped_source_shape(self) -> tuple[int, int]:
        domain = self.source_domain
        if domain.origin_yx != (0, 0):
            raise ValueError("Image record requires explicit uncropped pixel placement.")
        return domain.required_source_shape_yx(source_label="image record")

@dataclass(frozen=True, kw_only=True)
class ViewerAggregateComponentSummary(ViewerProjectionRecord):
    aggregate_component_values: Mapping[str, tuple[ViewerComponentValue, ...]] | None | ViewerFieldAbsent = VIEWER_FIELD_ABSENT

    @property
    def aggregate_values(self) -> Mapping[str, tuple[ViewerComponentValue, ...]]:
        return self.optional(self.aggregate_component_values) or {}

    def validate_record(self) -> None:
        super().validate_record()
        if any(not values for values in self.aggregate_values.values()):
            raise ValueError("Viewer aggregate component domains must not be empty.")

    def require_plane_components(self) -> Mapping[str, tuple[ViewerComponentValue, ...]]:
        if self.aggregate_component_values is VIEWER_FIELD_ABSENT or self.aggregate_component_values is None:
            raise ValueError("Image record requires its explicit plane component domain.")
        return self.aggregate_component_values


@dataclass(frozen=True, kw_only=True)
class ViewerPayloadSummary(
    ViewerAggregateComponentSummary, ViewerSourceSpatialSummary,
    ViewerShapeStatistics, ViewerArrayStatistics,
):
    """One original native summary; no agent-side mirror or raw-map carrier."""

    data_type: str | ViewerFieldAbsent = VIEWER_FIELD_ABSENT
    path: str | ViewerFieldAbsent = VIEWER_FIELD_ABSENT
    components: JsonObject | ViewerFieldAbsent = VIEWER_FIELD_ABSENT
    payload_type: str | ViewerFieldAbsent = VIEWER_FIELD_ABSENT

    def coordinate_components(self) -> Mapping[str, ViewerComponentValue]:

        if self.components is VIEWER_FIELD_ABSENT:
            raise ValueError("Viewer payload summary missing components.")
        return ViewerComponentMetadataPayload.component_map(
            self.components, context="viewer payload summary",
        )

    @property
    def component_labels(self) -> tuple[str, ...]:
        return tuple(self.optional(self.components) or {})

    def require_full_image_window(self) -> None:
        try:
            shape = self.require_positive_shape(rank=3)
            source_shape = self.require_uncropped_source_shape()
        except ValueError as error:
            raise ValueError("Image record requires an explicit full three-axis image window.") from error
        if source_shape != shape[-2:]:
            raise ValueError("Image record requires an explicit full three-axis image window.")

    @property
    def full_image_plane_count(self) -> int:
        self.require_full_image_window()
        return self.shape[0]


@dataclass(frozen=True, kw_only=True)
class ViewerArrayValueSummary(ViewerArrayStatistics):
    """The original bounded sampler's result, including explicit omission."""

    requested: bool | ViewerFieldAbsent = VIEWER_FIELD_ABSENT
    included: bool | ViewerFieldAbsent = VIEWER_FIELD_ABSENT
    omitted_reason: str | ViewerFieldAbsent = VIEWER_FIELD_ABSENT
    max_array_elements: StrictInt | ViewerFieldAbsent = VIEWER_FIELD_ABSENT
    slice_ranges: tuple[tuple[StrictInt, StrictInt], ...] | ViewerFieldAbsent = VIEWER_FIELD_ABSENT
    requested_slice_ranges: tuple[tuple[StrictInt, StrictInt], ...] | ViewerFieldAbsent = VIEWER_FIELD_ABSENT

    @property
    def protocol_supported(self) -> bool:
        return self.requested is not VIEWER_FIELD_ABSENT

    @property
    def sample_included(self) -> bool:
        return self.included is True

    @property
    def shape_element_count(self) -> int | None:
        shape = self.optional(self.shape)
        if not shape or any(value < 0 for value in shape):
            return None
        count = 1
        for value in shape:
            count *= value
        return count

    def format_rerun_elements(self, prefix: str) -> str:
        """Format the shape element count with ``prefix`` when known."""
        count = self.shape_element_count
        if count is None:
            return ""
        return f"{prefix}{count}"

    def presentation_omission(
        self, *, include_requested: bool | None
    ) -> ViewerArraySampleOmission:
        reason = self.optional(self.omitted_reason)
        if reason is None:
            return NoArraySampleOmission()
        if reason == "max_array_elements_exceeded":
            if include_requested is False and self.max_array_elements == 0:
                return ArrayValuesNotRequestedOmission()
            return MaxArrayElementsExceededOmission()
        return OtherArraySampleOmission(reason=reason)


class ViewerArraySampleOmission(ABC):
    """Nominal presentation omission state for sampled viewer arrays."""

    @property
    def reason_text(self) -> str:
        return ""

    def rerun_hint(self, summary: ViewerArrayValueSummary) -> str:
        del summary
        return ""


@dataclass(frozen=True, slots=True)
class NoArraySampleOmission(ViewerArraySampleOmission):
    """Array values were not omitted."""


@dataclass(frozen=True, slots=True)
class ArrayValuesNotRequestedOmission(ViewerArraySampleOmission):
    """Array values were omitted because the caller did not request them."""

    @property
    def reason_text(self) -> str:
        return " reason=array_values_not_requested"

    def rerun_hint(self, summary: ViewerArrayValueSummary) -> str:
        return " rerun_with=--include-array-values" + summary.format_rerun_elements(
            " --max-array-elements "
        )


@dataclass(frozen=True, slots=True)
class MaxArrayElementsExceededOmission(ViewerArraySampleOmission):
    """Array values exceeded the caller's element cap."""

    @property
    def reason_text(self) -> str:
        return " reason=max_array_elements_exceeded"

    def rerun_hint(self, summary: ViewerArrayValueSummary) -> str:
        return summary.format_rerun_elements(" rerun_max_elements=")


@dataclass(frozen=True, slots=True)
class OtherArraySampleOmission(ViewerArraySampleOmission):
    """Opaque omission reason reported by the viewer server."""

    reason: str

    @property
    def reason_text(self) -> str:
        return f" reason={self.reason}" if self.reason else ""


@dataclass(frozen=True, kw_only=True)
class ViewerPayloadContent(ViewerProjectionRecord):
    """Shared content on the original native payload and its sample projection."""

    data_type: str
    path: str
    components: JsonObject
    axis_indices: tuple[StrictInt, ...] = ()
    aggregate_axis_indices: tuple[StrictInt, ...] = ()
    summary: ViewerPayloadSummary = field(default_factory=ViewerPayloadSummary)
    array_values: tuple[JsonValue, ...] = ()
    array_value_summary: ViewerArrayValueSummary = field(default_factory=ViewerArrayValueSummary)

    @classmethod
    def image_payloads(
        cls, payloads: Iterable[ViewerPayloadContent]
    ) -> tuple[ViewerPayloadContent, ...]:
        return tuple(
            payload
            for payload in payloads
            if payload.data_type == StreamingDataType.IMAGE.value
        )

    def wire_overrides(self) -> JsonObject:
        return super().wire_overrides() | {
            "summary": self.summary.to_wire_mapping(),
            "array_value_summary": self.array_value_summary.to_wire_mapping(),
        }


@dataclass(frozen=True, kw_only=True)
class ViewerPayloadRecord(ViewerPayloadContent):
    route_key: str
    shape_payloads: tuple[JsonObject, ...] = ()

    @property
    def roi_payload_records(self) -> tuple[Self, ...]:
        """Contribute ROI records through an inherited producer capability hook."""
        return (self,) if self.data_type == StreamingDataType.SHAPES.value else ()


class ViewerControlField(str, Enum):
    """Application-specific viewer control response payload fields."""

    SNAPSHOT = "snapshot"
    VIEWER = "viewer"
    RESOURCE = "resource"
    WIDTH = "width"
    HEIGHT = "height"
    LAYERS = "layers"
    LAYER_COUNT = "layer_count"
    ACTIVE_DIMENSION_LABEL_ROUTE = "active_dimension_label_route"
    VIEWER_NDIM = "viewer_ndim"
    CURRENT_STEP = "current_step"
    AXIS_LABELS = "axis_labels"
    NATIVE_VIEWPORT = "native_viewport"
    NATIVE_IMAGE_COLOR = "native_image_color"
    NATIVE_WINDOW = "native_window"
    NATIVE_DIMENSIONS = "native_dimensions"
    RETIREMENT = "retirement"
    COMPONENT_GROUP_COUNT = "component_group_count"
    COMPONENT_ITEM_COUNT = "component_item_count"
    PROCESS_LAUNCH = "process_launch"


class OpenHCSViewerControlMessageType(str, Enum):
    """OpenHCS-owned viewer control messages beyond the transport protocol."""

    PROCESS_LAUNCH = "process_launch"
    MEASURE_POLYLINE = "measure_polyline"
    MEASURE_REGION = "measure_region"
    IMAGE_COLOR = "image_color"
    WINDOW_PRESENTATION = "window_presentation"
    RETIRE_LAYERS = "retire_layers"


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


class ViewerPayloadField(str, Enum):
    """Viewer layer payload-record response fields."""

    ROUTE_KEY = "route_key"
    DATA_TYPE = "data_type"
    PATH = "path"
    COMPONENTS = "components"
    AXIS_INDICES = "axis_indices"
    AGGREGATE_AXIS_INDICES = "aggregate_axis_indices"
    SUMMARY = "summary"
    ARRAY_VALUES = "array_values"
    ARRAY_VALUE_SUMMARY = "array_value_summary"
    SHAPE_PAYLOADS = "shape_payloads"


class ViewerDescriptorField(str, Enum):
    """Viewer descriptor payload fields."""

    TYPE = "type"
    TITLE = "title"


@dataclass(frozen=True, slots=True)
class ViewerFamilyIdentity:
    """Inherited viewer identity for runtime protocol records."""

    viewer_family: type[ViewerFamily]


class ViewerComponentValueOrdering:
    """ordering for viewer component values and stack coordinates."""

    NATURAL_TOKEN_PATTERN = re.compile(r"(\d+)")
    INTEGER_PATTERN = re.compile(r"^[+-]?\d+$")
    FLOAT_PATTERN = re.compile(r"^[+-]?(?:\d+(?:\.\d*)?|\.\d+)$")

    @classmethod
    def key(cls, value: ViewerComponentValue) -> ComponentValueSortKey:
        numeric_value = cls.numeric_value(value)
        if numeric_value is not None:
            return (0, numeric_value, type(value).__name__, str(value))

        text = str(value)
        return (1, cls.natural_text_key(text), type(value).__name__, text)

    @classmethod
    def tuple_key(
        cls, values: tuple[ViewerComponentValue, ...]
    ) -> ComponentTupleSortKey:
        return tuple(cls.key(value) for value in values)

    @classmethod
    def numeric_value(cls, value: ViewerComponentValue) -> int | float | None:
        if isinstance(value, bool):
            return None
        if isinstance(value, int):
            return value
        if isinstance(value, float):
            return value
        if not isinstance(value, str):
            return None

        text = value.strip()
        if not text:
            return None
        if cls.INTEGER_PATTERN.fullmatch(text):
            return int(text)
        if cls.FLOAT_PATTERN.fullmatch(text):
            return float(text)
        return None

    @classmethod
    def natural_text_key(cls, text: str) -> NaturalTextKey:
        return tuple(
            (0, int(token)) if token.isdecimal() else (1, token.casefold())
            for token in cls.NATURAL_TOKEN_PATTERN.split(text)
            if token
        )


class CurrentValuePresence(ABC):
    """Presence family for current_value in QtPlatformName.resolve_interactive_viewer_platform."""

    @abstractmethod
    def for_current_value_resolve_interactive_viewer_platform(self, default, owner: type[QtPlatformName]):
        """Apply current_value presence in QtPlatformName.resolve_interactive_viewer_platform."""
        ...

    @classmethod
    def from_optional(cls, value: str | None) -> CurrentValuePresence:
        return AbsentCurrentValuePresence() if value is None else HeldCurrentValuePresence(value)


@dataclass(frozen=True)
class AbsentCurrentValuePresence(CurrentValuePresence):
    """Absent `CurrentValuePresence` carrying no value."""

    def for_current_value_resolve_interactive_viewer_platform(self, default, owner: type[QtPlatformName]):
        return default


@dataclass(frozen=True)
class HeldCurrentValuePresence(CurrentValuePresence):
    """Held `CurrentValuePresence` carrying its present value."""

    value: str

    def for_current_value_resolve_interactive_viewer_platform(self, default, owner: type[QtPlatformName]):
        try:
            current_platform = owner(self.value)
        except ValueError:
            return None
        return current_platform.interactive_viewer_platform(default)


class QtPlatformName(Enum):
    """Qt platform plugin names used by detached viewer processes."""

    COCOA = ("cocoa", True)
    XCB = ("xcb", True)
    OFFSCREEN = ("offscreen", False)

    def __new__(
        cls,
        value: str,
        supports_interactive_viewer: bool,
    ) -> Self:
        member = object.__new__(cls)
        member._value_ = value
        member.supports_interactive_viewer = supports_interactive_viewer
        return member

    def interactive_viewer_platform(
        self,
        default: Self | None,
    ) -> Self | None:
        """Resolve this declared plugin for an interactive viewer launch."""

        return self if self.supports_interactive_viewer else default

    @classmethod
    def resolve_interactive_viewer_platform(
        cls,
        current_value: CurrentValuePresence,
        default: Self | None,
    ) -> Self | None:
        """Resolve a declared Qt plugin without replacing unknown plugins."""

        return current_value.for_current_value_resolve_interactive_viewer_platform(default, cls)


class ViewerProcessPlatform(Enum):
    """Host platform family for detached viewer launch behavior."""

    WINDOWS = ("win32", None, None, {})
    DARWIN = ("Darwin", "Darwin", QtPlatformName.COCOA, {})
    LINUX = (
        "Linux",
        "Linux",
        QtPlatformName.XCB,
        {
            "QT_X11_NO_MITSHM": "1",
            "vblank_mode": "0",
        },
    )
    OTHER = ("other", None, None, {})

    def __new__(
        cls,
        value: str,
        system_name: str | None,
        qpa_platform: QtPlatformName | None,
        always_set: Mapping[str, str],
    ) -> ViewerProcessPlatform:
        member = object.__new__(cls)
        member._value_ = value
        member.system_name = system_name
        member.qpa_platform = qpa_platform
        member.always_set = dict(always_set)
        return member

    @classmethod
    def current(cls) -> ViewerProcessPlatform:
        if sys.platform == cls.WINDOWS.value:
            return cls.WINDOWS
        system_name = platform.system()
        for platform_family in cls:
            if platform_family.system_name == system_name:
                return platform_family
        return cls.OTHER

    def qt_environment_policy(self) -> ViewerQtPlatformEnvironmentPolicy:
        return ViewerQtPlatformEnvironmentPolicy(
            qpa_platform=self.qpa_platform,
            always_set=self.always_set,
        )


class ViewerLaunchSession(ABC):
    """Where a detached viewer's graphical session comes from; each source is a subclass."""

    graphical: ClassVar[bool] = True
    """A graphical session is available to the child process."""


class InheritedGraphicalSession(ViewerLaunchSession):
    """The launching process already owns a GUI session."""


class ProjectedGraphicalSession(ViewerLaunchSession):
    """A graphical environment validated by its owner is carried to the child."""


class HeadlessSession(ViewerLaunchSession):
    """No graphical session is available."""

    graphical = False


@dataclass(frozen=True, slots=True)
class ViewerLaunchContext:
    """Typed graphical-session context consumed by detached viewer launch."""

    session: type[ViewerLaunchSession]
    environment_overlay: Mapping[str, str] = field(default_factory=dict)
    environment_unset_keys: tuple[str, ...] = ()

    def __post_init__(self) -> None:
        object.__setattr__(
            self,
            "environment_overlay",
            dict(self.environment_overlay),
        )
        object.__setattr__(
            self,
            "environment_unset_keys",
            tuple(self.environment_unset_keys),
        )

    @classmethod
    def inherited_graphical_session(cls) -> ViewerLaunchContext:
        """Declare that the launching process already owns a GUI session."""
        return cls(InheritedGraphicalSession)

    @classmethod
    def projected_graphical_session(
        cls,
        environment: Mapping[str, str],
    ) -> ViewerLaunchContext:
        """Carry a graphical environment already validated by its owner."""

        environment_overlay = dict(environment)
        qpa_platform = environment_overlay.get("QT_QPA_PLATFORM")
        environment_unset_keys: tuple[str, ...] = ()
        if qpa_platform == QtPlatformName.OFFSCREEN.value:
            environment_overlay.pop("QT_QPA_PLATFORM")
            environment_unset_keys = ("QT_QPA_PLATFORM",)
        return cls(
            ProjectedGraphicalSession,
            environment_overlay,
            environment_unset_keys,
        )

    @classmethod
    def headless(cls) -> ViewerLaunchContext:
        """Declare that no authoritative graphical session is available."""
        return cls(HeadlessSession)

    @property
    def graphical_session_available(self) -> bool:
        return self.session.graphical

    def child_environment(
        self,
        base_environment: Mapping[str, str],
    ) -> dict[str, str]:
        """Overlay projected GUI values onto the launching process environment."""
        environment = dict(base_environment)
        for key in self.environment_unset_keys:
            environment.pop(key, None)
        environment.update(self.environment_overlay)
        return environment


@dataclass(slots=True)
class ViewerGraphicalSessionUnavailableError(RuntimeError):
    """Raised before spawn when a detached interactive viewer has no GUI session."""

    viewer_family: type[ViewerFamily]
    port: int

    def __str__(self) -> str:
        return (
            f"Cannot launch detached {self.viewer_family.display_name} viewer on port "
            f"{self.port}: no authoritative graphical session is available."
        )


class PayloadPresence(ABC):
    """Presence family for payload in FijiPayloadKind.from_payload."""

    def for_payload_from_payload(self, owner: type[FijiPayloadKind]) -> FijiPayloadKind | None:
        """Apply payload presence in FijiPayloadKind.from_payload."""
        pass

    @classmethod
    def from_optional(cls, value: str | None) -> PayloadPresence:
        return AbsentPayloadPresence() if value is None else HeldPayloadPresence(value)


@dataclass(frozen=True)
class AbsentPayloadPresence(PayloadPresence):
    """Absent `PayloadPresence` carrying no value."""


@dataclass(frozen=True)
class HeldPayloadPresence(PayloadPresence):
    """Held `PayloadPresence` carrying its present value."""

    value: str

    def for_payload_from_payload(self, owner: type[FijiPayloadKind]) -> FijiPayloadKind | None:
        wire_value = str(self.value)
        for kind in owner:
            if kind.wire_value == wire_value:
                return kind
        return None


class FijiPayloadKind(Enum):
    """Payload strings sent to the Fiji viewer process."""

    IMAGE = ("image", StreamingDataType.IMAGE, True)
    ROIS = ("rois", StreamingDataType.ROIS, False)

    def __init__(
        self,
        wire_value: str,
        streaming_data_type: StreamingDataType,
        uses_shared_memory: bool,
    ) -> None:
        self.wire_value = wire_value
        self.streaming_data_type = streaming_data_type
        self.uses_shared_memory = uses_shared_memory

    @classmethod
    def from_payload(cls, payload: PayloadPresence) -> FijiPayloadKind | None:
        return payload.for_payload_from_payload(cls)


def viewer_lifecycle_registry_key(
    name: str,
    cls: type,
) -> str:
    """Derive the lifecycle registry key from the declared detached entrypoint."""
    del name
    try:
        entrypoint = cast(
            DetachedViewerServerEntrypointSpec,
            cls.detached_server_entrypoint,
        )
    except AttributeError as exc:
        raise TypeError(
            f"{cls.__name__} must declare detached_server_entrypoint to register "
            "as a managed viewer lifecycle."
        ) from exc
    return entrypoint.viewer_family.wire_value


@dataclass(frozen=True, slots=True, kw_only=True)
class ViewerServerLaunchRequest:
    """Shared launch request fields for OpenHCS viewer server processes."""

    port: int
    log_file_path: str | None = None
    transport_mode: TransportMode = TransportMode.IPC
    process_launch: ViewerProcessLaunchConfig = field(
        default_factory=ViewerProcessLaunchConfig
    )


class OpenHCSViewerServerABC(StreamingVisualizerServer):
    """Viewer server whose heartbeat derives OpenHCS application identity."""

    def _create_pong_response(self) -> PongResponse:
        return replace(
            super()._create_pong_response(),
            application=OPENHCS_ENDPOINT_APPLICATION,
        )


@dataclass(frozen=True, slots=True)
class NapariViewerServerRequest(ViewerServerLaunchRequest):
    """Nominal launch request consumed by the Napari viewer server."""

    viewer_title: str
    replace_layers: bool = False


@dataclass(frozen=True, slots=True)
class ViewerRuntimeEndpoint:
    """OpenHCS viewer endpoint projected onto zmqruntime primitives."""

    transport: ViewerTransportEndpoint
    config: ZMQConfig

    @property
    def mode(self) -> TransportMode:
        return resolve_transport_mode(self.transport.transport_mode)

    @property
    def control_port(self) -> int:
        return self.transport.control_port(self.config)

    def data_url(self) -> str:
        return self.transport.data_url(self.config)

    def control_url(self) -> str:
        return self.transport.control_url(self.config)

    def in_use(self) -> bool:
        """Return whether either endpoint in this data/control pair is bound."""

        return bool(self.transport.occupied_ports(self.config))

    def remove_stale_addresses(self) -> tuple[int, ...]:
        """Remove pair addresses proven stale by the transport declaration."""

        return tuple(sorted(self.transport.cleanup_stale_addresses(self.config)))

    def wait_until_released(
        self,
        *,
        timeout: float,
        poll_interval: float = 0.1,
    ) -> bool:
        deadline = time.monotonic() + timeout
        while self.in_use() and time.monotonic() < deadline:
            time.sleep(poll_interval)
        return not self.in_use()

    def ping(
        self,
        *,
        timeout_ms: int,
        require_ready: bool,
    ) -> bool:
        from zmqruntime.transport import ping_control_port

        return ping_control_port(
            self.transport.port,
            self.mode,
            host=self.transport.host,
            config=self.config,
            timeout_ms=timeout_ms,
            require_ready=require_ready,
        )

    def heartbeat(self, *, timeout_ms: int) -> PongResponse | None:
        """Return the endpoint heartbeat without discarding its identity."""

        return self.transport.ping(
            self.config,
            timeout_ms=timeout_ms,
        )

    def application_compatibility(
        self,
        *,
        timeout_ms: int,
        require_ready: bool = True,
    ) -> EndpointApplicationCompatibility:
        """Compare a reachable viewer with the local OpenHCS declaration."""

        heartbeat = self.heartbeat(timeout_ms=timeout_ms)
        if heartbeat is None:
            raise RuntimeError(
                f"Viewer endpoint on port {self.transport.port} did not answer its "
                "compatibility handshake."
            )
        if require_ready and not heartbeat.ready:
            raise RuntimeError(
                f"Viewer endpoint on port {self.transport.port} is not ready."
            )

        return OPENHCS_ENDPOINT_APPLICATION.compatibility_with(heartbeat.application)

    def wait_ready(self, *, timeout: float, require_ready: bool = True) -> bool:
        from zmqruntime.transport import wait_for_server_ready

        return wait_for_server_ready(
            self.transport.port,
            self.mode,
            host=self.transport.host,
            config=self.config,
            timeout=timeout,
            require_ready=require_ready,
        )

    def force_release_addresses(self) -> None:
        """Release both local viewer addresses through their transport owner."""

        self.transport.force_release_local_addresses(self.config)


@dataclass(frozen=True, slots=True)
class DetachedViewerPythonExpression:
    """One expression allowed in generated detached-viewer Python."""

    source: str

    @classmethod
    def literal(cls, value: ViewerLaunchLiteral) -> DetachedViewerPythonExpression:
        return cls(repr(value))

    @classmethod
    def symbol(cls, name: str) -> DetachedViewerPythonExpression:
        if not name.isidentifier():
            raise ValueError(
                f"Detached viewer symbol is not a valid identifier: {name!r}"
            )
        return cls(name)


@dataclass(frozen=True, slots=True)
class DetachedViewerPythonArguments:
    """Nominal argument list for detached-viewer entrypoint code generation."""

    expressions: tuple[DetachedViewerPythonExpression, ...] = ()

    @classmethod
    def from_literals(
        cls,
        *values: ViewerLaunchLiteral,
    ) -> DetachedViewerPythonArguments:
        return cls(
            tuple(DetachedViewerPythonExpression.literal(value) for value in values)
        )

    def append(
        self,
        *expressions: DetachedViewerPythonExpression,
    ) -> DetachedViewerPythonArguments:
        return type(self)((*self.expressions, *expressions))

    def render(self) -> str:
        return ",\n".join(expression.source for expression in self.expressions)


@dataclass(frozen=True, slots=True)
class DetachedViewerLaunchLog:
    """Bounded diagnostics reader for one authoritative detached-viewer log."""

    path: Path
    max_bytes: int = 8192
    max_lines: int = 40

    def tail(self) -> str:
        try:
            with self.path.open("rb") as handle:
                handle.seek(0, os.SEEK_END)
                size = handle.tell()
                offset = max(0, size - self.max_bytes)
                handle.seek(offset)
                payload = handle.read(self.max_bytes)
        except (FileNotFoundError, PermissionError, OSError):
            return ""

        if offset:
            _partial_line, separator, payload = payload.partition(b"\n")
            if not separator:
                return ""
        lines = payload.decode(errors="replace").splitlines()
        return "\n".join(lines[-self.max_lines :])


class DetachedViewerLaunchFailure(RuntimeError):
    """Detached viewer startup error plus its durable bounded diagnostics."""

    def __init__(
        self,
        *,
        viewer_family: type[ViewerFamily],
        port: int,
        cause: Exception,
        log_file: Path,
        log_tail: str,
    ) -> None:
        self.viewer_family = viewer_family
        self.port = port
        self.cause = cause
        self.log_file = log_file
        self.log_tail = log_tail
        details = (
            f"\nLast bounded launch-log output:\n{log_tail}"
            if log_tail
            else "\nThe launch log contained no readable output."
        )
        super().__init__(f"{cause}\nDetached viewer log: {log_file}{details}")


@dataclass(frozen=True, slots=True)
class DetachedViewerLaunchRequest(ViewerFamilyIdentity):
    """Authoritative detached launch request for a viewer process."""

    port: int
    python_code: str
    log_file: Path
    cwd: Path = field(default_factory=Path.cwd)
    launch_context: ViewerLaunchContext = field(
        default_factory=ViewerLaunchContext.inherited_graphical_session
    )
    platform: ViewerProcessPlatform = field(
        default_factory=ViewerProcessPlatform.current
    )
    process_launch: ViewerProcessLaunchConfig = field(
        default_factory=ViewerProcessLaunchConfig
    )

    @classmethod
    def log_file_for(
        cls,
        *,
        viewer_family: type[ViewerFamily],
        port: int,
        log_dir: Path | None = None,
    ) -> Path:
        launch_log_dir = get_openhcs_log_dir() if log_dir is None else log_dir
        return launch_log_dir / (f"{viewer_family.wire_value}_detached_port_{port}.log")

    def command(self) -> list[str]:
        launch_policy = BackgroundProcessLaunchPolicy.current(detached=True)
        return [
            launch_policy.python_executable(sys.executable),
            "-c",
            self.python_code,
        ]

    def failure(self, cause: Exception) -> DetachedViewerLaunchFailure:
        """Project one startup exception through this request's log authority."""
        return DetachedViewerLaunchFailure(
            viewer_family=self.viewer_family,
            port=self.port,
            cause=cause,
            log_file=self.log_file,
            log_tail=DetachedViewerLaunchLog(self.log_file).tail(),
        )

    def launch(self) -> subprocess.Popen[bytes]:
        if not self.launch_context.graphical_session_available:
            raise ViewerGraphicalSessionUnavailableError(
                viewer_family=self.viewer_family,
                port=self.port,
            )
        self.log_file.parent.mkdir(parents=True, exist_ok=True)
        launch_env = self.launch_context.child_environment(os.environ)
        ViewerQtEnvironmentPolicy(
            platform=self.platform,
            font_dpi=self.process_launch.qt_font_dpi,
        ).apply_to(launch_env)
        log_handle = self.log_file.open("w")
        launch_policy = BackgroundProcessLaunchPolicy.current(detached=True)
        return subprocess.Popen(
            self.command(),
            env=launch_env,
            cwd=str(self.cwd),
            stdout=log_handle,
            stderr=subprocess.STDOUT,
            **launch_policy.popen_arguments(),
        )


@dataclass(frozen=True, slots=True)
class DetachedViewerServerEntrypointSpec(ViewerFamilyIdentity):
    """Declared server function used to launch one detached viewer family."""

    module_name: str
    function_name: str
    extra_imports: tuple[str, ...] = ()

    def log_file_for(self, port: int) -> Path:
        return DetachedViewerLaunchRequest.log_file_for(
            viewer_family=self.viewer_family,
            port=port,
        )

    def python_code(
        self,
        import_authority: OpenHCSRuntimeImportAuthority,
        *,
        transport_mode: TransportMode,
        arguments: DetachedViewerPythonArguments,
    ) -> str:
        transport_name = transport_mode.name
        rendered_arguments = arguments.render()
        call_arguments = "\n".join(
            f"    {line}" for line in rendered_arguments.splitlines()
        )
        lines = [
            "import os",
            "import sys",
            "",
            'if os.name == "posix":',
            "    try:",
            "        os.setsid()",
            "    except OSError:",
            "        pass",
            "",
            f"sys.path.insert(0, {str(import_authority.import_root)!r})",
            "",
            "try:",
            f"    from {self.module_name} import {self.function_name}",
            "    from zmqruntime.config import TransportMode",
        ]
        lines.extend(f"    {extra_import}" for extra_import in self.extra_imports)
        lines.extend(
            [
                "",
                f"    transport_mode = TransportMode.{transport_name}",
                f"    {self.function_name}(",
                call_arguments,
                "    )",
                "except Exception as error:",
                "    import logging",
                "    import traceback",
                "",
                '    logger = logging.getLogger("openhcs.runtime.detached_viewer")',
                '    logger.error("Detached viewer error: %s", error)',
                "    logger.error(traceback.format_exc())",
                "    sys.exit(1)",
            ]
        )
        return "\n".join(lines)

    def launch_request(
        self,
        *,
        port: int,
        transport_mode: TransportMode,
        arguments: DetachedViewerPythonArguments,
        log_file: Path,
        cwd: Path | None = None,
        launch_context: ViewerLaunchContext | None = None,
        import_authority: OpenHCSRuntimeImportAuthority | None = None,
        process_launch: ViewerProcessLaunchConfig | None = None,
    ) -> DetachedViewerLaunchRequest:
        if cwd is None:
            cwd = Path.cwd()
        if launch_context is None:
            launch_context = ViewerLaunchContext.inherited_graphical_session()
        if import_authority is None:
            import_authority = OpenHCSRuntimeImportAuthority.current()
        if process_launch is None:
            process_launch = ViewerProcessLaunchConfig()
        return DetachedViewerLaunchRequest(
            viewer_family=self.viewer_family,
            port=port,
            python_code=self.python_code(
                import_authority,
                transport_mode=transport_mode,
                arguments=arguments,
            ),
            log_file=log_file,
            cwd=cwd,
            launch_context=launch_context,
            process_launch=process_launch,
        )


@dataclass(frozen=True, slots=True)
class ViewerQtPlatformEnvironmentPolicy:
    """Environment mutations for one viewer platform."""

    qpa_platform: QtPlatformName | None = None
    always_set: Mapping[str, str] = field(default_factory=dict)

    def apply_to(
        self,
        env: MutableMapping[str, str],
    ) -> MutableMapping[str, str]:
        qpa_environment_key = "QT_QPA_PLATFORM"
        resolved_qpa_platform = QtPlatformName.resolve_interactive_viewer_platform(
            CurrentValuePresence.from_optional(env.get(qpa_environment_key)),
            self.qpa_platform,
        )
        if resolved_qpa_platform is not None:
            env[qpa_environment_key] = resolved_qpa_platform.value
        env.update(self.always_set)
        return env


@dataclass(frozen=True, slots=True)
class ViewerQtEnvironmentPolicy:
    """Apply viewer-safe Qt environment defaults for the current platform."""

    platform: ViewerProcessPlatform = field(
        default_factory=ViewerProcessPlatform.current
    )
    font_dpi: int | None = None

    def __post_init__(self) -> None:
        if self.font_dpi is not None and self.font_dpi <= 0:
            raise ValueError("Viewer Qt font DPI must be positive when provided.")

    @staticmethod
    def active_qt_plugin_path() -> str | None:
        """Return the active Qt binding's authoritative plugin directory."""

        try:
            from qtpy.QtCore import QLibraryInfo
        except ImportError:
            return None

        plugin_path = QLibraryInfo.path(QLibraryInfo.LibraryPath.PluginsPath)
        return plugin_path or None

    def apply_to(
        self,
        env: MutableMapping[str, str],
    ) -> MutableMapping[str, str]:
        self.platform.qt_environment_policy().apply_to(env)
        if self.font_dpi is not None:
            env["QT_FONT_DPI"] = str(self.font_dpi)
        plugin_path = self.active_qt_plugin_path()
        if plugin_path is not None:
            # Private plugin trees exported by dependencies such as OpenCV are
            # not interchangeable with the active Qt binding. Qt itself owns
            # the plugin directory used by the detached viewer.
            env.pop("QT_PLUGIN_PATH", None)
            env["QT_QPA_PLATFORM_PLUGIN_PATH"] = plugin_path
        return env


class ViewerControlPingMode(Enum):
    """Viewer control-port ping policy modes."""

    QUICK = ("quick", 200, False)
    EXISTING_VIEWER = ("existing_viewer", 500, True)

    def __new__(
        cls,
        value: str,
        timeout_ms: int,
        require_ready: bool,
    ) -> ViewerControlPingMode:
        member = object.__new__(cls)
        member._value_ = value
        member.timeout_ms = timeout_ms
        member.require_ready = require_ready
        return member

    def policy(self) -> ViewerControlPingPolicy:
        return ViewerControlPingPolicy(
            timeout_ms=self.timeout_ms,
            require_ready=self.require_ready,
        )


class ViewerLifecycle(ABC):
    """Who holds a managed viewer right now; each holder is a subclass."""

    @classmethod
    @abstractmethod
    def is_running(cls, viewer: ManagedViewerLifecycleMixin) -> bool:
        """Whether the viewer still runs; stops the viewer when it does not."""

    @classmethod
    def launch_detached_if_stopped(cls, viewer: ManagedViewerLifecycleMixin) -> None:
        """Start the detached viewer only when currently stopped."""
        logger.warning("%s viewer is already running.", viewer.viewer_process_label)

    @classmethod
    def _rollback_unregistered_bootstrap(cls, viewer: ManagedViewerLifecycleMixin) -> None:
        """Clean up an unregistered viewer after failed bootstrap."""
        if viewer.has_process:
            viewer.force_stop()
            return
        viewer.lifecycle = ViewerStopped

    @classmethod
    def rollback_failed_bootstrap(cls, viewer: ManagedViewerLifecycleMixin) -> None:
        """Discard only resources owned by an incomplete bootstrap attempt."""

        from zmqruntime import ViewerStateManager

        manager = ViewerStateManager.get_instance()
        port = viewer.required_port
        if manager.get_viewer(viewer.viewer_family.wire_value, port) is viewer:
            manager.release_viewer(
                viewer.viewer_family.wire_value, port, stop=True, force=True,
            )
            return
        cls._rollback_unregistered_bootstrap(viewer)


class ViewerStopped(ViewerLifecycle):
    @classmethod
    def is_running(cls, viewer: ManagedViewerLifecycleMixin) -> bool:
        return False

    @classmethod
    def launch_detached_if_stopped(cls, viewer: ManagedViewerLifecycleMixin) -> None:
        viewer.launch_and_adopt_detached_viewer()


class ViewerConnectedExternal(ViewerLifecycle):
    """Connected to a viewer some other process launched."""

    @classmethod
    def is_running(cls, viewer: ManagedViewerLifecycleMixin) -> bool:
        if viewer.check_connected_viewer():
            return True
        logging.getLogger(type(viewer).__module__).debug(
            "%s viewer on port %s is no longer responsive",
            viewer.viewer_process_label,
            viewer.port,
        )
        viewer.lifecycle = ViewerStopped
        return False

    @classmethod
    def rollback_failed_bootstrap(cls, viewer: ManagedViewerLifecycleMixin) -> None:
        viewer.cleanup_viewer_client()
        viewer.lifecycle = ViewerStopped


class ViewerOwnedProcess(ViewerLifecycle):
    """Running a viewer process this manager launched."""

    @classmethod
    def _rollback_unregistered_bootstrap(cls, viewer: ManagedViewerLifecycleMixin) -> None:
        viewer.force_stop()

    @classmethod
    def is_running(cls, viewer: ManagedViewerLifecycleMixin) -> bool:
        log = logging.getLogger(type(viewer).__module__)
        try:
            alive = viewer.process_alive()
        except (OSError, RuntimeError, ValueError) as error:
            log.warning(
                "Error checking %s process status: %s",
                viewer.viewer_process_label,
                error,
            )
            viewer.lifecycle = ViewerStopped
            return False
        if not alive:
            log.debug(
                "%s process on port %s is no longer alive",
                viewer.viewer_process_label,
                viewer.port,
            )
            viewer.lifecycle = ViewerStopped
        return alive


@dataclass(frozen=True, slots=True)
class ViewerControlPingPolicy:
    """Timeout/readiness coordinates for one control ping mode."""

    timeout_ms: int
    require_ready: bool


@dataclass(frozen=True, slots=True)
class ViewerControlPingRequest:
    """Typed control-port ping request for viewer readiness checks."""

    endpoint: ViewerRuntimeEndpoint
    timeout_ms: int = 500
    require_ready: bool = True

    @classmethod
    def from_mode(
        cls,
        *,
        mode: ViewerControlPingMode,
        endpoint: ViewerRuntimeEndpoint,
    ) -> ViewerControlPingRequest:
        policy = mode.policy()
        return cls(
            endpoint=endpoint,
            timeout_ms=policy.timeout_ms,
            require_ready=policy.require_ready,
        )


@dataclass(frozen=True, slots=True)
class ViewerControlMessageRequest:
    """Typed REQ/REP control-message request shared by viewer visualizers."""

    endpoint: ViewerRuntimeEndpoint
    message_type: str
    payload: object | None = None
    timeout: float = 2.0
    operation_deadline: OperationDeadline | None = None

    def __post_init__(self) -> None:
        if not self.message_type:
            raise ValueError("Viewer control message_type must be a non-empty string.")
        if self.timeout <= 0:
            raise ValueError("Viewer control timeout must be positive.")

    def to_wire_mapping(self, *, deadline: OperationDeadline | None = None) -> dict[str, object]:
        """Project this typed request to primitive wire fields at send."""

        request: dict[str, object] = {
            ViewerControlResponseField.TYPE.value: self.message_type
        }
        if self.payload is not None:
            from dataclasses import replace

            # Full snapshot/retirement carriers contain a sender-local clock.
            # Their enclosing budget is accepted once from the envelope below.
            payload = self.payload
            if isinstance(payload, ViewerWindowControlRequest):
                payload = replace(payload, operation_deadline=None)
            request[ViewerControlResponseField.PAYLOAD.value] = payload
        deadline = deadline or self.operation_deadline or OperationDeadline.after_milliseconds(
            max(1, int(self.timeout * 1000)), operation="viewer control request",
        )
        return ControlRequestHeader.with_observation_budget(request, deadline)

    def send(self) -> ViewerControlResponse:
        import pickle

        import zmq

        context = None
        socket = None
        try:
            deadline = self.operation_deadline or OperationDeadline.after_milliseconds(
                max(1, int(self.timeout * 1000)), operation="viewer control request",
            )
            context = zmq.Context()
            socket = context.socket(zmq.REQ)
            socket.setsockopt(zmq.LINGER, 0)
            socket.setsockopt(zmq.SNDTIMEO, deadline.remaining_milliseconds())
            socket.connect(self.endpoint.control_url())
            socket.send(pickle.dumps(self.to_wire_mapping(deadline=deadline)))
            socket.setsockopt(zmq.RCVTIMEO, deadline.remaining_milliseconds())
            payload = pickle.loads(socket.recv())
            deadline.remaining_seconds()
            if not isinstance(payload, Mapping):
                raise TypeError(
                    "Viewer control response must be a mapping, "
                    f"got {type(payload).__name__}."
                )
            return ViewerControlResponse(cast(Mapping[str, object], payload))
        finally:
            if socket is not None:
                socket.close()
            if context is not None:
                context.term()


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


class ManagedViewerLifecycleMixin(
    VisualizerProcessManager,
    ExecutionVisualizerABC,
    metaclass=AutoRegisterMeta,
):
    """Shared liveness property for viewer process managers."""

    __registry_key__ = "viewer_registry_key"
    __key_extractor__ = staticmethod(viewer_lifecycle_registry_key)
    __skip_if_no_key__ = True

    __registry__: ClassVar[dict[str, type[ManagedViewerLifecycleMixin]]]
    viewer_registry_key: ClassVar[str | None] = None
    viewer_process_label: ClassVar[str] = "viewer"
    detached_server_entrypoint: ClassVar[DetachedViewerServerEntrypointSpec]

    def __init__(
        self,
        *,
        runtime_config: StreamingViewerRuntimeConfig,
    ) -> None:
        if runtime_config.viewer_family is not self.viewer_family:
            raise ValueError(
                f"{type(self).__name__} owns {self.viewer_family.__name__}, but "
                f"received runtime config for {runtime_config.viewer_family.__name__}."
            )
        super().__init__(port=runtime_config.transport_endpoint.port)
        self.persistent: bool = runtime_config.persistent
        self.display_enabled: bool = runtime_config.display_enabled
        self.scope_accent_color = runtime_config.scope_accent_color
        self.process_launch = runtime_config.process_launch
        self._launch_context = ViewerLaunchContext.inherited_graphical_session()
        self.runtime_endpoint = ViewerRuntimeEndpoint(
            transport=runtime_config.transport_endpoint,
            config=runtime_config.transport_config,
        )
        self.lifecycle: type[ViewerLifecycle] = ViewerStopped

    @property
    def has_process(self) -> bool:
        """This manager holds a launched viewer process."""
        return self.process is not None

    def process_alive(self) -> bool:
        """Whether this manager's launched viewer process is still alive."""
        if self.process is None:
            return False
        return endpoint_process(self.process).is_alive()

    @property
    def required_port(self) -> int:
        port = self.port
        if port is None:
            raise RuntimeError("OpenHCS streaming viewers require a configured port.")
        return port

    @property
    def persistence_mode(self) -> ViewerPersistenceMode:
        return ViewerPersistenceMode.from_flag(self.persistent)

    @property
    def persistence_label(self) -> str:
        return self.persistence_mode.value

    @property
    def viewer_family(self) -> type[ViewerFamily]:
        """The viewer the detached entrypoint launches."""

        return self.detached_server_entrypoint.viewer_family

    @property
    def viewer_title(self) -> str:
        return self.viewer_family.title

    def start_viewer(self) -> None:
        """Start the viewer process."""

        self.start_viewer_now()

    def start_viewer_now(self) -> None:
        """Start the detached viewer process and wait for it to spawn."""

        with self._lock:
            self.prepare_fresh_viewer_start()
            self.lifecycle.launch_detached_if_stopped(self)

    def launch_and_adopt_detached_viewer(self) -> None:
        """Spawn and adopt a detached viewer process while holding ``self._lock``."""

        port = self.required_port
        logger.info(
            "🔬 VISUALIZER: Starting %s %s viewer (detached) on port %s",
            self.persistence_label,
            self.viewer_process_label,
            port,
        )
        self.process = self.launch_detached_viewer()
        if self.owned_viewer_process_is_alive():
            self.lifecycle = ViewerOwnedProcess
            logger.info(
                "🔬 VISUALIZER: %s viewer process started (PID: %s)",
                self.viewer_process_label,
                self.process_pid_label,
            )
        else:
            logger.error(
                "🔬 VISUALIZER: Failed to start %s viewer process",
                self.viewer_process_label,
            )

    def log_settled_progress(self, progress: ViewerSettleProgress) -> None:
        """Log completion of viewer layer settlement."""
        logger.info(
            "%s viewer settled %d/%d layer updates",
            self.viewer_process_label,
            progress.completed_update_count,
            progress.total_update_count,
        )

    def stop_viewer(self) -> None:
        """Stop the viewer process unless it is persistent."""

        with self._lock:
            if self.persistent:
                logger.info(
                    "🔬 VISUALIZER: Keeping persistent %s viewer alive",
                    self.viewer_process_label,
                )
                return
            logger.info(
                "🔬 VISUALIZER: Stopping non-persistent %s viewer",
                self.viewer_process_label,
            )
            if self.process and self.terminate_owned_viewer_process():
                logger.warning(
                    "🔬 VISUALIZER: Force killing %s viewer process",
                    self.viewer_process_label,
                )
            self.lifecycle = ViewerStopped

    def stop(self, timeout: float = 5.0) -> None:
        self.stop_viewer()

    @abstractmethod
    def detached_server_arguments(
        self,
        *,
        log_file: Path,
    ) -> DetachedViewerPythonArguments:
        """Return entrypoint arguments for this concrete viewer server."""

    def check_connected_viewer(self) -> bool:
        """Return whether an externally-owned viewer is still responsive."""
        request = ViewerControlPingRequest.from_mode(
            mode=ViewerControlPingMode.QUICK,
            endpoint=self.runtime_endpoint,
        )
        return request.endpoint.ping(
            timeout_ms=request.timeout_ms,
            require_ready=request.require_ready,
        )

    def request_bound_viewer_shutdown(self, timeout: float = 1.0) -> bool:
        """Ask the viewer currently bound to this endpoint to terminate."""
        response = ViewerControlMessageRequest(
            endpoint=self.runtime_endpoint,
            message_type=ControlMessageType.FORCE_SHUTDOWN.value,
            timeout=timeout,
        ).send()
        return response.dispatch_outcome(
            on_success=lambda: True,
            on_failure=lambda: False,
        )

    def prepare_fresh_viewer_start(self) -> None:
        """Ensure this viewer endpoint is not backed by a previous run."""
        if not self.runtime_endpoint.in_use():
            return

        if self.check_connected_viewer():
            if not self.request_bound_viewer_shutdown():
                raise RuntimeError(
                    f"{self.viewer_process_label} viewer on port {self.required_port} "
                    "did not acknowledge shutdown before a fresh start."
                )
            if self.runtime_endpoint.wait_until_released(timeout=3.0):
                return

        self.runtime_endpoint.force_release_addresses()
        if not self.runtime_endpoint.wait_until_released(timeout=2.0):
            raise RuntimeError(
                f"{self.viewer_process_label} viewer on port {self.required_port} "
                "remained bound after forced endpoint release."
            )

    def existing_viewer_is_ready(self) -> bool:
        request = ViewerControlPingRequest.from_mode(
            mode=ViewerControlPingMode.EXISTING_VIEWER,
            endpoint=self.runtime_endpoint,
        )
        try:
            request.endpoint.application_compatibility(
                timeout_ms=request.timeout_ms,
                require_ready=request.require_ready,
            ).require_match()
            if not self.matches_requested_process_launch(self.process_launch):
                logging.getLogger(type(self).__module__).warning(
                    "%s viewer on port %s has a different process-launch "
                    "declaration and cannot be reused.",
                    self.viewer_process_label,
                    self.required_port,
                )
                return False
        except (RuntimeError, EndpointApplicationCompatibilityError) as error:
            logging.getLogger(type(self).__module__).warning(
                "%s viewer on port %s cannot be reused: %s",
                self.viewer_process_label,
                self.required_port,
                error,
            )
            return False
        return True

    def matches_requested_process_launch(
        self, requested: ViewerProcessLaunchConfig
    ) -> bool:
        """Compare a new request with this lifecycle's actual active launch.

        Owned processes were launched from this immutable declaration. External
        processes report their declaration through the shared control boundary;
        a client does not gain authority over their listening interface.
        """
        owns_process = self.owned_viewer_process_is_alive()
        try:
            active = self.process_launch if owns_process else self.active_process_launch()
            return requested.matches_existing_viewer(active, owns_process=owns_process)
        except (RuntimeError, TypeError, ValueError, KeyError, zmq.ZMQError) as error:
            logging.getLogger(type(self).__module__).warning(
                "%s viewer process-launch check failed: %s",
                self.viewer_process_label, error,
            )
            return False

    def active_process_launch(self) -> ViewerProcessLaunchConfig:
        """Decode the process-global declaration once at its wire boundary."""
        response = ViewerControlMessageRequest(
            endpoint=self.runtime_endpoint,
            message_type=OpenHCSViewerControlMessageType.PROCESS_LAUNCH.value,
        ).send()
        response.require_succeeded("Viewer did not admit process-launch inspection.")
        wire_config = response.payload[ViewerControlField.PROCESS_LAUNCH.value]
        if not isinstance(wire_config, Mapping):
            raise TypeError("Viewer process-launch response must contain a mapping.")
        return ViewerProcessLaunchConfig.from_wire_mapping(wire_config)

    def wait_for_ready(self, timeout: float = 10.0) -> bool:
        """Wait for the viewer endpoint to bind and report ready."""
        if not self.runtime_endpoint.wait_ready(
            timeout=timeout,
            require_ready=True,
        ):
            return False
        try:
            self.runtime_endpoint.application_compatibility(
                timeout_ms=max(1, int(timeout * 1000)),
            ).require_match()
        except (RuntimeError, EndpointApplicationCompatibilityError):
            return False
        return True

    def configure_launch_context(
        self,
        launch_context: ViewerLaunchContext,
    ) -> None:
        """Set the typed graphical context before this lifecycle launches."""
        self._launch_context = launch_context

    def detached_launch_request(self) -> DetachedViewerLaunchRequest:
        port = self.required_port
        log_file = self.detached_server_entrypoint.log_file_for(port)
        return self.detached_server_entrypoint.launch_request(
            port=port,
            transport_mode=self.runtime_endpoint.mode,
            arguments=self.detached_server_arguments(log_file=log_file),
            log_file=log_file,
            launch_context=self._launch_context,
            process_launch=self.process_launch,
        )

    def launch_detached_viewer(self) -> subprocess.Popen[bytes]:
        launch_request = self.detached_launch_request()
        process = launch_request.launch()
        if self.persistence_mode.execution_session_owns_process:
            _EXECUTION_OWNED_VIEWER_PROCESSES.own(process)
        logging.getLogger(type(self).__module__).info(
            "%s detached process started (PID: %s), logging to %s",
            self.viewer_process_label,
            process.pid,
            launch_request.log_file,
        )
        return process

    def owned_viewer_process_is_alive(self) -> bool:
        """Return whether this lifecycle's exact spawned process is alive."""

        return self.process is not None and endpoint_process(self.process).is_alive()

    def terminate_owned_viewer_process(
        self,
        *,
        timeout: float = 5.0,
        kill_timeout: float = 2.0,
    ) -> bool:
        """Terminate and release this lifecycle's exact spawned process."""

        process = self.process
        if process is None:
            return False
        try:
            return endpoint_process(process).stop(
                timeout=timeout,
                kill_timeout=kill_timeout,
            )
        finally:
            _EXECUTION_OWNED_VIEWER_PROCESSES.disown(process)
            self.process = None

    def cleanup_viewer_client(self) -> None:
        """Release client-side resources before forced viewer termination."""

    def force_stop(self, timeout: float = 5.0) -> None:
        """Terminate the viewer process regardless of persistence policy."""
        with self._lock:
            self.cleanup_viewer_client()
            if self.process is not None:
                killed = self.terminate_owned_viewer_process(
                    timeout=timeout,
                    kill_timeout=2.0,
                )
                if killed:
                    logging.getLogger(type(self).__module__).warning(
                        "%s viewer required force kill during shutdown",
                        self.viewer_process_label,
                    )
            self.runtime_endpoint.force_release_addresses()
            self.lifecycle = ViewerStopped

    def rollback_failed_bootstrap(self) -> None:
        """Discard only resources owned by an incomplete bootstrap attempt."""

        self.lifecycle.rollback_failed_bootstrap(self)

    def start(self, detached: bool = True) -> subprocess.Popen[bytes]:
        self.start_viewer_now()
        if self.process is None:
            raise RuntimeError(
                f"{self.viewer_process_label} viewer process failed to start."
            )
        return self.process

    @property
    def process_pid_label(self) -> str:
        process = self.process
        if process is None or process.pid is None:
            return "unknown"
        return str(process.pid)

    def send_control_message(self, message_type: str, timeout: float = 2.0) -> bool:
        if not self.is_running:
            logging.getLogger(type(self).__module__).warning(
                "%s viewer cannot send %s - viewer not running",
                self.viewer_process_label,
                message_type,
            )
            return False

        try:
            response = ViewerControlMessageRequest(
                endpoint=self.runtime_endpoint,
                message_type=message_type,
                timeout=timeout,
            ).send()
            def _log_ack() -> bool:
                logging.getLogger(type(self).__module__).info(
                    "%s viewer acknowledged %s",
                    self.viewer_process_label,
                    message_type,
                )
                return True

            def _log_fail() -> bool:
                logging.getLogger(type(self).__module__).warning(
                    "%s viewer failed %s: %s",
                    self.viewer_process_label,
                    message_type,
                    response.payload,
                )
                return False

            return response.dispatch_outcome(
                on_success=_log_ack,
                on_failure=_log_fail,
            )
        except _VIEWER_CONTROL_TRANSPORT_ERRORS as error:
            logging.getLogger(type(self).__module__).warning(
                "%s viewer failed to send %s: %s",
                self.viewer_process_label,
                message_type,
                error,
            )
            return False

    def clear_viewer_state(self) -> bool:
        """Clear accumulated viewer state for a new pipeline run."""

        return self.send_control_message(ViewerControlMessageType.CLEAR_STATE.value)

    def settle_viewer_state(
        self,
        timeout: float = 30.0,
        *,
        progress_callback: Callable[[ViewerSettleProgress], None] | None = None,
    ) -> bool:
        """Wait while the viewer reports forward settlement progress."""

        if timeout <= 0:
            raise ValueError("Viewer settlement no-progress timeout must be positive.")

        logger = logging.getLogger(type(self).__module__)
        last_progress_marker = (-1, -1, -1)
        no_progress_deadline = time.monotonic() + timeout
        while True:
            try:
                response = ViewerControlMessageRequest(
                    endpoint=self.runtime_endpoint,
                    message_type=ViewerControlMessageType.SETTLE.value,
                    timeout=timeout,
                ).send()
                progress = ViewerSettleProgress.from_dict(response.payload)
                if progress_callback is not None:
                    progress_callback(progress)
            except _VIEWER_CONTROL_TRANSPORT_ERRORS as error:
                logger.warning(
                    "%s viewer settlement progress request failed: %s",
                    self.viewer_process_label,
                    error,
                )
                return False

            settlement_ok = response.dispatch_outcome(
                on_success=lambda: not progress.phase.failed,
                on_failure=lambda: False,
            )
            if not settlement_ok:
                logger.warning(
                    "%s viewer settlement failed: %s",
                    self.viewer_process_label,
                    response.payload,
                )
                return False
            if progress.phase.finish_settlement_wait(self, progress):
                return True

            now = time.monotonic()
            progress_marker = progress.progress_marker
            if progress_marker > last_progress_marker:
                last_progress_marker = progress_marker
                no_progress_deadline = now + timeout
                logger.info(
                    "%s viewer settling after %d intake items: %d/%d; active route "
                    "completed %d bounded work unit(s)",
                    self.viewer_process_label,
                    progress.processed_intake_item_count,
                    progress.completed_update_count,
                    progress.total_update_count,
                    progress.active_route_work_unit_count,
                )
            elif progress.work_unit_active:
                no_progress_deadline = now + timeout
            elif now >= no_progress_deadline:
                logger.warning(
                    "%s viewer settlement made no progress for %.1f seconds "
                    "after %d intake items, at %d/%d updates and %d active-route work unit(s)",
                    self.viewer_process_label,
                    timeout,
                    progress.processed_intake_item_count,
                    progress.completed_update_count,
                    progress.total_update_count,
                    progress.active_route_work_unit_count,
                )
                return False
            time.sleep(min(0.05, max(0.0, no_progress_deadline - now)))

    def read_viewer_state(self, timeout: float = 30.0) -> ViewerControlResponse:
        """Return typed state from the settled viewer control endpoint."""

        if not self.is_running:
            raise RuntimeError(
                f"{self.viewer_process_label} viewer on port {self.required_port} "
                "is not running."
            )
        response = ViewerControlMessageRequest(
            endpoint=self.runtime_endpoint,
            message_type=ViewerControlMessageType.STATE.value,
            payload=ViewerStateControlOptions(),
            timeout=timeout,
        ).send()
        return response.require_succeeded(
            f"{self.viewer_process_label} viewer state request failed: "
            f"{response.payload!r}."
        )

    @property
    def is_running(self) -> bool:
        return self.lifecycle.is_running(self)


@dataclass(frozen=True, slots=True)
class ChannelColormapPolicy:
    """Resolve channel-slice colors from component metadata."""

    colors_by_channel: Mapping[int, str] = field(
        default_factory=lambda: {1: "green", 2: "red"}
    )

    def colormap(self, channel_value: ViewerComponentValue) -> str | None:
        channel_number = self._channel_number(channel_value)
        if channel_number is None:
            return None
        return self.colors_by_channel.get(channel_number)

    @staticmethod
    def _channel_number(channel_value: ViewerComponentValue) -> int | None:
        if (
            channel_value is None
            or isinstance(channel_value, bool)
            or isinstance(channel_value, tuple)
        ):
            return None
        if isinstance(channel_value, int):
            return channel_value
        if isinstance(channel_value, float):
            if channel_value.is_integer():
                return int(channel_value)
            return None
        stripped = channel_value.strip()
        if stripped and stripped.lstrip("+-").isdigit():
            return int(stripped)
        return None
