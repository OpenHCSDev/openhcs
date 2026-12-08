"""Shared nominal viewer protocol values for streaming visualizers."""

from __future__ import annotations

import logging
import re
from abc import ABC, abstractmethod
from collections.abc import Iterable, Mapping
from dataclasses import dataclass, field
from enum import Enum
from typing import Annotated, Self, TypeAlias, TypeVar

from annotated_types import Gt, Le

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
from openhcs.runtime.viewer.viewer_component_coordinates import ViewerComponentMetadataPayload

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
    ViewerSourceSpatialDomainPayload,
    ViewerControlResponseField,
    ViewerTransportEndpoint,
)

from openhcs.core.source.source_metadata import SourceVoxelSpacing
from openhcs.core.config.streaming_config_factory import ViewerProcessLaunchConfig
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
from openhcs.runtime.viewer.viewer_controls import ViewerScalar

ViewerComponentValue: TypeAlias = ViewerScalar | tuple[ViewerScalar, ...]
NaturalTokenKey: TypeAlias = tuple[int, int | str]
NaturalTextKey: TypeAlias = tuple[NaturalTokenKey, ...]
ComponentValueSortKey: TypeAlias = tuple[int, int | float | NaturalTextKey, str, str]
ComponentTupleSortKey: TypeAlias = tuple[ComponentValueSortKey, ...]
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
    def from_payload(cls, payload: str | None) -> FijiPayloadKind | None:
        if payload is not None:
            value = payload
            wire_value = str(value)
            for kind in cls:
                if kind.wire_value == wire_value:
                    return kind
            return None
        return None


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
