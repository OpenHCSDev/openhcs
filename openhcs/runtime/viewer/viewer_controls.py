"""Nominal viewer control-message values."""

from __future__ import annotations

from collections.abc import Mapping, Sequence
from dataclasses import asdict, dataclass, field
from enum import Enum
from math import isfinite
from numbers import Real
from typing import ClassVar, Self, TypeAlias, TypeVar

import numpy as np
from zmqruntime.viewer_protocol import ViewerWireField
from openhcs.core.payload.runtime_image_values import ImagePayloadMetadata
ViewerPayloadAxisIndices: TypeAlias = tuple[int, ...] | dict[str, int]
ViewerShapePayloadValueT = TypeVar("ViewerShapePayloadValueT")


class ViewerShapePayloadProjection(str, Enum):
    """Declared shape-payload detail retained by a viewer projection."""

    projected_fields: tuple[ViewerWireField, ...] | None

    FULL = ("full", None)
    SUMMARY = (
        "summary",
        (ViewerWireField.TYPE, ViewerWireField.METADATA),
    )

    def __new__(
        cls,
        value: str,
        projected_fields: tuple[ViewerWireField, ...] | None,
    ) -> ViewerShapePayloadProjection:
        member = str.__new__(cls, value)
        member._value_ = value
        member.projected_fields = projected_fields
        return member

    def selected_items(
        self,
        payload: Mapping[object, ViewerShapePayloadValueT],
    ) -> tuple[tuple[object, ViewerShapePayloadValueT], ...]:
        if self.projected_fields is None:
            return tuple(payload.items())
        return tuple(
            (field.value, payload[field.value])
            for field in self.projected_fields
            if field.value in payload
        )


@dataclass(frozen=True)
class ViewerNativeDimensions:
    """Actual native readback; canvas_size is logical Qt (width, height)."""

    order: tuple[int, ...]
    ndisplay: int
    displayed_axes: tuple[str, ...]
    point: tuple[float, ...]
    camera_angles: tuple[float, float, float]
    canvas_size: tuple[int, int] | None

    def to_wire_mapping(self) -> dict[str, object]:
        return asdict(self)


@dataclass(frozen=True, kw_only=True)
class SampleControlFields:
    """Shared route and array-value controls for viewer payload/sample requests."""

    route_key: str | None = None
    include_array_values: bool = False
    max_array_elements: int = 4096


@dataclass(frozen=True, kw_only=True)
class ViewerPayloadControlOptions(SampleControlFields):
    """Caller-declared payload selection and inspection controls."""

    axis_indices: ViewerPayloadAxisIndices | None = None
    array_slices: tuple[tuple[int, int], ...] | None = None
    include_shape_payloads: bool = True
    max_shape_payloads: int = 256

    def sample_axis_indices(
        self,
        data: np.ndarray,
    ) -> tuple[int, ...]:
        """Raw array slices retain their existing trailing-dimension contract."""
        return tuple(range(data.ndim - len(self.array_slices), data.ndim))

    def __post_init__(self) -> None:
        if self.route_key is not None and not self.route_key:
            raise ValueError("Viewer payload route_key must be a non-empty string.")
        if self.axis_indices is not None:
            self._validate_axis_indices(self.axis_indices)
        self._validate_nonnegative_int(
            self.max_array_elements,
            "max_array_elements",
        )
        if self.array_slices is not None:
            self._validate_array_slices(self.array_slices)
        self._validate_nonnegative_int(
            self.max_shape_payloads,
            "max_shape_payloads",
        )

    @classmethod
    def from_overrides(
        cls,
        *,
        route_key: str | None = None,
        axis_indices: tuple[int, ...] | Mapping[str, int] | None = None,
        include_array_values: bool | None = None,
        max_array_elements: int | None = None,
        array_slices: tuple[tuple[int, int], ...] | None = None,
        include_shape_payloads: bool | None = None,
        max_shape_payloads: int | None = None,
    ) -> Self:
        defaults = cls(array_slices=array_slices)
        return cls(
            route_key=route_key,
            axis_indices=(
                dict(axis_indices)
                if isinstance(axis_indices, Mapping)
                else axis_indices
            ),
            include_array_values=(
                defaults.include_array_values
                if include_array_values is None
                else include_array_values
            ),
            max_array_elements=(
                defaults.max_array_elements
                if max_array_elements is None
                else max_array_elements
            ),
            array_slices=array_slices,
            include_shape_payloads=(
                defaults.include_shape_payloads
                if include_shape_payloads is None
                else include_shape_payloads
            ),
            max_shape_payloads=(
                defaults.max_shape_payloads
                if max_shape_payloads is None
                else max_shape_payloads
            ),
        )

    @staticmethod
    def _validate_axis_indices(value: ViewerPayloadAxisIndices) -> None:
        if isinstance(value, tuple):
            for index in value:
                ViewerPayloadControlOptions._validate_nonnegative_int(
                    index,
                    "axis_indices",
                )
            return
        if not isinstance(value, Mapping):
            raise TypeError("Viewer payload axis_indices must be a tuple or mapping.")
        for axis_name, index in value.items():
            if not isinstance(axis_name, str) or not axis_name:
                raise ValueError(
                    "Viewer payload axis_indices keys must be non-empty strings."
                )
            ViewerPayloadControlOptions._validate_nonnegative_int(
                index,
                f"axis_indices[{axis_name!r}]",
            )

    @staticmethod
    def _validate_array_slices(value: tuple[tuple[int, int], ...]) -> None:
        if not isinstance(value, tuple):
            raise TypeError("Viewer payload array_slices must be a tuple.")
        for slice_pair in value:
            if not isinstance(slice_pair, tuple) or len(slice_pair) != 2:
                raise ValueError(
                    "Viewer payload array_slices entries require start and stop."
                )
            start, stop = slice_pair
            ViewerPayloadControlOptions._validate_nonnegative_int(
                start,
                "array_slices start",
            )
            ViewerPayloadControlOptions._validate_nonnegative_int(
                stop,
                "array_slices stop",
            )
            if stop < start:
                raise ValueError(
                    "Viewer payload array_slices stop must not precede start."
                )

    @staticmethod
    def _validate_nonnegative_int(value: object, field_name: str) -> None:
        if isinstance(value, bool) or not isinstance(value, int):
            raise TypeError(f"Viewer payload {field_name} must be an integer.")
        if value < 0:
            raise ValueError(f"Viewer payload {field_name} must be nonnegative.")

    def for_controls_array_value_sample(
        self,
        data: np.ndarray,
        image_metadata: ImagePayloadMetadata | None = None,
        removed_leading_axes: int = 0,
        source_data: np.ndarray | None = None,
    ):
        """Handle controls presence for NapariViewerPayloadProjection.array_value_sample."""
        if self.array_slices is None:
            return (data, {'slice_ranges': tuple(((0, int(axis_size)) for axis_size in data.shape))})
        axes = self._resolve_sample_axis_indices(
            data,
            image_metadata=image_metadata,
            source_data=data if source_data is None else source_data,
            removed_leading_axes=removed_leading_axes,
        )
        if len(self.array_slices) > data.ndim:
            sample = data.reshape((1,))[0:0] if data.ndim == 0 else data[tuple((slice(0, 0) for _ in data.shape))]
            return (sample, {'slice_ranges': (), 'requested_slice_ranges': self.array_slices, 'omitted_reason': 'slice_rank_exceeds_array_rank'})
        bounds_by_axis = dict(zip(axes, self.array_slices, strict=True))
        slices: list[slice] = []
        applied_ranges: list[tuple[int, int]] = []
        for axis_index, axis_size in enumerate(data.shape):
            start, stop = bounds_by_axis.get(axis_index, (0, int(axis_size)))
            bounded_start = min(start, int(axis_size))
            bounded_stop = min(stop, int(axis_size))
            slices.append(slice(bounded_start, bounded_stop))
            applied_ranges.append((bounded_start, bounded_stop))
        return (data[tuple(slices)], {'slice_ranges': tuple(applied_ranges), 'requested_slice_ranges': self.array_slices})

    def _resolve_sample_axis_indices(
        self,
        data: np.ndarray,
        *,
        image_metadata: ImagePayloadMetadata | None = None,
        source_data: np.ndarray,
        removed_leading_axes: int = 0,
    ) -> tuple[int, ...]:
        del image_metadata, source_data, removed_leading_axes
        return self.sample_axis_indices(data)


@dataclass(frozen=True, kw_only=True)
class ViewerImageSpatialSampleControls(ViewerPayloadControlOptions):
    """Semantic Y/X bounds; metadata, not payload rank or size, owns layout."""

    def __post_init__(self) -> None:
        super(ViewerImageSpatialSampleControls, self).__post_init__()
        if self.array_slices is None or len(self.array_slices) != 2:
            raise ValueError("Spatial image sampling requires exactly Y/X bounds.")

    def _resolve_sample_axis_indices(
        self,
        data: np.ndarray,
        *,
        image_metadata: ImagePayloadMetadata | None = None,
        source_data: np.ndarray,
        removed_leading_axes: int = 0,
    ) -> tuple[int, ...]:
        if image_metadata is None:
            raise ValueError("Spatial image sampling requires image metadata.")
        return self.sample_axis_indices(
            data,
            image_metadata,
            source_data,
            removed_leading_axes,
        )

    def sample_axis_indices(
        self,
        data: np.ndarray,
        image_metadata: ImagePayloadMetadata,
        source_data: np.ndarray,
        removed_leading_axes: int,
    ) -> tuple[int, ...]:
        axes = image_metadata.spatial_axes_yx(source_data)
        if axes is None:
            raise ValueError("Image metadata does not declare a spatial Y/X layout.")
        projected = tuple(axis - removed_leading_axes for axis in axes)
        if any(axis < 0 or axis >= data.ndim for axis in projected):
            raise ValueError("Spatial Y/X axes were removed by the payload projection.")
        return projected


@dataclass(frozen=True, kw_only=True)
class ViewerPayloadProjectionOptions:
    """Runtime projection policy over caller-declared payload controls."""

    controls: ViewerPayloadControlOptions = field(
        default_factory=ViewerPayloadControlOptions
    )
    max_total_shape_payloads: int | None = None
    shape_payload_projection: ViewerShapePayloadProjection = (
        ViewerShapePayloadProjection.FULL
    )

    def __post_init__(self) -> None:
        if self.max_total_shape_payloads is not None:
            ViewerPayloadControlOptions._validate_nonnegative_int(
                self.max_total_shape_payloads,
                "max_total_shape_payloads",
            )


@dataclass(frozen=True, kw_only=True)
class ViewerStateControlOptions:
    """Formal state-inspection controls shared by agent and viewer runtimes."""

    route_key: str | None = None
    include_component_values: bool = True
    max_component_values_per_layer: int | None = None
    include_payload_summaries: bool = True
    max_payload_summaries_per_layer: int | None = None

    def __post_init__(self) -> None:
        if self.route_key is not None and not self.route_key:
            raise ValueError("Viewer state route_key must be a non-empty string.")
        self._validate_optional_limit(
            self.max_component_values_per_layer,
            "max_component_values_per_layer",
        )
        self._validate_optional_limit(
            self.max_payload_summaries_per_layer,
            "max_payload_summaries_per_layer",
        )

    @classmethod
    def from_overrides(
        cls,
        *,
        route_key: str | None = None,
        include_component_values: bool | None = None,
        max_component_values_per_layer: int | None = None,
        include_payload_summaries: bool | None = None,
        max_payload_summaries_per_layer: int | None = None,
    ) -> Self:
        defaults = cls()
        return cls(
            route_key=route_key,
            include_component_values=(
                defaults.include_component_values
                if include_component_values is None
                else include_component_values
            ),
            max_component_values_per_layer=max_component_values_per_layer,
            include_payload_summaries=(
                defaults.include_payload_summaries
                if include_payload_summaries is None
                else include_payload_summaries
            ),
            max_payload_summaries_per_layer=max_payload_summaries_per_layer,
        )

    @staticmethod
    def _validate_optional_limit(value: object, field_name: str) -> None:
        if value is None:
            return
        if isinstance(value, bool) or not isinstance(value, int):
            raise TypeError(f"Viewer state {field_name} must be an integer.")
        if value < 0:
            raise ValueError(f"Viewer state {field_name} must be nonnegative.")


@dataclass(frozen=True, kw_only=True)
class ViewerRoutedImageControlOptions:
    """Exact route and route-local semantic image coordinates."""

    route_key: str
    axis_indices: Mapping[str, int] = field(default_factory=dict)

    def __post_init__(self) -> None:
        if not self.route_key:
            raise ValueError("Viewer image route_key must be a non-empty string.")
        ViewerPayloadControlOptions._validate_axis_indices(dict(self.axis_indices))


@dataclass(frozen=True, kw_only=True)
class ViewerIntensityWindowControlOptions(ViewerRoutedImageControlOptions):
    """Route-global image contrast derived from caller-declared percentiles.

    Semantic ``axis_indices`` select every real payload record matching those
    coordinates. An empty mapping deliberately selects every real payload
    coordinate on the route; display-array padding is outside this contract.
    """

    low_percentile: float = 1.0
    high_percentile: float = 99.0

    def __post_init__(self) -> None:
        ViewerRoutedImageControlOptions.__post_init__(self)
        low = self._percentile(self.low_percentile, "low_percentile")
        high = self._percentile(self.high_percentile, "high_percentile")
        if low >= high:
            raise ValueError(
                "Viewer intensity-window percentiles must satisfy "
                "low_percentile < high_percentile."
            )

    @classmethod
    def from_overrides(
        cls,
        *,
        route_key: str,
        axis_indices: Mapping[str, int] | None = None,
        low_percentile: float = 1.0,
        high_percentile: float = 99.0,
    ) -> Self:
        return cls(
            route_key=route_key,
            axis_indices={} if axis_indices is None else dict(axis_indices),
            low_percentile=low_percentile,
            high_percentile=high_percentile,
        )

    @staticmethod
    def _percentile(value: object, field_name: str) -> float:
        if isinstance(value, bool) or not isinstance(value, Real):
            raise TypeError(
                f"Viewer intensity-window {field_name} must be a real number."
            )
        numeric = float(value)
        if not isfinite(numeric) or not 0.0 <= numeric <= 100.0:
            raise ValueError(
                f"Viewer intensity-window {field_name} must be finite and within "
                "[0, 100]."
            )
        return numeric


@dataclass(frozen=True, kw_only=True)
class ViewerFeatureMeasurementControlOptions(ViewerRoutedImageControlOptions):
    """Read-only source-native XY measurement, never a rendered screenshot."""

    vertices_yx: tuple[tuple[float, float], ...]
    max_pixels: int = 262144
    MAX_VERTICES: ClassVar[int] = 64
    MIN_VERTICES: ClassVar[int] = 2
    MAX_PIXELS: ClassVar[int] = 262144

    def __post_init__(self) -> None:
        ViewerRoutedImageControlOptions.__post_init__(self)
        self.validate_vertices(self.vertices_yx, self.MIN_VERTICES)
        self.validate_budget(self.max_pixels, "max_pixels", self.MAX_PIXELS)

    @classmethod
    def validate_vertices(
        cls, vertices: Sequence[Sequence[float]], minimum: int
    ) -> None:
        if not minimum <= len(vertices) <= cls.MAX_VERTICES:
            raise ValueError(
                f"Measurement requires {minimum}..{cls.MAX_VERTICES} vertices."
            )
        for vertex in vertices:
            if len(vertex) != 2:
                raise ValueError(
                    "Measurement vertices must be source-native (y,x) pairs."
                )
            for value in vertex:
                if isinstance(value, bool) or not isinstance(value, Real):
                    raise TypeError("Measurement coordinates must be real numbers.")
                if not isfinite(float(value)):
                    raise ValueError("Measurement coordinates must be finite.")

    @staticmethod
    def validate_budget(value: int, name: str, ceiling: int) -> None:
        if isinstance(value, bool) or not isinstance(value, int):
            raise TypeError(f"Measurement {name} must be an integer.")
        if not 1 <= value <= ceiling:
            raise ValueError(f"Measurement {name} must be within 1..{ceiling}.")


@dataclass(frozen=True, kw_only=True)
class ViewerPolylineControlOptions(ViewerFeatureMeasurementControlOptions):
    """Polyline profile: inclusive endpoints, mean across a centred pixel band."""

    line_width: int = 1
    interpolation_order: int = 1
    max_samples: int = 4096

    def __post_init__(self) -> None:
        ViewerFeatureMeasurementControlOptions.__post_init__(self)
        self.validate_budget(self.line_width, "line_width", 31)
        self.validate_budget(self.max_samples, "max_samples", 4096)
        if isinstance(self.interpolation_order, bool):
            raise TypeError("Measurement interpolation_order must be an integer.")
        if self.interpolation_order not in (0, 1):
            raise ValueError(
                "Only nearest(0) and bilinear(1) interpolation are supported."
            )


@dataclass(frozen=True, kw_only=True)
class ViewerRegionControlOptions(ViewerFeatureMeasurementControlOptions):
    """An independently authored simple polygon, not a biological object mask."""

    MIN_VERTICES: ClassVar[int] = 3
    background_vertices_yx: tuple[tuple[float, float], ...] | None = None
    support_threshold: float | None = None
    background_sigma: float = 2.0

    def __post_init__(self) -> None:
        ViewerFeatureMeasurementControlOptions.__post_init__(self)
        if self.background_vertices_yx is not None:
            self.validate_vertices(self.background_vertices_yx, 3)
        for name, value in (
            ("support_threshold", self.support_threshold),
            ("background_sigma", self.background_sigma),
        ):
            if value is not None:
                if isinstance(value, bool) or not isinstance(value, Real):
                    raise TypeError(f"Measurement {name} must be numeric.")
                if not isfinite(float(value)):
                    raise ValueError(f"Measurement {name} must be finite.")
        if self.background_sigma < 0:
            raise ValueError("Measurement background_sigma must be nonnegative.")

    def for_request_region(self):
        """Handle request presence for NativeImageMeasurement.region."""
        return (self.vertices_yx,) if self.background_vertices_yx is None else (self.vertices_yx, self.background_vertices_yx)


@dataclass(frozen=True, kw_only=True)
class FeatureSelectionFields:
    """Shared feature-row count and selected-index state."""

    feature_row_count: int = 0
    selected_data_indices: tuple[int, ...] = ()
