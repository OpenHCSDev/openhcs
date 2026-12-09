"""Nominal viewer control-message values."""

from __future__ import annotations

from collections.abc import Mapping, Sequence
from dataclasses import dataclass, field
from math import isfinite
from numbers import Real
from typing import ClassVar, Self

import numpy as np
from pydantic import StrictFloat, StrictInt
from arraypipe.payload.runtime_image_values import ImagePayloadMetadata

from openhcs.runtime.viewer.viewer_control_options import (
    ViewerPayloadControlOptions,
    ViewerShapePayloadProjection,
)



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

    axis_indices: Mapping[str, StrictInt]
    """Every measurement names its plane; there is no current-plane default."""
    vertices_yx: tuple[tuple[StrictFloat, StrictFloat], ...]
    max_pixels: StrictInt = 262144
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

    line_width: StrictInt = 1
    interpolation_order: StrictInt = 1
    max_samples: StrictInt = 4096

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
    background_vertices_yx: tuple[tuple[StrictFloat, StrictFloat], ...] | None = None
    support_threshold: StrictFloat | None = None
    background_sigma: StrictFloat = 2.0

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
