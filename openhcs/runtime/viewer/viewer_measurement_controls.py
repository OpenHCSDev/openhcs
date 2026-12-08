from __future__ import annotations

from collections.abc import Iterable, Sequence
from dataclasses import dataclass
from math import floor, isfinite
from numbers import Real
from typing import TypeAlias

import numpy as np
from polystore.streaming.identity import StreamProducerIdentity
from zmqruntime.viewer_protocol import (
    ViewerNativeLayerTransform,
    ViewerSourceSpatialDomainPayload,
)

from openhcs.core.source.source_voxel_spacing import SourceVoxelSpacing

ViewerScalar: TypeAlias = str | int | float | bool | None


VerticesYX: TypeAlias = tuple[tuple[float, float], ...]


class ViewerResultElementCoordinates:
    """Derive a selected element's slice from its native N-D coordinates."""

    @classmethod
    def axis_indices(
        cls,
        *,
        coordinates: Iterable[object],
        axis_labels: Sequence[str],
        displayed_axis_indices: Sequence[int],
        spatial_axis_labels: Sequence[str],
    ) -> dict[str, int]:
        """Return exact route-local indices for every non-displayed axis."""

        displayed = tuple(displayed_axis_indices)
        if any(
            isinstance(axis, bool) or not isinstance(axis, int) for axis in displayed
        ):
            raise TypeError("Viewer displayed_axis_indices must contain integers.")
        if not displayed or len(set(displayed)) != len(displayed):
            raise ValueError(
                "Viewer displayed_axis_indices must be nonempty and unique."
            )

        labels = tuple(axis_labels)
        if any(not isinstance(label, str) or not label for label in labels):
            raise ValueError("Viewer axis_labels must contain non-empty strings.")
        if len(set(labels)) != len(labels):
            raise ValueError("Viewer axis_labels must be unique.")
        spatial = tuple(spatial_axis_labels)
        if len(set(spatial)) != len(spatial) or any(axis not in labels for axis in spatial):
            raise ValueError("Viewer spatial axes must be unique declared route axes.")

        rows = cls._coordinate_rows(coordinates)
        coordinate_width = len(rows[0])
        if any(len(row) != coordinate_width for row in rows):
            raise ValueError(
                "Viewer result element coordinates must have a consistent width."
            )
        if coordinate_width != len(labels):
            raise ValueError(
                "Viewer result element coordinate width must match its axis labels: "
                f"{coordinate_width} != {len(labels)}."
            )
        if any(axis < 0 or axis >= coordinate_width for axis in displayed):
            raise ValueError(
                "Viewer displayed_axis_indices are outside the result coordinate width."
            )

        return {
            labels[axis_position]: cls._slice_index(
                rows,
                axis_position=axis_position,
                axis_label=labels[axis_position],
                spatial_axis_labels=spatial,
            )
            for axis_position in range(coordinate_width)
            if axis_position not in displayed
        }

    @classmethod
    def _coordinate_rows(
        cls,
        coordinates: Iterable[object],
    ) -> tuple[tuple[object, ...], ...]:
        if isinstance(coordinates, (str, bytes)):
            raise TypeError("Viewer result element coordinates must be numeric.")
        values = tuple(coordinates)
        if not values:
            raise ValueError("Viewer result element coordinates must not be empty.")
        if all(cls._is_coordinate_scalar(value) for value in values):
            return (values,)

        rows: list[tuple[object, ...]] = []
        for value in values:
            if isinstance(value, (str, bytes)) or not isinstance(value, Iterable):
                raise TypeError(
                    "Viewer result element coordinates must be one coordinate "
                    "or a sequence of coordinate rows."
                )
            row = tuple(value)
            if not row:
                raise ValueError(
                    "Viewer result element coordinate rows must not be empty."
                )
            if not all(cls._is_coordinate_scalar(item) for item in row):
                raise TypeError("Viewer result element coordinates must be numeric.")
            rows.append(row)
        return tuple(rows)

    @staticmethod
    def _is_coordinate_scalar(value: object) -> bool:
        return not isinstance(value, bool) and isinstance(value, Real)

    @classmethod
    def _slice_index(
        cls,
        rows: tuple[tuple[object, ...], ...],
        *,
        axis_position: int,
        axis_label: str,
        spatial_axis_labels: Sequence[str],
    ) -> int:
        coordinates = tuple(
            cls._slice_coordinate(
                row[axis_position],
                axis_label=axis_label,
                spatial_axis_labels=spatial_axis_labels,
            )
            for row in rows
        )
        if len(set(coordinates)) != 1:
            raise ValueError(
                f"Viewer result element spans multiple {axis_label!r} slices: "
                f"{coordinates!r}."
            )
        return coordinates[0]

    @classmethod
    def _slice_coordinate(
        cls, value: object, *, axis_label: str, spatial_axis_labels: Sequence[str],
    ) -> int:
        numeric_value = cls._coordinate_value(value, axis_label=axis_label)
        if not numeric_value.is_integer():
            raise ValueError(
                f"Viewer result element coordinate for axis {axis_label!r} "
                f"must identify one integral slice, got {value!r}."
            )
        return int(numeric_value)

    @staticmethod
    def _coordinate_value(value: object, *, axis_label: str) -> float:
        if isinstance(value, bool) or not isinstance(value, Real):
            raise TypeError(
                f"Viewer result element coordinate for axis {axis_label!r} "
                "must be numeric."
            )
        numeric_value = float(value)
        if not isfinite(numeric_value):
            raise ValueError(
                f"Viewer result element coordinate for axis {axis_label!r} "
                f"must be finite, got {value!r}."
            )
        return numeric_value


class ViewerPointCoordinates(ViewerResultElementCoordinates):
    """Navigate to the nearest spatial slice without rounding stored geometry."""

    @classmethod
    def _slice_coordinate(
        cls, value: object, *, axis_label: str, spatial_axis_labels: Sequence[str],
    ) -> int:
        if axis_label not in spatial_axis_labels:
            return super()._slice_coordinate(
                value, axis_label=axis_label, spatial_axis_labels=spatial_axis_labels,
            )
        return floor(cls._coordinate_value(value, axis_label=axis_label) + 0.5)


@dataclass(frozen=True)
class ViewerMeasurementCoordinates:
    """Audit projection from the accepted item and native coordinate owners."""

    route_key: str
    source_path: str
    producer: StreamProducerIdentity
    components: dict[str, ViewerScalar | tuple[ViewerScalar, ...]]
    axis_indices: dict[str, int]
    aggregate_axis_indices: tuple[int, ...]
    layer_axis_labels: tuple[str, ...]
    source_domain: ViewerSourceSpatialDomainPayload
    source_spacing: SourceVoxelSpacing
    native_transform: ViewerNativeLayerTransform
    world_units: tuple[str, ...]
    physical_calibration_verified: bool = False
    coordinate_convention: str = (
        "source-native (y,x) pixel centres; world points use mounted layer.data_to_world including full affine"
    )
    calibration_note: str = (
        "Source spacing/units are declared provenance, not independent physical verification; scale1 is not proof of micrometres."
    )


@dataclass(frozen=True)
class ViewerIntensityStatistics:
    count: int
    minimum: float
    maximum: float
    mean: float
    median: float
    standard_deviation: float
    total: float

    @classmethod
    def from_pixels(cls, values: np.ndarray) -> ViewerIntensityStatistics:
        import numpy as np

        if not values.size or not np.isfinite(values).all():
            raise ValueError("Measurement pixels must be nonempty and finite.")
        result = cls(
            int(values.size),
            float(values.min()),
            float(values.max()),
            float(values.mean()),
            float(np.median(values)),
            float(values.std(ddof=0)),
            float(values.sum()),
        )
        if not all(
            isfinite(v) for v in (result.mean, result.standard_deviation, result.total)
        ):
            raise ValueError("Measurement statistics overflowed.")
        return result


@dataclass(frozen=True, kw_only=True)
class ViewerGeometryMeasurement:
    """Shared geometry vertices, intensity summary, and units for viewer measurements."""

    vertices_yx: VerticesYX
    world_vertices: tuple[tuple[float, ...], ...]
    statistics: ViewerIntensityStatistics
    intensity_unit: str = "raw source value"
    statistics_precision: str = "float64, population standard deviation (ddof=0)"


@dataclass(frozen=True, kw_only=True)
class ViewerPolylineMeasurement(ViewerGeometryMeasurement):
    data_length: float
    data_chord_length: float
    world_length: float
    world_chord_length: float
    profile_distance_data: tuple[float, ...]
    profile_distance_world: tuple[float, ...]
    profile_values: tuple[float, ...]
    line_width: int
    interpolation_order: int
    reduction: str = "mean across centred perpendicular band"
    sampling: str = (
        "ceil(segment length+1) endpoint-inclusive; repeated junction uses preceding segment; "
        "nearest(0)/bilinear(1), constant exterior=0 with full band accepted inside source"
    )
    data_length_unit: str = "pixel"


@dataclass(frozen=True)
class ViewerPolygonGeometry:
    area: float
    perimeter: float
    extent: float
    roundness: float


@dataclass(frozen=True)
class ViewerRasterRegionGeometry:
    area_pixels: int
    bbox_yx: tuple[int, int, int, int]
    centroid_yx: tuple[float, float]
    extent: float
    perimeter_pixels: float
    roundness: float | None
    eccentricity: float


@dataclass(frozen=True, kw_only=True)
class ViewerRegionMeasurement(ViewerGeometryMeasurement):
    polygon: ViewerPolygonGeometry
    world_area: float
    world_perimeter: float
    world_roundness: float
    raster: ViewerRasterRegionGeometry
    background_vertices_yx: VerticesYX | None
    background_statistics: ViewerIntensityStatistics | None
    support_threshold: float | None
    support_count: int | None
    support_fraction: float | None
    foreground_minus_background_mean: float | None
    background_sigma: float
    region_definition: str = (
        "independent simple polygon; integer pixel centres including boundary; NOT a biological mask"
    )
    support_definition: str = (
        "raw values strictly > threshold; explicit threshold or background mean + sigma*population std"
    )
    geometry_definition: str = (
        "polygon area/perimeter are continuous; raster area/extent/perimeter use skimage.regionprops, 4-neighbour perimeter; roundness=4*pi*area/perimeter^2 (not clamped)"
    )
    data_area_unit: str = "pixel^2"
