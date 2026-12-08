"""Spatial grid axis/ordering enums, wire payload, and spot-table normalization."""

from __future__ import annotations

from collections.abc import Mapping, Sequence
from dataclasses import dataclass
from enum import Enum
from typing import Any

from openhcs.core.axes.alias_property import AliasProperty

SPATIAL_GRID_DEFAULT_SLICE_INDEX = 0


@dataclass(frozen=True, slots=True)
class SpatialGridAxis:
    """One physical axis of a rectangular spatial grid."""

    spacing: float
    origin: float
    locations: tuple[float, ...] | None = None

    def normalized(self, count: int, field_name: str) -> SpatialGridAxis:
        """Return this axis with explicit center locations for every index."""
        spacing = float(self.spacing)
        origin = float(self.origin)
        if spacing <= 0:
            raise ValueError(f"{field_name}.spacing must be positive.")
        if self.locations is None:
            locations = tuple(origin + index * spacing for index in range(count))
        elif len(self.locations) != count:
            raise ValueError(f"{field_name}.locations must match axis length.")
        else:
            locations = tuple(float(value) for value in self.locations)
        return type(self)(spacing=spacing, origin=origin, locations=locations)


class SpatialGridOrdering(str, Enum):
    """Primary axis used when numbering positions in a spatial grid.

    The members are DefineGrid's spot-ordering choices; each carries whether
    object numbers fill one grid row before the next.
    """

    def __new__(cls, value: str, fills_each_row_first: bool):
        obj = str.__new__(cls, value)
        obj._value_ = value
        obj._fills_each_row_first = fills_each_row_first
        return obj

    BY_ROWS = ("rows", False)
    BY_COLUMNS = ("columns", True)
    fills_each_row_first = AliasProperty[bool]("_fills_each_row_first")


class SpatialGridOrigin(str, Enum):
    """Corner used as the numbering origin for a spatial grid."""

    def __new__(cls, value: str, reverses_rows: bool, reverses_columns: bool):
        obj = str.__new__(cls, value)
        obj._value_ = value
        obj._reverses_rows = reverses_rows
        obj._reverses_columns = reverses_columns
        return obj

    TOP_LEFT = ("top_left", False, False)
    BOTTOM_LEFT = ("bottom_left", True, False)
    TOP_RIGHT = ("top_right", False, True)
    BOTTOM_RIGHT = ("bottom_right", True, True)
    reverses_rows = AliasProperty[bool]("_reverses_rows")
    reverses_columns = AliasProperty[bool]("_reverses_columns")


@dataclass
class SpatialGridShapeFields:
    """Shared rectangular spatial-grid dimensions, origin, and ordering."""

    rows: int
    columns: int
    origin: SpatialGridOrigin
    ordering: SpatialGridOrdering


@dataclass(kw_only=True)
class SpatialGridSpacingFields:
    """Shared rectangular spatial-grid spacing and ordering fields."""

    x_spacing: float
    y_spacing: float
    ordering: SpatialGridOrdering = SpatialGridOrdering.BY_ROWS


@dataclass(slots=True, kw_only=True)
class _SpatialGridWirePayload(SpatialGridShapeFields, SpatialGridSpacingFields):
    """Typed mapping payload decoded by SpatialGrid.from_mapping."""

    x_origin: float
    y_origin: float
    slice_index: int
    source_provenance: Mapping[str, Any]
    spot_table: Sequence[Sequence[int]] | None = None
    total_width: float | None = None
    total_height: float | None = None

    @classmethod
    def from_mapping(cls, data: Mapping[str, Any]) -> _SpatialGridWirePayload:
        raw_total_width = data.get("total_width")
        raw_total_height = data.get("total_height")
        return cls(
            rows=int(data["rows"]),
            columns=int(data["columns"]),
            x_spacing=float(data["x_spacing"]),
            y_spacing=float(data["y_spacing"]),
            x_origin=float(data["x_origin"]),
            y_origin=float(data["y_origin"]),
            slice_index=int(data.get("slice_index", SPATIAL_GRID_DEFAULT_SLICE_INDEX)),
            origin=SpatialGridOrigin(data.get("origin", SpatialGridOrigin.TOP_LEFT)),
            ordering=SpatialGridOrdering(
                data.get("ordering", SpatialGridOrdering.BY_ROWS)
            ),
            source_provenance=data.get("source_provenance", {}),
            spot_table=data.get("spot_table"),
            total_width=None if raw_total_width is None else float(raw_total_width),
            total_height=None if raw_total_height is None else float(raw_total_height),
        )


def _normalize_spot_table(raw_spot_table: object) -> tuple[tuple[int, ...], ...] | None:
    if raw_spot_table is None:
        return None
    if not isinstance(raw_spot_table, Sequence) or isinstance(
        raw_spot_table, (str, bytes, bytearray)
    ):
        raise TypeError(
            "SpatialGrid.spot_table must be a sequence, "
            f"got {type(raw_spot_table).__name__}."
        )
    return tuple(tuple(int(item) for item in row) for row in raw_spot_table)
