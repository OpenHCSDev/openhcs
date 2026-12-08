"""Nominal runtime spatial-grid values."""

from __future__ import annotations

from collections.abc import (
    Mapping,
    Sequence,
)
from dataclasses import dataclass, fields
from typing import Any, Self

import numpy as np

from openhcs.core.artifacts.payloads import NamedArtifactPayload
from openhcs.core.measurements.measurement_sparse_columnar_rows import MeasurementSparseColumnarRows
from openhcs.core.measurements.runtime_measurements import MeasurementTable
from openhcs.core.payload.field_spec import FieldSpec
from openhcs.core.source.source_spatial_domain import SpatialShapeYX
from openhcs.core.source.source_image_provenance import SourceImageProvenance, SourceImageProvenanceFields


from enum import Enum
from openhcs.core.axes.alias_property import AliasProperty
from openhcs.core.measurements.runtime_measurements import MeasurementScope, MeasurementSubject, MeasurementRowAxisField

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


@dataclass(slots=True, init=False)
class SpatialGrid(
    SpatialGridShapeFields,
    SourceImageProvenanceFields,
    NamedArtifactPayload,
):
    """Native OpenHCS rectangular spatial grid definition."""

    name: str
    column_axis: SpatialGridAxis
    row_axis: SpatialGridAxis
    slice_index: int
    total_width: float | None
    total_height: float | None
    spot_table: tuple[tuple[int, ...], ...] | None
    source_spatial_shape_yx: tuple[int, int] | None

    def __init__(
        self,
        *,
        name: str,
        rows: int,
        columns: int,
        x_spacing: float | None = None,
        y_spacing: float | None = None,
        x_origin: float | None = None,
        y_origin: float | None = None,
        slice_index: int = 0,
        total_width: float | None = None,
        total_height: float | None = None,
        origin: SpatialGridOrigin = SpatialGridOrigin.TOP_LEFT,
        ordering: SpatialGridOrdering = SpatialGridOrdering.BY_ROWS,
        x_locations: tuple[float, ...] | None = None,
        y_locations: tuple[float, ...] | None = None,
        column_axis: SpatialGridAxis | None = None,
        row_axis: SpatialGridAxis | None = None,
        spot_table: tuple[tuple[int, ...], ...] | None = None,
        source_spatial_shape_yx: tuple[int, int] | None = None,
        source_provenance: SourceImageProvenance | None = None,
        source_path: str | None = None,
        source_component_metadata: SourceComponentMetadata | None = None,
        source_image_provenance_planes: SourceImageProvenancePlanes | None = None,
        source_image_names: tuple[str, ...] = (),
    ) -> None:
        self.source_provenance = (
            source_provenance
            if source_provenance is not None
            else SourceImageProvenance()
        )
        self.absorb_explicit_source_provenance(
            (
                source_path,
                source_component_metadata,
                source_image_provenance_planes,
                source_image_names,
            )
        )
        self.normalize_source_provenance_fields()
        self.name = name
        self.rows = int(rows)
        self.columns = int(columns)
        if self.rows <= 0 or self.columns <= 0:
            raise ValueError("SpatialGrid dimensions must be positive.")
        self.slice_index = int(slice_index)
        self.total_width = total_width
        self.total_height = total_height
        self.origin = SpatialGridOrigin(
            origin,
        )
        self.ordering = SpatialGridOrdering(
            ordering,
        )
        if column_axis is None:
            if x_spacing is None or x_origin is None:
                raise TypeError(
                    "SpatialGrid requires column_axis or both x_spacing and x_origin."
                )
            column_axis = SpatialGridAxis(
                spacing=x_spacing,
                origin=x_origin,
                locations=x_locations,
            )
        if row_axis is None:
            if y_spacing is None or y_origin is None:
                raise TypeError(
                    "SpatialGrid requires row_axis or both y_spacing and y_origin."
                )
            row_axis = SpatialGridAxis(
                spacing=y_spacing,
                origin=y_origin,
                locations=y_locations,
            )
        self.column_axis = column_axis.normalized(
            count=self.columns,
            field_name="SpatialGrid.column_axis",
        )
        self.row_axis = row_axis.normalized(
            count=self.rows,
            field_name="SpatialGrid.row_axis",
        )
        if spot_table is None:
            self.spot_table = self.derived_spot_table()
        elif len(spot_table) != self.rows or any(
            len(row) != self.columns for row in spot_table
        ):
            raise ValueError("SpatialGrid.spot_table must match rows x columns.")
        else:
            self.spot_table = tuple(
                tuple(int(value) for value in row) for row in spot_table
            )
        self.source_spatial_shape_yx = source_spatial_shape_yx
        self.__post_init__()

    @classmethod
    def from_mapping(cls, name: str, data: Mapping[str, Any]) -> Self:
        """Build a spatial grid from its canonical mapping representation."""
        decoded = _SpatialGridWirePayload.from_mapping(data)

        def optional_float_tuple(field_name: str) -> tuple[float, ...] | None:
            value = data.get(field_name)
            if value is None:
                return None
            if not isinstance(value, Sequence) or isinstance(
                value, (str, bytes, bytearray)
            ):
                raise TypeError(
                    f"SpatialGrid.{field_name} must be a sequence, "
                    f"got {type(value).__name__}."
                )
            return tuple(float(item) for item in value)

        return cls(
            name=name,
            rows=decoded.rows,
            columns=decoded.columns,
            x_spacing=decoded.x_spacing,
            y_spacing=decoded.y_spacing,
            x_origin=decoded.x_origin,
            y_origin=decoded.y_origin,
            slice_index=decoded.slice_index,
            total_width=decoded.total_width,
            total_height=decoded.total_height,
            origin=decoded.origin,
            ordering=decoded.ordering,
            x_locations=optional_float_tuple("x_locations"),
            y_locations=optional_float_tuple("y_locations"),
            spot_table=_normalize_spot_table(decoded.spot_table),
            source_provenance=SourceImageProvenance.from_mapping(
                decoded.source_provenance
            ),
            source_spatial_shape_yx=(
                None
                if (
                    shape := SpatialShapeYX.optional_from_mapping(
                        data,
                        "source_spatial_shape_yx",
                    )
                )
                is None
                else shape.as_tuple()
            ),
        )

    @classmethod
    def from_runtime_value(cls, name: str, value: object) -> Self:
        """Return one nominal grid from an accepted scalar runtime value."""

        if isinstance(value, cls):
            return value if value.name == name else value.with_name(name)
        if isinstance(value, Mapping):
            return cls.from_mapping(name, value)
        raise TypeError(
            f"Spatial grid output {name!r} must be SpatialGrid or mapping-backed, "
            f"got {type(value).__name__}."
        )

    def __post_init__(self) -> None:
        self.require_name()
        if self.total_width is None:
            self.total_width = self.column_axis.spacing * self.columns
        if self.total_height is None:
            self.total_height = self.row_axis.spacing * self.rows
        if self.source_spatial_shape_yx is not None:
            self.source_spatial_shape_yx = SpatialShapeYX.from_sequence(
                self.source_spatial_shape_yx,
                field_name="SpatialGrid.source_spatial_shape_yx",
            ).as_tuple()

    @property
    def x_locations(self) -> tuple[float, ...]:
        if self.column_axis.locations is None:
            raise ValueError("SpatialGrid.column_axis is not normalized.")
        return self.column_axis.locations

    @property
    def y_locations(self) -> tuple[float, ...]:
        if self.row_axis.locations is None:
            raise ValueError("SpatialGrid.row_axis is not normalized.")
        return self.row_axis.locations

    def with_name(self, name: str) -> Self:
        """Return the same grid under a different artifact name."""
        return self.replace_fields(name=name)

    def measurement_table(
        self,
        dialect: MeasurementDialect,
        slice_indices: tuple[int, ...] | None = None,
    ) -> MeasurementTable:
        """Expose this grid's current geometry as image measurements."""

        row = {
            dialect.spatial_grid_measurement_feature_name(self.name, field): value
            for field, value in self.measurement_values().items()
        }
        indices = (
            slice_indices
            if slice_indices is not None
            else (
                tuple(range(self.source_provenance.source_plane_count))
                or (self.slice_index,)
            )
        )
        rows = tuple(
            {MeasurementRowAxisField.SLICE_INDEX.value: index, **row}
            for index in indices
        )
        return MeasurementTable(
            name=self.name,
            rows=MeasurementSparseColumnarRows.from_rows(
                rows,
                fields=(
                    FieldSpec(MeasurementRowAxisField.SLICE_INDEX.value, int),
                    *(FieldSpec(name, type(value)) for name, value in row.items()),
                ),
            ),
            subject=MeasurementSubject(
                MeasurementScope.SAMPLE,
                dialect.scope_name(MeasurementScope.SAMPLE),
            ),
            source_provenance=self.source_provenance,
        )

    def measurement_values(self) -> dict[str, int | float]:
        """Return the geometry fields represented by this grid's measurements."""
        return {
            "columns": self.columns,
            "rows": self.rows,
            "x_origin": self.column_axis.origin,
            "x_spacing": self.column_axis.spacing,
            "y_origin": self.row_axis.origin,
            "y_spacing": self.row_axis.spacing,
        }

    def derived_spot_table(self) -> tuple[tuple[int, ...], ...]:
        """Return the object-number topology declared by this grid."""
        object_ids = np.arange(1, self.rows * self.columns + 1, dtype=np.int32)
        if self.ordering.fills_each_row_first:
            table = object_ids.reshape(self.rows, self.columns)
        else:
            table = object_ids.reshape(self.columns, self.rows).T
        if self.origin.reverses_rows:
            table = table[::-1, :]
        if self.origin.reverses_columns:
            table = table[:, ::-1]
        return tuple(tuple(int(value) for value in row) for row in table)

    def as_mapping(self) -> dict[str, Any]:
        """Return a JSON/metadata-compatible grid payload."""
        shape_values = {
            declared.name: (
                value.value
                if isinstance((value := getattr(self, declared.name)), Enum)
                else value
            )
            for declared in fields(SpatialGridShapeFields)
        }
        return {
            **shape_values,
            "slice_index": self.slice_index,
            "x_spacing": self.column_axis.spacing,
            "y_spacing": self.row_axis.spacing,
            "x_origin": self.column_axis.origin,
            "y_origin": self.row_axis.origin,
            "total_width": self.total_width,
            "total_height": self.total_height,
            "x_locations": self.x_locations,
            "y_locations": self.y_locations,
            "spot_table": self.spot_table,
            "source_spatial_shape_yx": self.source_spatial_shape_yx,
        }

    def spatial_grid_measurement_tables(
        self, dialect: Any
    ) -> tuple[MeasurementTable, ...]:
        return (self.measurement_table(dialect),)

    def spatial_grid_composition_layout(self) -> tuple[object, ...]:
        return ("scalar", self.as_mapping())

    def spatial_grid_materialization_payload(self) -> dict[str, object]:
        from python_introspect import to_jsonable

        return {
            **self.as_mapping(),
            "source_provenance": to_jsonable(self.source_provenance),
        }

    def for_spatial_grid_from_runtime_request(self, request):
        """Handle spatial_grid presence for GridDefinition.from_runtime_request."""
        return self.source_spatial_shape_yx if self.source_spatial_shape_yx is not None else request.image_shape
