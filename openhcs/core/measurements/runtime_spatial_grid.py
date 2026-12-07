"""Nominal runtime spatial-grid values."""

from __future__ import annotations

from collections.abc import (
    Mapping,
    Sequence,
)
from dataclasses import dataclass
from typing import Any, Self

import numpy as np

from openhcs.core.artifacts.payloads import NamedArtifactPayload
from openhcs.core.measurements.runtime_measurements import MeasurementTable
from openhcs.core.payload.field_spec import FieldSpec
from openhcs.core.source.source_spatial_domain import SpatialShapeYX
from openhcs.core.source.source_image_provenance import SourceImageProvenance, SourceImageProvenanceFields


from enum import Enum
from openhcs.core.axes.alias_property import AliasProperty
from openhcs.core.measurements.measurement_row_materialization import MeasurementSparseColumnarRows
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


@dataclass(frozen=True)
class _SpatialGridFromMappingDataRecord:
    rows: object
    columns: object
    x_spacing: object
    y_spacing: object
    x_origin: object
    y_origin: object
    slice_index: object
    origin: object
    ordering: object
    source_provenance: object
    spot_table: object = None
    total_width: object = None
    total_height: object = None

    def for_decoded_data_from_mapping(self):
        """Handle _decoded_data presence for SpatialGrid.from_mapping."""
        return None if self.total_width is None else float(self.total_width)

    def for_decoded_data_from_mapping_2(self):
        """Handle _decoded_data presence for SpatialGrid.from_mapping."""
        return None if self.total_height is None else float(self.total_height)


@dataclass(slots=True, init=False)
class SpatialGrid(SourceImageProvenanceFields, NamedArtifactPayload):
    """Native OpenHCS rectangular spatial grid definition."""

    name: str
    rows: int
    columns: int
    column_axis: SpatialGridAxis
    row_axis: SpatialGridAxis
    slice_index: int
    total_width: float | None
    total_height: float | None
    origin: SpatialGridOrigin
    ordering: SpatialGridOrdering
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
        _decoded_data = _SpatialGridFromMappingDataRecord(
            rows=data['rows'],
            columns=data['columns'],
            x_spacing=data['x_spacing'],
            y_spacing=data['y_spacing'],
            x_origin=data['x_origin'],
            y_origin=data['y_origin'],
            slice_index=data.get('slice_index', SPATIAL_GRID_DEFAULT_SLICE_INDEX),
            origin=data.get('origin', SpatialGridOrigin.TOP_LEFT),
            ordering=data.get('ordering', SpatialGridOrdering.BY_ROWS),
            source_provenance=data.get('source_provenance', {}),
            spot_table=data.get('spot_table'),
            total_width=data.get('total_width'),
            total_height=data.get('total_height'),
        )
        rows = int(_decoded_data.rows)
        columns = int(_decoded_data.columns)
        x_spacing = float(_decoded_data.x_spacing)
        y_spacing = float(_decoded_data.y_spacing)
        x_origin = float(_decoded_data.x_origin)
        y_origin = float(_decoded_data.y_origin)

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

        raw_spot_table = _decoded_data.spot_table
        if raw_spot_table is not None and (
            not isinstance(raw_spot_table, Sequence)
            or isinstance(raw_spot_table, (str, bytes, bytearray))
        ):
            raise TypeError(
                "SpatialGrid.spot_table must be a sequence, "
                f"got {type(raw_spot_table).__name__}."
            )
        return cls(
            name=name,
            rows=rows,
            columns=columns,
            x_spacing=x_spacing,
            y_spacing=y_spacing,
            x_origin=x_origin,
            y_origin=y_origin,
            slice_index=int(_decoded_data.slice_index),
            total_width=(
                _decoded_data.for_decoded_data_from_mapping()
            ),
            total_height=(
                _decoded_data.for_decoded_data_from_mapping_2()
            ),
            origin=SpatialGridOrigin(
                _decoded_data.origin,
            ),
            ordering=SpatialGridOrdering(
                _decoded_data.ordering,
            ),
            x_locations=optional_float_tuple("x_locations"),
            y_locations=optional_float_tuple("y_locations"),
            spot_table=(
                None
                if raw_spot_table is None
                else tuple(tuple(int(item) for item in row) for row in raw_spot_table)
            ),
            source_provenance=SourceImageProvenance.from_mapping(
                _decoded_data.source_provenance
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
            self.total_width = self.x_spacing * self.columns
        if self.total_height is None:
            self.total_height = self.y_spacing * self.rows
        if self.source_spatial_shape_yx is not None:
            self.source_spatial_shape_yx = SpatialShapeYX.from_sequence(
                self.source_spatial_shape_yx,
                field_name="SpatialGrid.source_spatial_shape_yx",
            ).as_tuple()

    @property
    def x_spacing(self) -> float:
        return self.column_axis.spacing

    @property
    def y_spacing(self) -> float:
        return self.row_axis.spacing

    @property
    def x_origin(self) -> float:
        return self.column_axis.origin

    @property
    def y_origin(self) -> float:
        return self.row_axis.origin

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
            "x_origin": self.x_origin,
            "x_spacing": self.x_spacing,
            "y_origin": self.y_origin,
            "y_spacing": self.y_spacing,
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
        return {
            "slice_index": self.slice_index,
            "rows": self.rows,
            "columns": self.columns,
            "x_spacing": self.x_spacing,
            "y_spacing": self.y_spacing,
            "x_origin": self.x_origin,
            "y_origin": self.y_origin,
            "total_width": self.total_width,
            "total_height": self.total_height,
            "origin": self.origin.value,
            "ordering": self.ordering.value,
            "x_locations": self.x_locations,
            "y_locations": self.y_locations,
            "spot_table": self.spot_table,
            "source_spatial_shape_yx": self.source_spatial_shape_yx,
        }

    def for_spatial_grid_from_runtime_request(self, request):
        """Handle spatial_grid presence for GridDefinition.from_runtime_request."""
        return self.source_spatial_shape_yx if self.source_spatial_shape_yx is not None else request.image_shape
