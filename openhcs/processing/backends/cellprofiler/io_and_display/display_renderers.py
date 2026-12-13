from __future__ import annotations

from abc import ABC, abstractmethod
from collections.abc import Mapping
from dataclasses import dataclass
from enum import Enum
from typing import ClassVar, Tuple

import numpy as np
from arraypipe.measurements.measurement_feature_queries import MeasurementFeatureQuery
from arraypipe.measurements.measurement_row_materialization import measurement_rows
from arraypipe.measurements.runtime_measurements import (
    MeasurementRowAxisField,
    MeasurementTable,
    measurement_axis_integer_value,
)
from arraypipe.payload.runtime_tabular_values import measurement_row_mapping
from metaclass_registry import AutoRegisterMeta
from metaclass_registry.strategies import EnumKeyedStrategyMixin

from openhcs.interop.cellprofiler.measurement_dialect import CELLPROFILER_MEASUREMENT_DIALECT
from openhcs.processing.backends.cellprofiler.shared.enum_attributes import CellProfilerEnumAttributeMixin


def _measurement_values_by_slice(
    measurement_tables: tuple[MeasurementTable, ...],
    *,
    feature_name: str,
    object_name: str | None,
) -> dict[int, tuple[object, ...]]:
    """Resolve feature values by their declared runtime slice domain."""

    query = MeasurementFeatureQuery(
        feature_name,
        object_name=object_name,
        dialect=CELLPROFILER_MEASUREMENT_DIALECT,
    )
    values_by_slice: dict[int, list[object]] = {}
    axis = MeasurementRowAxisField.SLICE_INDEX
    for row in measurement_rows(measurement_tables):
        value = query.row_value(row)
        if value is None or value == "":
            continue
        row_mapping = measurement_row_mapping(row)
        slice_index = measurement_axis_integer_value(row_mapping.get(axis.value), axis)
        if slice_index is None:
            raise ValueError(
                f"DisplayPlatemap feature {feature_name!r} requires explicit "
                f"{axis.value!r} row ownership."
            )
        values_by_slice.setdefault(slice_index, []).append(value)
    if not values_by_slice:
        raise ValueError(
            f"Could not resolve measurement feature {feature_name!r} from "
            f"{query.table_summaries(measurement_tables)!r}."
        )
    return {
        slice_index: tuple(values) for slice_index, values in values_by_slice.items()
    }


def _single_slice_value(
    values_by_slice: Mapping[int, tuple[object, ...]],
    slice_index: int,
    feature_name: str,
) -> object:
    values = values_by_slice[slice_index]
    if len(values) != 1:
        raise ValueError(
            f"DisplayPlatemap feature {feature_name!r} has {len(values)} values "
            f"for slice {slice_index}; expected exactly one image-level value."
        )
    return values[0]


class SavedImageContents(Enum):
    IMAGE = "image"
    AXES = "axes"
    FIGURE = "figure"


@dataclass(frozen=True, kw_only=True)
class PlotAxesScaleTitleFields:
    """Shared slice, axis-scale, and title fields for 2D plot outputs."""

    slice_index: int
    x_scale: str
    y_scale: str
    title: str


@dataclass(frozen=True, slots=True, kw_only=True)
class DensityPlotData(PlotAxesScaleTitleFields):
    """Density plot histogram data for visualization."""

    x_min: float
    x_max: float
    y_min: float
    y_max: float
    gridsize: int
    num_points: int
    colorbar_scale: str
    colormap: str
    histogram_counts: str

    @classmethod
    def from_histogram(
        cls,
        histogram: np.ndarray,
        *,
        slice_index: int = 0,
        x_min: float = 0.0,
        x_max: float = 1.0,
        y_min: float = 0.0,
        y_max: float = 1.0,
        x_scale: str,
        y_scale: str,
        gridsize: int,
        num_points: int,
        colorbar_scale: str,
        colormap: str,
        title: str,
    ) -> DensityPlotData:
        """Build density plot data serializing a 2D histogram grid."""
        return cls(
            slice_index=slice_index,
            x_min=x_min,
            x_max=x_max,
            y_min=y_min,
            y_max=y_max,
            x_scale=x_scale,
            y_scale=y_scale,
            gridsize=gridsize,
            num_points=num_points,
            colorbar_scale=colorbar_scale,
            colormap=colormap,
            title=title,
            histogram_counts=",".join(str(value) for value in histogram.ravel()),
        )

    @classmethod
    def empty(
        cls,
        *,
        x_scale: str,
        y_scale: str,
        gridsize: int,
        colorbar_scale: str,
        colormap: str,
        title: str,
    ) -> DensityPlotData:
        """Build empty zero-filled density plot data for degenerate inputs."""
        return cls.from_histogram(
            np.zeros((gridsize, gridsize), dtype=np.float32),
            x_scale=x_scale,
            y_scale=y_scale,
            gridsize=gridsize,
            num_points=0,
            colorbar_scale=colorbar_scale,
            colormap=colormap,
            title=title,
        )


@dataclass(frozen=True, slots=True)
class HistogramResult:
    """Histogram computation results."""

    slice_index: int
    bin_count: int
    data_min: float
    data_max: float
    data_mean: float
    data_std: float
    data_median: float
    total_count: int
    # Histogram bin edges and counts stored as comma-separated strings for CSV
    bin_edges: str
    bin_counts: str


class AggregationMethod(CellProfilerEnumAttributeMixin, Enum):
    __cellprofiler_attribute_names__ = ("_helper",)

    AVG = ("avg", np.mean)
    MEDIAN = ("median", np.median)
    STDEV = ("stdev", np.std)
    CV = ("cv%", None)

    def aggregate(self, values: np.ndarray) -> float:
        if self is AggregationMethod.CV:
            mean_value = np.mean(values)
            if mean_value == 0:
                return np.nan
            return float(np.std(values) / mean_value)
        if self._helper is None:
            raise NotImplementedError(
                f"{type(self).__name__}.{self.name} does not declare an aggregation helper."
            )
        return float(self._helper(values))


class PlateType(Enum):
    PLATE_96 = "96"
    PLATE_384 = "384"


class WellFormat(Enum):
    NAME = "Well name"
    ROWCOL = "Row & Column"


class ObjectOrImage(Enum):
    OBJECTS = "Object"
    IMAGE = "Image"


@dataclass(frozen=True, kw_only=True)
class PlatemapIdentityFields:
    """Shared plate, measurement name, and aggregation method for plate maps."""

    plate: str
    measurement_name: str
    aggregation_method: str


@dataclass(frozen=True, slots=True, kw_only=True)
class PlatemapData(PlatemapIdentityFields):
    """Aggregated measurement data for plate map visualization."""

    well_name: str
    row: str
    column: str
    value: float
    object_name: str


@dataclass(frozen=True, slots=True, kw_only=True)
class PlatemapSummary(PlatemapIdentityFields):
    """Summary statistics for the entire plate map."""

    min_value: float
    max_value: float
    mean_value: float
    well_count: int


class PlateDimensionStrategy(
    EnumKeyedStrategyMixin[PlateType],
    ABC,
    metaclass=AutoRegisterMeta,
):
    """Nominal dimensions for one CellProfiler plate type."""

    __registry_key__ = "plate_type_label"

    plate_type: ClassVar[PlateType | None] = None
    plate_type_label: ClassVar[str | None] = None
    __enum_member_attr__ = "plate_type"

    @classmethod
    def for_plate_type(cls, plate_type: PlateType) -> PlateDimensionStrategy:
        return cls.for_enum_member(plate_type)

    @abstractmethod
    def dimensions(self) -> Tuple[int, int]:
        """Return row and column count for this plate type."""


class Plate96DimensionStrategy(PlateDimensionStrategy):
    """96-well plate dimensions."""

    plate_type = PlateType.PLATE_96

    def dimensions(self) -> Tuple[int, int]:
        return 8, 12


class Plate384DimensionStrategy(PlateDimensionStrategy):
    """384-well plate dimensions."""

    plate_type = PlateType.PLATE_384

    def dimensions(self) -> Tuple[int, int]:
        return 16, 24


def _parse_well_name(well: str) -> Tuple[str, str]:
    """Parse well name like 'A01' into row 'A' and column '01'."""
    if len(well) >= 2:
        row = well[0].upper()
        col = well[1:]
        return row, col
    return "", ""


def _aggregate_values(values: np.ndarray, method: AggregationMethod) -> float:
    """Aggregate array of values using specified method."""
    if len(values) == 0:
        return np.nan
    return method.aggregate(values)


@dataclass(frozen=True, slots=True, kw_only=True)
class ScatterPlotData(PlotAxesScaleTitleFields):
    """Data structure for scatter plot output."""

    x_values: str
    y_values: str
    x_label: str
    y_label: str
    point_count: int
