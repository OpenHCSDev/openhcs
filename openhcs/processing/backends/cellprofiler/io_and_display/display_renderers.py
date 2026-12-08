from __future__ import annotations

from abc import ABC, abstractmethod
from collections.abc import Mapping
from dataclasses import dataclass
from enum import Enum
from typing import ClassVar, Optional, Tuple

import numpy as np
from metaclass_registry import AutoRegisterMeta
from metaclass_registry.strategies import EnumKeyedStrategyMixin

from openhcs.core.measurements.measurement_feature_queries import MeasurementFeatureQuery
from openhcs.core.measurements.measurement_row_materialization import measurement_rows
from openhcs.core.measurements.runtime_measurements import (
    MeasurementRowAxisField,
    MeasurementTable,
    measurement_axis_integer_value,
)
from openhcs.core.object_labels.object_label_storage import object_label_dense_array
from openhcs.core.object_labels.runtime_object_labels import ObjectLabelValue
from openhcs.core.payload.runtime_tabular_values import measurement_row_mapping
from openhcs.interop.cellprofiler.cellprofiler_literals import CellProfilerLiteralEnumMixin
from openhcs.interop.cellprofiler.measurement_dialect import CELLPROFILER_MEASUREMENT_DIALECT
from openhcs.processing.backends.cellprofiler.shared.enum_attributes import CellProfilerEnumAttributeMixin


class DisplayMode(Enum):
    TEXT = "text"
    COLOR = "color"


class ObjectsOrImage(Enum):
    OBJECTS = "objects"
    IMAGE = "image"

    @property
    def displays_image_measurement(self) -> bool:
        return self is ObjectsOrImage.IMAGE

    @property
    def displays_object_measurements(self) -> bool:
        return self is ObjectsOrImage.OBJECTS


class ColorMapScale(CellProfilerLiteralEnumMixin, Enum):
    USE_MEASUREMENT_RANGE = "use_measurement_range"
    MANUAL = "manual"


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


@dataclass(frozen=True)
class DisplayDataOnImageRequest:
    """Typed request for rendering CellProfiler measurements onto an image."""

    image: np.ndarray
    labels: Optional[ObjectLabelValue]
    measurements: Optional[np.ndarray]
    objects_or_image: ObjectsOrImage
    display_mode: DisplayMode
    wants_background_image: bool
    text_color: Tuple[float, float, float]
    font_size: int
    decimals: int
    offset: int
    colormap: str
    color_map_scale_choice: ColorMapScale
    color_map_scale_min: float
    color_map_scale_max: float
    use_scientific_notation: bool
    image_measurement_value: Optional[float]

    def formatted_image_measurement_text(self) -> str | None:
        """Format the optional scalar image measurement according to display settings."""
        if self.image_measurement_value is None:
            return None
        if self.use_scientific_notation:
            return f"{self.image_measurement_value:.{self.decimals}e}"
        return f"{self.image_measurement_value:.{self.decimals}f}"


@dataclass(frozen=True)
class DisplayDataOnImageRenderer:
    """Render CellProfiler DisplayDataOnImage requests."""

    request: DisplayDataOnImageRequest

    @property
    def text_color_bgr(self) -> Tuple[int, int, int]:
        return (
            int(self.request.text_color[2] * 255),
            int(self.request.text_color[1] * 255),
            int(self.request.text_color[0] * 255),
        )

    def render_slice(self) -> np.ndarray:
        """Process a single 2D slice."""
        from skimage.measure import regionprops
        import cv2

        request = self.request
        image = request.image
        labels = request.labels
        measurements = request.measurements
        h, w = image.shape[:2]

        # Prepare background
        if request.wants_background_image:
            if image.ndim == 2:
                # Grayscale to RGB
                background = np.stack([image, image, image], axis=-1)
            else:
                background = image.copy()
        else:
            background = np.zeros((h, w, 3), dtype=np.float32)

        # Normalize to 0-1 range if needed
        if background.max() > 1.0:
            background = background / 255.0
        background = background.astype(np.float32)

        if request.objects_or_image.displays_image_measurement:
            # Display single image measurement at center
            text = request.formatted_image_measurement_text()
            if text is not None:
                x = w // 2
                y = h // 2
                x_offset = np.random.uniform(-1.0, 1.0)
                y_offset = np.sqrt(1 - x_offset**2)
                x = int(x + request.offset * x_offset)
                y = int(y + request.offset * y_offset)

                # Convert to uint8 for cv2
                output = (background * 255).astype(np.uint8)
                font_scale = request.font_size / 20.0
                cv2.putText(
                    output,
                    text,
                    (x, y),
                    cv2.FONT_HERSHEY_SIMPLEX,
                    font_scale,
                    self.text_color_bgr,
                    1,
                    cv2.LINE_AA,
                )
                return output.astype(np.float32) / 255.0

        elif request.objects_or_image.displays_object_measurements and labels is not None:
            labels = object_label_dense_array(labels, dtype=np.int32)
            if labels.ndim != 2 or labels.shape != image.shape[:2]:
                raise ValueError(
                    "DisplayDataOnImage requires labels already projected into the "
                    f"display image plane; got labels {labels.shape!r} and image "
                    f"{image.shape!r}."
                )
            if request.display_mode == DisplayMode.COLOR and measurements is not None:
                # Color map mode
                from matplotlib import cm

                # Get colormap
                cmap = cm.get_cmap(request.colormap)

                # Determine scale
                valid_measurements = (
                    measurements[~np.isnan(measurements)]
                    if len(measurements) > 0
                    else np.array([0, 1])
                )
                if request.color_map_scale_choice == ColorMapScale.MANUAL:
                    vmin, vmax = (
                        request.color_map_scale_min,
                        request.color_map_scale_max,
                    )
                else:
                    vmin = (
                        valid_measurements.min() if len(valid_measurements) > 0 else 0
                    )
                    vmax = (
                        valid_measurements.max() if len(valid_measurements) > 0 else 1
                    )

                if vmax == vmin:
                    vmax = vmin + 1

                # Normalize measurements
                normalized = (measurements - vmin) / (vmax - vmin)
                normalized = np.clip(normalized, 0, 1)

                # Create colored output
                output = background.copy()
                if output.ndim == 2:
                    output = np.stack([output, output, output], axis=-1)

                # Apply colors to each labeled region
                for i, val in enumerate(normalized):
                    if not np.isnan(val):
                        color = cmap(val)[:3]
                        mask = labels == (i + 1)
                        for c in range(3):
                            output[:, :, c] = np.where(
                                mask,
                                output[:, :, c] * 0.5 + color[c] * 0.5,
                                output[:, :, c],
                            )

                return output

            else:
                # Text mode
                # Get object centers
                props = regionprops(labels)
                centers = [(p.centroid[1], p.centroid[0]) for p in props]

                # Convert to uint8 for cv2
                output = (background * 255).astype(np.uint8)
                font_scale = request.font_size / 20.0

                if measurements is not None:
                    for idx, (cx, cy) in enumerate(centers):
                        if idx < len(measurements):
                            val = measurements[idx]
                            if np.isnan(val):
                                continue

                            # Apply offset
                            x_off = np.random.uniform(-1.0, 1.0)
                            y_off = np.sqrt(1 - x_off**2)
                            x = int(cx + request.offset * x_off)
                            y = int(cy + request.offset * y_off)

                            if request.use_scientific_notation:
                                text = f"{val:.{request.decimals}e}"
                            else:
                                text = f"{val:.{request.decimals}f}"

                            cv2.putText(
                                output,
                                text,
                                (x, y),
                                cv2.FONT_HERSHEY_SIMPLEX,
                                font_scale,
                                self.text_color_bgr,
                                1,
                                cv2.LINE_AA,
                            )

                return output.astype(np.float32) / 255.0

        return background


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
