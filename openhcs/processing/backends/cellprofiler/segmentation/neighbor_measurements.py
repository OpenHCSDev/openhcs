from __future__ import annotations

from dataclasses import dataclass
from enum import Enum
from typing import Annotated

import numpy as np
from arraypipe.measurements.measurement_row_materialization import DataclassMeasurementColumnarRows
from arraypipe.measurements.runtime_measurements import MeasurementRowAxisField
from arraypipe.array_artifacts.runtime_relationships import DirectedObjectRelationshipPayload
from arraypipe.payload.aligned_image_stacks import AlignedImageStack
from arraypipe.payload.payload_axes import ColourSampleAxisSpec
from arraypipe.payload.runtime_array_values import RuntimeArrayData
from arraypipe.payload.runtime_image_values import PlainImagePayload

from openhcs.interop.cellprofiler.cellprofiler_literals import CellProfilerLiteralEnumMixin
from openhcs.interop.cellprofiler.runtime.field_derived_measurement_features import MeasurementFeatureRecord
from scipy.ndimage import distance_transform_edt
import matplotlib
from matplotlib.cm import ScalarMappable


class DistanceMethod(CellProfilerLiteralEnumMixin, Enum):
    """CellProfiler MeasureObjectNeighbors distance method."""

    def __new__(
        cls, absorbed_value: str, *cellprofiler_literals: str
    ) -> DistanceMethod:
        obj = object.__new__(cls)
        obj._value_ = absorbed_value
        obj.cellprofiler_literals = (absorbed_value, *cellprofiler_literals)
        return obj

    ADJACENT = ("adjacent",)
    EXPAND = ("expand", "Expand until adjacent")
    WITHIN = ("within", "Within a specified distance")

    @classmethod
    def require(cls, method: object) -> DistanceMethod:
        if not isinstance(method, cls):
            raise TypeError(
                "Neighbor distance planning requires a DistanceMethod, "
                f"got {type(method).__name__}."
            )
        return method

    def working_labels(self, labels: np.ndarray) -> np.ndarray:
        """Return the label array used to measure neighborhoods."""
        if self is DistanceMethod.EXPAND:
            i, j = distance_transform_edt(
                labels == 0, return_distances=False, return_indices=True
            )
            return labels[i, j]
        return labels.copy()

    def effective_distance(self, neighbor_distance: int) -> int:
        """Return the pixel neighborhood radius for this distance policy."""
        if self is DistanceMethod.WITHIN:
            return neighbor_distance
        return 1

    def measurement_scale(self, neighbor_distance: int) -> int | str:
        """Return the exact feature qualifier for this distance policy."""
        if self is DistanceMethod.ADJACENT:
            return "Adjacent"
        if self is DistanceMethod.EXPAND:
            return "Expanded"
        return int(neighbor_distance)

    def plan(self, labels: np.ndarray, neighbor_distance: int) -> NeighborDistancePlan:
        """Return working labels, neighborhood distance, and measurement scale."""
        return NeighborDistancePlan(
            self.working_labels(labels),
            self.effective_distance(neighbor_distance),
            self.measurement_scale(neighbor_distance),
        )


@dataclass(frozen=True, slots=True)
class NeighborMeasurements(MeasurementFeatureRecord):
    """Per-object neighbor measurements."""

    slice_index: Annotated[int, MeasurementRowAxisField.SLICE_INDEX]
    object_id: Annotated[int, MeasurementRowAxisField.OBJECT_ID]
    scale: Annotated[int | str, MeasurementRowAxisField.SCALE]
    number_of_neighbors: int
    percent_touching: float
    first_closest_object_number: int
    first_closest_distance: float
    second_closest_object_number: int
    second_closest_distance: float
    angle_between_neighbors: float

    @classmethod
    def empty(
        cls,
        *,
        slice_index: int,
        object_id: int,
        scale: int | str,
    ) -> NeighborMeasurements:
        """Build a zero-neighbor measurement row for an isolated object."""
        return cls(
            slice_index=slice_index,
            object_id=object_id,
            scale=scale,
            number_of_neighbors=0,
            percent_touching=0.0,
            first_closest_object_number=0,
            first_closest_distance=0.0,
            second_closest_object_number=0,
            second_closest_distance=0.0,
            angle_between_neighbors=0.0,
        )


@dataclass(frozen=True, slots=True)
class NeighborDistancePlan:
    """Prepared label state for one neighbor distance method."""

    working_labels: np.ndarray
    distance: int
    measurement_scale: int | str


def _colored_metric_image(
    labels: np.ndarray, metric_image: np.ndarray, colormap_name: str
) -> np.ndarray:
    """Color one object metric image using CellProfiler-style masked RGB output."""
    cmap_name = str(colormap_name).strip() or "Default"
    if cmap_name.lower() == "default":
        cmap_name = "viridis"
    rgb = ScalarMappable(cmap=matplotlib.colormaps[cmap_name]).to_rgba(metric_image)[
        :, :, :3
    ]
    rgb[labels <= 0] = 0
    return rgb


def build_neighbor_output(
    image: np.ndarray,
    labels: np.ndarray,
    relationship: DirectedObjectRelationshipPayload,
    measurements: list[NeighborMeasurements],
    *,
    neighbor_count_image: np.ndarray,
    percent_touching_image: np.ndarray,
    retain_neighbor_count_image: bool,
    neighbor_count_colormap: str,
    retain_percent_touching_image: bool,
    percent_touching_colormap: str,
) -> tuple:
    """Materialize requested colored neighbor metric sidecars and ordered output tuple."""
    retained: list[RuntimeArrayData] = []
    if retain_neighbor_count_image or retain_percent_touching_image:
        bare_image = PlainImagePayload(image)
        output_metadata = bare_image.metadata.with_axis(ColourSampleAxisSpec(), -1)
        for keep, metric_image, colormap in (
            (retain_neighbor_count_image, neighbor_count_image, neighbor_count_colormap),
            (
                retain_percent_touching_image,
                percent_touching_image,
                percent_touching_colormap,
            ),
        ):
            if keep:
                retained.append(
                    bare_image.with_pixels(
                        _colored_metric_image(labels, metric_image, colormap),
                        metadata=output_metadata,
                    )
                )
    measurement_rows = DataclassMeasurementColumnarRows(
        tuple(measurements),
        row_type=NeighborMeasurements,
    )
    if len(retained) == 1:
        return (retained[0], relationship, measurement_rows)
    if len(retained) > 1:
        return (AlignedImageStack(retained), relationship, measurement_rows)
    return (image, relationship, measurement_rows)
