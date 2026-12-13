from __future__ import annotations

from abc import ABC, abstractmethod
from dataclasses import dataclass
from enum import Enum
from typing import Annotated

import numpy as np
from arraypipe.measurements.measurement_row_materialization import DataclassMeasurementColumnarRows
from arraypipe.measurements.runtime_measurements import MeasurementRowAxisField
from arraypipe.object_labels.runtime_relationships import DirectedObjectRelationshipPayload
from arraypipe.payload.aligned_image_stacks import AlignedImageStack
from arraypipe.payload.payload_axes import ColourSampleAxisSpec
from arraypipe.payload.runtime_array_values import RuntimeArrayData
from arraypipe.payload.runtime_image_values import PlainImagePayload
from metaclass_registry import AutoRegisterMeta

from openhcs.interop.cellprofiler.cellprofiler_literals import CellProfilerLiteralEnumMixin
from openhcs.interop.cellprofiler.runtime.field_derived_measurement_features import MeasurementFeatureRecord
from openhcs.processing.backends.cellprofiler.shared._backend import MethodKeyedStrategy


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


class NeighborDistancePlanner(
    MethodKeyedStrategy[DistanceMethod], ABC, metaclass=AutoRegisterMeta
):
    """Prepare neighbor-distance state for one closed distance method."""

    __registry_key__ = "method_label"

    @classmethod
    def for_method(cls, method: DistanceMethod) -> NeighborDistancePlanner:
        if not isinstance(method, DistanceMethod):
            raise TypeError(
                "Neighbor distance planning requires a DistanceMethod, "
                f"got {type(method).__name__}."
            )
        return cls.for_enum_member(method)

    def working_labels(self, labels: np.ndarray) -> np.ndarray:
        """Return the label array used to measure neighborhoods."""
        return labels.copy()

    def effective_distance(self, neighbor_distance: int) -> int:
        """Return the pixel neighborhood radius for this distance policy."""
        del neighbor_distance
        return 1

    def plan(self, labels: np.ndarray, neighbor_distance: int) -> NeighborDistancePlan:
        """Return working labels and neighborhood distance."""
        return NeighborDistancePlan(
            self.working_labels(labels),
            self.effective_distance(neighbor_distance),
            self.measurement_scale(neighbor_distance),
        )

    @abstractmethod
    def measurement_scale(self, neighbor_distance: int) -> int | str:
        """Return the exact feature qualifier for this distance policy."""


class AdjacentNeighborDistancePlanner(NeighborDistancePlanner):
    """Adjacent-neighbor topology without label expansion."""

    method = DistanceMethod.ADJACENT

    def measurement_scale(self, neighbor_distance: int) -> int | str:
        del neighbor_distance
        return "Adjacent"


class ExpandedNeighborDistancePlanner(NeighborDistancePlanner):
    """Expand labels until adjacent before measuring neighbors."""

    method = DistanceMethod.EXPAND

    def working_labels(self, labels: np.ndarray) -> np.ndarray:
        from scipy.ndimage import distance_transform_edt

        i, j = distance_transform_edt(
            labels == 0, return_distances=False, return_indices=True
        )
        return labels[i, j]

    def measurement_scale(self, neighbor_distance: int) -> int | str:
        del neighbor_distance
        return "Expanded"


class WithinNeighborDistancePlanner(NeighborDistancePlanner):
    """Measure neighbors within a fixed distance."""

    method = DistanceMethod.WITHIN

    def effective_distance(self, neighbor_distance: int) -> int:
        return neighbor_distance

    def measurement_scale(self, neighbor_distance: int) -> int | str:
        return int(neighbor_distance)


@dataclass(frozen=True, slots=True)
class NeighborRetainedImageRequest:
    """Own sidecar image materialization and return ordering for neighbor metrics."""

    labels: np.ndarray
    retain_neighbor_count_image: bool
    neighbor_count_colormap: str
    retain_percent_touching_image: bool
    percent_touching_colormap: str

    def empty_metric_image(self) -> np.ndarray:
        return np.zeros_like(self.labels, dtype=float)

    def output(
        self,
        image: np.ndarray,
        relationship: DirectedObjectRelationshipPayload,
        measurements: list[NeighborMeasurements],
        *,
        neighbor_count_image: np.ndarray,
        percent_touching_image: np.ndarray,
    ) -> tuple:
        retained = self.retained_images(
            image=image,
            neighbor_count_image=neighbor_count_image,
            percent_touching_image=percent_touching_image,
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

    def retained_images(
        self,
        *,
        image: np.ndarray,
        neighbor_count_image: np.ndarray,
        percent_touching_image: np.ndarray,
    ) -> tuple[RuntimeArrayData, ...]:
        retained: list[RuntimeArrayData] = []
        # The neighbor callable receives bare pixels; its retained images
        # declare only their RGB colour samples.
        bare_image = PlainImagePayload(image)
        output_metadata = bare_image.metadata.with_axis(ColourSampleAxisSpec(), -1)
        if self.retain_neighbor_count_image:
            retained.append(
                bare_image.with_pixels(self.colored_metric_image(
                        neighbor_count_image, self.neighbor_count_colormap
                    ),
                    metadata=output_metadata,)
            )
        if self.retain_percent_touching_image:
            retained.append(
                bare_image.with_pixels(self.colored_metric_image(
                        percent_touching_image, self.percent_touching_colormap
                    ),
                    metadata=output_metadata,)
            )
        return tuple(retained)

    def colored_metric_image(
        self, metric_image: np.ndarray, colormap_name: str
    ) -> np.ndarray:
        """Color one object metric image using CellProfiler-style masked RGB output."""
        import matplotlib
        from matplotlib.cm import ScalarMappable

        cmap_name = str(colormap_name).strip() or "Default"
        if cmap_name.lower() == "default":
            cmap_name = "viridis"
        scalar_mappable = ScalarMappable(cmap=matplotlib.colormaps[cmap_name])
        rgb = scalar_mappable.to_rgba(metric_image)[:, :, :3]
        rgb[self.labels <= 0] = 0
        return rgb
