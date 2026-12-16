from __future__ import annotations

from dataclasses import dataclass
from enum import Enum
from typing import Annotated, Optional, Sequence, Tuple

import numpy as np
from arraypipe.artifacts.payload_kinds import (
    ImageArtifactType,
    ObjectLabelsArtifactType,
)
from arraypipe.callable.callable_declarations import KeywordRuntimeParameter
from arraypipe.measurements.runtime_measurements import MeasurementRowAxisField
from arraypipe.object_labels.object_label_storage import object_label_dense_array
from arraypipe.object_labels.runtime_object_labels import ObjectLabelValue
from arraypipe.payload.runtime_array_values import RuntimeArrayData
from arraypipe.payload.runtime_plane_projection import RuntimeSliceInvariantValue
from arraypipe.payload.runtime_slice_projection import RuntimeSliceProjection

from arraypipe.artifacts.kinds import ArtifactType

from openhcs.interop.cellprofiler.cellprofiler_literals import CellProfilerLiteralEnumMixin
from openhcs.interop.cellprofiler.runtime.field_derived_measurement_features import MeasurementFeatureRecord
from openhcs.processing.backends.analysis.region_properties import (
    binary_area_and_perimeter_2d,
    label_area_and_rounded_perimeter_2d,
)
from skimage.measure import marching_cubes
from skimage.measure import mesh_surface_area


class OperandChoice(CellProfilerLiteralEnumMixin, Enum):
    BINARY_IMAGE = "binary_image"
    OBJECTS = "objects"

    @property
    def is_binary_image(self) -> bool:
        return self is OperandChoice.BINARY_IMAGE

    @property
    def is_objects(self) -> bool:
        return self is OperandChoice.OBJECTS

    @property
    def artifact_type(self) -> type[ArtifactType]:
        if self is OperandChoice.BINARY_IMAGE:
            return ImageArtifactType
        return ObjectLabelsArtifactType

    @property
    def cellprofiler_mode_label(self) -> str:
        if self is OperandChoice.BINARY_IMAGE:
            return "Binary image"
        return "Objects"

    @property
    def role_label(self) -> str:
        if self is OperandChoice.BINARY_IMAGE:
            return "binary image"
        return "object"

    def choose(self, *, binary_value, objects_value):
        """Return the value owned by this operand kind."""
        if self is OperandChoice.BINARY_IMAGE:
            return binary_value
        return objects_value

    def next_item(self, *, binary_iter, objects_iter):
        """Advance the iterator matching this operand kind."""
        return next(self.choose(binary_value=binary_iter, objects_value=objects_iter))


@dataclass(frozen=True, slots=True)
class AreaOccupiedRow(RuntimeSliceInvariantValue):
    """One authoritative AreaOccupied operand and artifact-identity row."""

    operand: OperandChoice
    input_name: str

    def __post_init__(self) -> None:
        if not self.input_name.strip():
            raise ValueError("AreaOccupiedRow.input_name must be a non-empty string.")
        if self.input_name != self.input_name.strip():
            raise ValueError("AreaOccupiedRow.input_name must already be normalized.")

    @property
    def artifact_type(self) -> type[ArtifactType]:
        return self.operand.artifact_type


class AreaOccupiedRowsRuntimeParameter(KeywordRuntimeParameter):
    """Runtime-bound AreaOccupied rows resolved from the compiled contract."""

    parameter_name = "area_occupied_rows"
    annotation_type = Sequence[AreaOccupiedRow]
    parameter_default = ()


@dataclass
class AreaOccupiedMeasurement(MeasurementFeatureRecord):
    """Measurements for area occupied analysis."""

    slice_index: Annotated[int, MeasurementRowAxisField.SLICE_INDEX]
    area_occupied: float
    perimeter: float
    total_area: float
    source_image_name: Annotated[
        str | None,
        MeasurementRowAxisField.SOURCE_IMAGE_NAME,
    ] = None


def measure_binary_area_occupied(
    image: np.ndarray,
    *,
    slice_index: int = 0,
    source_image_name: str | None = None,
) -> AreaOccupiedMeasurement:
    """Measure occupied area for one binary image plane."""
    binary_mask = image > 0
    area_occupied, perimeter_value = binary_area_and_perimeter_2d(binary_mask)
    return AreaOccupiedMeasurement(
        area_occupied=area_occupied,
        perimeter=perimeter_value,
        total_area=float(np.prod(image.shape)),
        slice_index=slice_index,
        source_image_name=source_image_name,
    )


def measure_object_labels_area_occupied(
    labels: ObjectLabelValue,
    *,
    slice_index: int = 0,
    source_image_name: str | None = None,
) -> AreaOccupiedMeasurement:
    """Measure occupied area for one object-label plane."""
    label_array = object_label_dense_array(labels)
    if label_array.ndim != 2:
        raise ValueError(
            "MeasureImageAreaOccupied requires object labels already projected "
            f"to one 2-D plane, got shape {label_array.shape!r}."
        )
    area_occupied, perimeter_value = label_area_and_perimeter(label_array)
    return AreaOccupiedMeasurement(
        area_occupied=area_occupied,
        perimeter=perimeter_value,
        total_area=float(np.prod(label_array.shape)),
        slice_index=slice_index,
        source_image_name=source_image_name,
    )


def _binary_images_from_payload(
    image: RuntimeArrayData,
    binary_image_names: tuple[str, ...],
) -> tuple[np.ndarray, ...]:
    if not binary_image_names:
        return ()
    return image.metadata.plane_axis.binary_images_from_payload(
        image, binary_image_names, RuntimeSliceProjection
    )


def label_area_and_perimeter(labels: np.ndarray) -> tuple[float, float]:
    label_array = object_label_dense_array(labels)
    if label_array.ndim != 2:
        raise ValueError(
            "Area-occupied label measurement requires one projected 2-D plane, "
            f"got shape {label_array.shape!r}."
        )
    return _label_plane_area_and_perimeter(label_array)


def _label_plane_area_and_perimeter(labels: np.ndarray) -> tuple[float, float]:
    labels_array = object_label_dense_array(labels, dtype=np.int32)
    return label_area_and_rounded_perimeter_2d(labels_array)


@dataclass(frozen=True, slots=True, kw_only=True)
class VolumeOccupiedMeasurement:
    """Measurements for volume occupied analysis (3D)."""

    volume_occupied: float
    surface_area: float
    total_volume: float
    slice_index: Annotated[int, MeasurementRowAxisField.SLICE_INDEX]

    @classmethod
    def from_volume(
        cls, *, volume_occupied: float, surface_area: float, total_volume: float
    ) -> VolumeOccupiedMeasurement:
        return cls(
            slice_index=0,
            volume_occupied=volume_occupied,
            surface_area=surface_area,
            total_volume=total_volume,
        )


def _surface_area(
    label_image: np.ndarray,
    spacing: Optional[Tuple[float, ...]] = None,
) -> float:
    """Compute rounded surface area for one 3D label image."""
    label_image = np.asarray(label_image)
    if spacing is None:
        spacing = (1.0,) * label_image.ndim
    unique_labels = np.unique(label_image)
    unique_labels = unique_labels[unique_labels != 0]
    if len(unique_labels) == 0:
        return 0.0
    total_surface = 0.0
    for label in unique_labels:
        binary_mask = (label_image == label).astype(np.float32)
        try:
            verts, faces, _, _ = marching_cubes(
                binary_mask, spacing=spacing, level=0.5, method="lorensen"
            )
            total_surface += mesh_surface_area(verts, faces)
        except (ValueError, RuntimeError):
            continue
    return float(np.round(total_surface))


def measure_volume_occupied(
    label_image: np.ndarray,
    *,
    spacing: Optional[Tuple[float, ...]] = None,
) -> VolumeOccupiedMeasurement:
    """Materialize a volume-occupied measurement from voxel totals."""
    label_array = np.asarray(label_image, dtype=np.int32)
    volume_occupied = float(np.count_nonzero(label_array))
    surface_area_value = (
        _surface_area(label_array, spacing=spacing) if volume_occupied > 0 else 0.0
    )
    return VolumeOccupiedMeasurement.from_volume(
        volume_occupied=volume_occupied,
        surface_area=surface_area_value,
        total_volume=float(np.prod(label_array.shape)),
    )


VolumeOccupiedVoxelSpacingInput = Annotated[
    Optional[Tuple[float, float, float]],
    (
        "Physical voxel spacing in (z, y, x) order used to scale surface-area "
        "measurements."
    ),
]
