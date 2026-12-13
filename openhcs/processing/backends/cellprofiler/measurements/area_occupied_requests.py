from __future__ import annotations

from dataclasses import dataclass
from enum import Enum
from typing import Annotated, Optional, Sequence, Tuple

import numpy as np
from arraypipe.artifacts.payload_kinds import (
    ImageArtifactType,
    ObjectLabelsArtifactType,
)
from arraypipe.artifacts.specs import ArtifactSpec
from arraypipe.callable.callable_contract import CallableContract
from arraypipe.callable.callable_declarations import KeywordRuntimeParameter
from arraypipe.measurements.runtime_measurements import MeasurementRowAxisField
from arraypipe.object_labels.object_label_storage import object_label_dense_array
from arraypipe.object_labels.runtime_object_labels import ObjectLabelValue
from arraypipe.payload.runtime_array_values import RuntimeArrayData
from arraypipe.payload.runtime_plane_projection import RuntimeSliceInvariantValue
from arraypipe.payload.runtime_slice_projection import RuntimeSliceProjection

from arraypipe.artifacts.kinds import ArtifactType
from arraypipe.pipeline.function_contracts import resolved_callable_parameter
from arraypipe.steps.function_runtime import RuntimeCallableKwargs

from openhcs.interop.cellprofiler.cellprofiler_literals import CellProfilerLiteralEnumMixin
from openhcs.interop.cellprofiler.runtime.artifact_binding import RuntimeInputBindingRequest
from openhcs.interop.cellprofiler.runtime.field_derived_measurement_features import MeasurementFeatureRecord
from openhcs.interop.cellprofiler.runtime.measurement_image_requests import CellProfilerImageRequest
from openhcs.interop.cellprofiler.runtime.object_input_policies import ObjectLabelsInputBindingMixin
from openhcs.interop.cellprofiler.runtime.primary_image_input_policies import ObjectLabelDrivenPrimaryImageInputPolicy
from openhcs.interop.cellprofiler.settings_binder import SettingToKeywordBinding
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


class AreaOccupiedRuntimeInputPolicy(
    ObjectLabelsInputBindingMixin,
    ObjectLabelDrivenPrimaryImageInputPolicy,
):
    """Bind AreaOccupied row identities from the declared artifact contract."""

    binds_without_declared_inputs = True

    @classmethod
    def primary_image_domain_input_binding(cls) -> SettingToKeywordBinding:
        return cls.objects_binding

    @classmethod
    def primary_image_inputs(
        cls, contract: CallableContract, declared_inputs: tuple[ArtifactSpec, ...],
    ) -> tuple[ArtifactSpec, ...]:
        """Binary operands retain their declared main-image domain."""
        del cls, contract
        return tuple(spec for spec in declared_inputs if spec.artifact_type is ImageArtifactType if spec.is_unbound_primary_input())

    @classmethod
    def primary_image_domain_specs(
        cls, domain_inputs: tuple[ArtifactSpec, ...],
    ) -> tuple[ArtifactSpec, ...]:
        """Each object operand owns its independent source-qualified row."""
        if not domain_inputs:
            raise ValueError(f"{cls.__name__} requires an object operand input.")
        return domain_inputs

    @classmethod
    def invocation_domain_inputs(
        cls, contract: CallableContract, declared_inputs: tuple[ArtifactSpec, ...],
    ) -> tuple[ArtifactSpec, ...]:
        image_inputs = cls.primary_image_inputs(contract, declared_inputs)
        return image_inputs or super().invocation_domain_inputs(contract, declared_inputs)

    @classmethod
    def project_invocation_image_request(
        cls, *, image_request: CellProfilerImageRequest,
        runtime_kwargs: RuntimeCallableKwargs,
    ) -> CellProfilerImageRequest:
        rows = runtime_kwargs[AreaOccupiedRowsRuntimeParameter.require_parameter_name()]
        if any(row.operand.is_binary_image for row in rows):
            return image_request
        return super().project_invocation_image_request(
            image_request=image_request, runtime_kwargs=runtime_kwargs,
        )

    @classmethod
    def bind_runtime_inputs(
        cls,
        request: RuntimeInputBindingRequest,
    ) -> dict[str, object]:
        bound = super().bind_runtime_inputs(request)
        rows = cls._runtime_rows(request)
        return {
            **bound,
            AreaOccupiedRowsRuntimeParameter.require_parameter_name(): rows,
        }

    @classmethod
    def _runtime_rows(
        cls,
        request: RuntimeInputBindingRequest,
    ) -> tuple[AreaOccupiedRow, ...]:
        operand_parameter_name = cls.operand_choices_binding.require_parameter_name()
        operand_literals = (
            request.kwargs[operand_parameter_name]
            if operand_parameter_name in request.kwargs
            else resolved_callable_parameter(
                request.func,
                operand_parameter_name,
            ).default
        )
        operands = tuple(
            OperandChoice.from_literal(value) for value in operand_literals
        )
        row_sources = cls._row_sources(request, operands)
        return tuple(
            AreaOccupiedRow(operand=operand, input_name=source.name)
            for operand, source in zip(operands, row_sources, strict=True)
        )

    @classmethod
    def _row_sources(
        cls,
        request: RuntimeInputBindingRequest,
        operands: tuple[OperandChoice, ...],
    ) -> tuple[ArtifactSpec, ...]:
        image_inputs = iter(request.primary_image_inputs)
        object_inputs = iter(request.object_inputs)
        row_sources: list[ArtifactSpec] = []
        try:
            for operand in operands:
                row_sources.append(
                    operand.next_item(
                        binary_iter=image_inputs,
                        objects_iter=object_inputs,
                    )
                )
        except StopIteration as exc:
            raise ValueError(
                "MeasureImageAreaOccupied operand choices do not match declared "
                "image/object artifact inputs."
            ) from exc
        remaining_images = tuple(image_inputs)
        remaining_objects = tuple(object_inputs)
        if remaining_images or remaining_objects:
            raise ValueError(
                "MeasureImageAreaOccupied declared artifact inputs exceed operand "
                f"rows: extra_images={[spec.name for spec in remaining_images]!r}, "
                f"extra_objects={[spec.name for spec in remaining_objects]!r}."
            )
        return tuple(row_sources)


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

    @classmethod
    def from_area(
        cls,
        *,
        area_occupied: float,
        perimeter: float,
        total_area: float,
        slice_index: int = 0,
        source_image_name: str | None = None,
    ) -> AreaOccupiedMeasurement:
        return cls(
            slice_index=slice_index,
            area_occupied=area_occupied,
            perimeter=perimeter,
            total_area=total_area,
            source_image_name=source_image_name,
        )


@dataclass(frozen=True, kw_only=True)
class AreaOccupiedSliceRequestFields:
    """Shared slice index and optional source image name on area-occupied requests."""

    __slots__ = ()
    slice_index: int = 0
    source_image_name: str | None = None


@dataclass(frozen=True, slots=True)
class BinaryAreaOccupiedRequest(AreaOccupiedSliceRequestFields):
    """Measure occupied area for one binary image plane."""

    image: np.ndarray

    def measure(self) -> AreaOccupiedMeasurement:
        binary_mask = self.image > 0
        area_occupied, perimeter_value = binary_area_and_perimeter_2d(binary_mask)
        return AreaOccupiedMeasurement.from_area(
            area_occupied=area_occupied,
            perimeter=perimeter_value,
            total_area=float(np.prod(self.image.shape)),
            slice_index=self.slice_index,
            source_image_name=self.source_image_name,
        )


@dataclass(frozen=True, slots=True)
class ObjectLabelsAreaOccupiedRequest(AreaOccupiedSliceRequestFields):
    """Measure occupied area for one object-label plane."""

    labels: ObjectLabelValue

    def measure(self) -> AreaOccupiedMeasurement:
        label_array = object_label_dense_array(self.labels)
        if label_array.ndim != 2:
            raise ValueError(
                "MeasureImageAreaOccupied requires object labels already projected "
                f"to one 2-D plane, got shape {label_array.shape!r}."
            )
        area_occupied, perimeter_value = label_area_and_perimeter(label_array)
        return AreaOccupiedMeasurement.from_area(
            area_occupied=area_occupied,
            perimeter=perimeter_value,
            total_area=float(np.prod(label_array.shape)),
            slice_index=self.slice_index,
            source_image_name=self.source_image_name,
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


@dataclass(frozen=True, kw_only=True)
class VolumeOccupiedMetrics:
    """Shared 3D volume-occupied scalar metrics."""

    volume_occupied: float
    surface_area: float
    total_volume: float


@dataclass(frozen=True, slots=True, kw_only=True)
class VolumeOccupiedMeasurement(VolumeOccupiedMetrics):
    """Measurements for volume occupied analysis (3D)."""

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


@dataclass(frozen=True, slots=True)
class SurfaceAreaRequest:
    """Compute rounded surface area for one 3D label image."""

    label_image: np.ndarray
    spacing: Optional[Tuple[float, ...]] = None

    def surface_area(self) -> float:

        spacing = self.spacing
        label_image = np.asarray(self.label_image)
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


@dataclass(frozen=True, slots=True, kw_only=True)
class VolumeOccupiedRequest(VolumeOccupiedMetrics):
    """Materialize a volume-occupied measurement from voxel totals."""

    @classmethod
    def measure(
        cls,
        label_image: np.ndarray,
        *,
        spacing: Optional[Tuple[float, ...]] = None,
    ) -> VolumeOccupiedMeasurement:
        label_array = np.asarray(label_image, dtype=np.int32)
        volume_occupied = float(np.count_nonzero(label_array))
        surface_area_value = (
            SurfaceAreaRequest(label_array, spacing=spacing).surface_area()
            if volume_occupied > 0
            else 0.0
        )
        return cls(
            volume_occupied=volume_occupied,
            surface_area=surface_area_value,
            total_volume=float(np.prod(label_array.shape)),
        ).measurement()

    def measurement(self) -> VolumeOccupiedMeasurement:
        return VolumeOccupiedMeasurement.from_volume(
            volume_occupied=self.volume_occupied,
            surface_area=self.surface_area,
            total_volume=self.total_volume,
        )


VolumeOccupiedVoxelSpacingInput = Annotated[
    Optional[Tuple[float, float, float]],
    (
        "Physical voxel spacing in (z, y, x) order used to scale surface-area "
        "measurements."
    ),
]
