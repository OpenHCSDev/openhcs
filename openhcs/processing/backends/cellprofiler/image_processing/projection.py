"""CellProfiler-compatible image projection backend."""

from __future__ import annotations

from arraypipe.array_artifacts.payload_kinds import ImageArtifactType
from arraypipe.array_callable.processing_contracts import VolumetricToSliceContract
from arraypipe.measurements.measurement_row_materialization import DataclassMeasurementColumnarRows
from arraypipe.memory.decorators import numpy

from openhcs.interop.cellprofiler.module_artifact_declarations import (
    MeasurementArtifactOutputModule,
)
from collections.abc import Callable
from dataclasses import dataclass
from enum import Enum
import numpy as np
from python_introspect import public_names_from_objects
from openhcs.interop.cellprofiler.setting_names import SettingNameFamily
from openhcs.interop.cellprofiler.settings_binder import (
    SettingToKeywordBinding,
    cellprofiler_enum_setting_parser,
    parse_cellprofiler_float,
)


def _average_projection(stack: np.ndarray, _frequency: float) -> np.ndarray:
    return np.mean(stack, axis=0)


def _maximum_projection(stack: np.ndarray, _frequency: float) -> np.ndarray:
    return np.max(stack, axis=0)


def _minimum_projection(stack: np.ndarray, _frequency: float) -> np.ndarray:
    return np.min(stack, axis=0)


def _sum_projection(stack: np.ndarray, _frequency: float) -> np.ndarray:
    return np.sum(stack, axis=0)


def _variance_projection(stack: np.ndarray, _frequency: float) -> np.ndarray:
    return np.var(stack.astype(np.float64), axis=0)


def _power_projection(stack: np.ndarray, frequency: float) -> np.ndarray:
    float_stack = stack.astype(np.float64)
    depth, height, width = float_stack.shape
    summed = np.sum(float_stack, axis=0)
    power_image = np.zeros((height, width), dtype=np.complex128)
    power_mask = np.zeros((height, width), dtype=np.complex128)
    for index in range(depth):
        multiplier = np.exp(2j * np.pi * float(index) / frequency)
        power_image += multiplier * float_stack[index]
        power_mask += multiplier
    power_image -= summed * power_mask / depth
    return (power_image * np.conj(power_image)).real


def _brightfield_projection(stack: np.ndarray, _frequency: float) -> np.ndarray:
    float_stack = stack.astype(np.float64)
    norm0 = np.mean(float_stack[0])
    bright_max = float_stack[0].copy()
    bright_min = float_stack[0].copy()
    for index in range(1, float_stack.shape[0]):
        norm = np.mean(float_stack[index])
        normalized = float_stack[index] * norm0 / norm if norm > 0 else float_stack[index]
        max_mask = bright_max < normalized
        min_mask = bright_min > normalized
        bright_min[min_mask] = normalized[min_mask]
        bright_max[max_mask] = normalized[max_mask]
        bright_min[max_mask] = bright_max[max_mask]
    return bright_max - bright_min


def _mask_projection(stack: np.ndarray, _frequency: float) -> np.ndarray:
    return np.all(stack > 0, axis=0)


class ProjectionType(Enum):
    _compute_fn: Callable[[np.ndarray, float], np.ndarray]

    def __new__(
        cls,
        value: str,
        compute_fn: Callable[[np.ndarray, float], np.ndarray],
    ) -> ProjectionType:
        member = object.__new__(cls)
        member._value_ = value
        member._compute_fn = compute_fn
        return member

    AVERAGE = ("Average", _average_projection)
    MAXIMUM = ("Maximum", _maximum_projection)
    MINIMUM = ("Minimum", _minimum_projection)
    SUM = ("Sum", _sum_projection)
    VARIANCE = ("Variance", _variance_projection)
    POWER = ("Power", _power_projection)
    BRIGHTFIELD = ("Brightfield", _brightfield_projection)
    MASK = ("Mask", _mask_projection)

    def apply(self, stack: np.ndarray, frequency: float) -> np.ndarray:
        """Return the projected float32 image for this projection mode."""
        return self._compute_fn(stack, frequency).astype(np.float32)


@dataclass(frozen=True, slots=True)
class ProjectionStats:
    projection_type: str
    input_slices: int
    output_min: float
    output_max: float
    output_mean: float


@numpy(contract=VolumetricToSliceContract)
def make_projection(
    image: np.ndarray,
    projection_type: ProjectionType = ProjectionType.AVERAGE,
    frequency: float = 6.0,
) -> tuple[np.ndarray, DataclassMeasurementColumnarRows]:
    """Combine a stack of 2-D images into a single 2-D projection image."""
    stack = image[np.newaxis, :, :] if image.ndim == 2 else image
    result = projection_type.apply(stack, frequency)
    stats = ProjectionStats(
        projection_type=projection_type.value,
        input_slices=stack.shape[0],
        output_min=float(np.min(result)),
        output_max=float(np.max(result)),
        output_mean=float(np.mean(result)),
    )
    return (
        result,
        DataclassMeasurementColumnarRows(
            (stats,),
            row_type=ProjectionStats,
        ),
    )


class MakeProjectionModule(MeasurementArtifactOutputModule):
    module_name = "MakeProjection"
    function_name = "make_projection"
    image_input_setting = SettingNameFamily("Select the input image")
    image_output_setting = SettingNameFamily("Name the output image")
    setting_bindings = (
        SettingToKeywordBinding.input(image_input_setting, ImageArtifactType),
        SettingToKeywordBinding.output(image_output_setting, ImageArtifactType),
        SettingToKeywordBinding(
            "Type of projection",
            "projection_type",
            cellprofiler_enum_setting_parser(ProjectionType),
        ),
        SettingToKeywordBinding(
            "Frequency",
            "frequency",
            parse_cellprofiler_float,
        ),
    )


__all__ = public_names_from_objects(
    ProjectionStats,
    ProjectionType,
    make_projection,
)
