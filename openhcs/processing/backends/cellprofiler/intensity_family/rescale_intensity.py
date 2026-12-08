from __future__ import annotations

from abc import ABC, abstractmethod
from collections.abc import Mapping
from dataclasses import dataclass
from enum import Enum
from types import MappingProxyType
from typing import ClassVar

import numpy as np
from metaclass_registry import AutoRegisterMeta

from openhcs.core.artifacts.kinds import ImageArtifactType
from openhcs.core.artifacts.plans import ArtifactInputPlan
from openhcs.core.artifacts.relations import SourceStackLineageSourceRelation
from openhcs.core.artifacts.specs import ArtifactSpecCollection
from openhcs.core.callable.callable_decorators import runtime_image_execution_mode
from openhcs.core.callable.processing_contracts import Pure2DContract, Pure3DContract
from openhcs.core.memory import numpy as numpy_decorator
from openhcs.core.payload.aligned_image_payload import FullStackExecution
from openhcs.core.payload.runtime_image_values import ImagePayload
from openhcs.interop.cellprofiler.module_declarations import (
    CellProfilerModule,
    ValidatedHighConfidenceModule,
)
from openhcs.interop.cellprofiler.module_settings import BoundModuleSettings
from openhcs.interop.cellprofiler.parser import ModuleBlock
from openhcs.interop.cellprofiler.setting_names import (
    optional_setting_value,
    required_setting_value,
)
from openhcs.interop.cellprofiler.settings_binder import (
    ModuleOnlySettingBinding,
    SettingsBinder,
    SettingToKeywordBinding,
    cellprofiler_enum_setting_parser,
    coerce_cellprofiler_enum,
    normalize_cellprofiler_setting_name,
    parse_cellprofiler_float,
)
from openhcs.processing.backends.cellprofiler.intensity_family.object_intensity_backend import ImageIntensityOutput
from openhcs.processing.backends.cellprofiler.shared.enum_attributes import CellProfilerEnumAttributeMixin


class RescaleMethod(CellProfilerEnumAttributeMixin, Enum):
    """Closed CellProfiler rescale modes with intensity-scale policy metadata."""

    __cellprofiler_attribute_names__ = (
        "_can_preserve_unit_interval_scale",
        "_requires_unit_destination_range",
    )
    STRETCH = ("stretch", True, False)
    MANUAL_INPUT_RANGE = ("manual_input_range", True, False)
    MANUAL_IO_RANGE = ("manual_io_range", True, True)
    DIVIDE_BY_IMAGE_MINIMUM = ("divide_by_image_minimum", False, False)
    DIVIDE_BY_IMAGE_MAXIMUM = ("divide_by_image_maximum", False, False)
    DIVIDE_BY_VALUE = ("divide_by_value", False, False)

    def preserves_unit_interval_intensity_scale(
        self,
        *,
        source_range: tuple[float, float],
        destination_range: tuple[float, float],
    ) -> bool:
        """Return whether this mode preserves a proven unit-interval scale."""
        if not self._can_preserve_unit_interval_scale:
            return False
        source_low, source_high = source_range
        if not (np.isclose(source_low, 0.0) and np.isclose(source_high, 1.0)):
            return False
        if not self._requires_unit_destination_range:
            return True
        destination_low, destination_high = destination_range
        return np.isclose(destination_low, 0.0) and np.isclose(destination_high, 1.0)


class AutomaticLow(Enum):
    CUSTOM = "custom"
    EACH_IMAGE = "each_image"


class AutomaticHigh(Enum):
    CUSTOM = "custom"
    EACH_IMAGE = "each_image"


class RescaleIntensityModule(ValidatedHighConfidenceModule, CellProfilerModule):
    module_name = "RescaleIntensity"
    function_name = "rescale_intensity"
    setting_bindings = (
        SettingToKeywordBinding.input("Select the input image", ImageArtifactType),
        ModuleOnlySettingBinding(
            "Select image to match in maximum intensity"
        ),
        SettingToKeywordBinding.output("Name the output image", ImageArtifactType),
        SettingToKeywordBinding(
            "Rescaling method",
            "rescale_method",
            cellprofiler_enum_setting_parser(RescaleMethod),
        ),
        SettingToKeywordBinding(
            "Method to calculate the minimum intensity",
            "automatic_low",
            cellprofiler_enum_setting_parser(AutomaticLow),
        ),
        SettingToKeywordBinding(
            "Method to calculate the maximum intensity",
            "automatic_high",
            cellprofiler_enum_setting_parser(AutomaticHigh),
        ),
        SettingToKeywordBinding(
            "Lower intensity limit for the input image",
            "source_low",
            parse_cellprofiler_float,
        ),
        SettingToKeywordBinding(
            "Upper intensity limit for the input image",
            "source_high",
            parse_cellprofiler_float,
        ),
        SettingToKeywordBinding(
            "Divisor value", "divisor_value", parse_cellprofiler_float
        ),
    )
    ignored_settings = ("Divisor measurement",)
    range_settings: ClassVar[Mapping[str, tuple[str, str]]] = MappingProxyType(
        {
            "Intensity range for the input image": ("source_low", "source_high"),
            "Intensity range for the output image": ("dest_low", "dest_high"),
        }
    )

    @classmethod
    def artifact_output_relations(
        cls,
        module,
        *,
        invocation_key,
        step_context,
        binding,
        name,
        artifact_inputs: ArtifactSpecCollection,
        output_position: int,
    ):
        """Anchor output context to the image being rescaled."""

        del invocation_key, step_context, binding, name, output_position
        source = artifact_inputs.require_by_name_and_artifact_type(
            required_setting_value(
                module,
                cls.declared_artifact_bindings(
                    plan_type=ArtifactInputPlan,
                    artifact_type=ImageArtifactType,
                )[0].setting_name,
            ),
            ImageArtifactType,
        )
        return (SourceStackLineageSourceRelation(source=source.ref()),)

    @classmethod
    def bind_settings(
        cls,
        module: ModuleBlock,
        *,
        binder: SettingsBinder,
    ) -> BoundModuleSettings:
        bound = cls._bind_declared_settings(module, binder=binder)
        kwargs = dict(bound.kwargs)
        unmapped_kwargs = dict(bound.unmapped_kwargs)
        for setting_name, target_names in cls.range_settings.items():
            value = optional_setting_value(module, setting_name)
            if value is None:
                continue
            parsed_range = binder.parse_value(setting_name, value)
            if not isinstance(parsed_range, tuple) or len(parsed_range) != 2:
                raise ValueError(
                    f"{module.name} {setting_name!r} must contain two values, "
                    f"got {value!r}."
                )
            kwargs[target_names[0]], kwargs[target_names[1]] = parsed_range
            unmapped_kwargs.pop(
                normalize_cellprofiler_setting_name(setting_name),
                None,
            )
        return cls._finalize_bound_settings(
            module,
            binder=binder,
            bound=BoundModuleSettings(kwargs, unmapped_kwargs),
        )


@dataclass(frozen=True)
class RescaleIntensityContext:
    """Normalized settings and image data for one intensity rescale operation."""

    data: np.ndarray
    automatic_low: AutomaticLow
    automatic_high: AutomaticHigh
    source_low: float
    source_high: float
    dest_low: float
    dest_high: float
    divisor_value: float

    @classmethod
    def from_settings(
        cls,
        image: ImagePayload,
        *,
        automatic_low: AutomaticLow,
        automatic_high: AutomaticHigh,
        source_low: float,
        source_high: float,
        dest_low: float,
        dest_high: float,
        divisor_value: float,
    ) -> RescaleIntensityContext:
        source_data = np.asarray(ImagePayload.of(image).data)
        return cls(
            data=source_data.astype(np.float32, copy=False),
            automatic_low=coerce_cellprofiler_enum(AutomaticLow, automatic_low),
            automatic_high=coerce_cellprofiler_enum(AutomaticHigh, automatic_high),
            source_low=source_low,
            source_high=source_high,
            dest_low=dest_low,
            dest_high=dest_high,
            divisor_value=divisor_value,
        )

    @property
    def source_range(self) -> tuple[float, float]:
        return rescale_source_range(
            self.data,
            self.automatic_low,
            self.automatic_high,
            self.source_low,
            self.source_high,
        )

    def preserves_unit_interval_intensity_scale(
        self, rescale_method: RescaleMethod
    ) -> bool:
        """Return whether declared rescale settings are a unit-interval identity."""
        return rescale_method.preserves_unit_interval_intensity_scale(
            source_range=self.source_range,
            destination_range=(self.dest_low, self.dest_high),
        )

    def linearly_rescaled(
        self, source_range: tuple[float, float], destination_range: tuple[float, float]
    ) -> np.ndarray:
        """Rescale with CellProfiler/skimage tuple-range clipping semantics."""
        source_low, source_high = source_range
        destination_low, destination_high = destination_range
        result = np.empty_like(self.data, dtype=np.float32)
        np.clip(self.data, source_low, source_high, out=result)
        if source_low == source_high:
            np.clip(result, destination_low, destination_high, out=result)
            return result
        result -= source_low
        result /= source_high - source_low
        result *= destination_high - destination_low
        result += destination_low
        return result

    def divided_by(self, divisor: float) -> np.ndarray:
        """Return image data divided by a scalar as a float32 result."""
        result = np.empty_like(self.data, dtype=np.float32)
        np.divide(self.data, divisor, out=result)
        return result


class RescaleMethodRunner(ABC, metaclass=AutoRegisterMeta):
    """Registered implementation for one CellProfiler rescale method."""

    __registry_key__ = "rescale_method"
    __skip_if_no_key__ = True
    rescale_method: ClassVar[RescaleMethod | None] = None

    @classmethod
    def for_method(cls, method: RescaleMethod) -> RescaleMethodRunner:
        return cls.__registry__[method]()

    @abstractmethod
    def run(self, context: RescaleIntensityContext) -> np.ndarray:
        """Return float32 rescaled image data."""


class StretchRescaleMethodRunner(RescaleMethodRunner):
    """Stretch image intensities to the unit interval."""

    rescale_method = RescaleMethod.STRETCH

    def run(self, context: RescaleIntensityContext) -> np.ndarray:
        in_min = np.min(context.data)
        in_max = np.max(context.data)
        if in_min == in_max:
            return np.zeros_like(context.data)
        source_low = float(in_min)
        source_high = float(in_max)
        result = np.empty_like(context.data, dtype=np.float32)
        np.subtract(context.data, source_low, out=result)
        result /= source_high - source_low
        # Retain the legacy destination-offset pass for exact signed-zero semantics.
        result += 0.0
        return result


class ManualInputRangeRescaleMethodRunner(RescaleMethodRunner):
    """Rescale from a declared input range to the unit interval."""

    rescale_method = RescaleMethod.MANUAL_INPUT_RANGE

    def run(self, context: RescaleIntensityContext) -> np.ndarray:
        return context.linearly_rescaled(context.source_range, (0.0, 1.0))


class ManualIoRangeRescaleMethodRunner(RescaleMethodRunner):
    """Rescale from a declared input range to a declared output range."""

    rescale_method = RescaleMethod.MANUAL_IO_RANGE

    def run(self, context: RescaleIntensityContext) -> np.ndarray:
        return context.linearly_rescaled(
            context.source_range, (context.dest_low, context.dest_high)
        )


class DivideByImageMinimumRescaleMethodRunner(RescaleMethodRunner):
    """Divide image intensities by the image minimum."""

    rescale_method = RescaleMethod.DIVIDE_BY_IMAGE_MINIMUM

    def run(self, context: RescaleIntensityContext) -> np.ndarray:
        src_min = np.min(context.data)
        if src_min == 0.0:
            raise ZeroDivisionError("Cannot divide pixel intensity by 0.")
        return context.divided_by(float(src_min))


class DivideByImageMaximumRescaleMethodRunner(RescaleMethodRunner):
    """Divide image intensities by the image maximum."""

    rescale_method = RescaleMethod.DIVIDE_BY_IMAGE_MAXIMUM

    def run(self, context: RescaleIntensityContext) -> np.ndarray:
        src_max = np.max(context.data)
        if src_max == 0.0:
            src_max = 1.0
        return context.divided_by(float(src_max))


class DivideByValueRescaleMethodRunner(RescaleMethodRunner):
    """Divide image intensities by a declared scalar."""

    rescale_method = RescaleMethod.DIVIDE_BY_VALUE

    def run(self, context: RescaleIntensityContext) -> np.ndarray:
        if context.divisor_value == 0.0:
            raise ZeroDivisionError("Cannot divide pixel intensity by 0.")
        return context.divided_by(context.divisor_value)


@runtime_image_execution_mode(FullStackExecution)
@numpy_decorator(contract=Pure2DContract)
def rescale_intensity(
    image: ImagePayload,
    rescale_method: RescaleMethod = RescaleMethod.STRETCH,
    automatic_low: AutomaticLow = AutomaticLow.EACH_IMAGE,
    automatic_high: AutomaticHigh = AutomaticHigh.EACH_IMAGE,
    source_low: float = 0.0,
    source_high: float = 1.0,
    dest_low: float = 0.0,
    dest_high: float = 1.0,
    divisor_value: float = 1.0,
) -> ImageIntensityOutput:
    """Rescale CellProfiler image intensity using its declared range policy.

    Args:
        dest_low: Output intensity assigned to the lower destination endpoint
            when the selected method maps into a declared output range.
        dest_high: Output intensity assigned to the upper destination endpoint
            when the selected method maps into a declared output range.
    """
    context = RescaleIntensityContext.from_settings(
        image,
        automatic_low=automatic_low,
        automatic_high=automatic_high,
        source_low=source_low,
        source_high=source_high,
        dest_low=dest_low,
        dest_high=dest_high,
        divisor_value=divisor_value,
    )
    rescaled = RescaleMethodRunner.for_method(rescale_method).run(context)
    metadata = image.metadata
    if not context.preserves_unit_interval_intensity_scale(rescale_method):
        metadata = metadata.without_unit_interval_intensity_scale()
    return image.with_pixels(rescaled, metadata=metadata)


def rescale_source_range(
    data: np.ndarray,
    automatic_low: AutomaticLow,
    automatic_high: AutomaticHigh,
    source_low: float,
    source_high: float,
) -> tuple[float, float]:
    """Determine the CellProfiler source intensity range from settings."""
    src_min = (
        float(np.min(data)) if automatic_low == AutomaticLow.EACH_IMAGE else source_low
    )
    src_max = (
        float(np.max(data))
        if automatic_high == AutomaticHigh.EACH_IMAGE
        else source_high
    )
    return (src_min, src_max)


@numpy_decorator(contract=Pure3DContract)
def rescale_intensity_match_maximum(image: np.ndarray) -> np.ndarray:
    """Scale image[0] so its maximum matches image[1]'s maximum."""
    input_data = image[0].astype(np.float64)
    reference_data = image[1].astype(np.float64)
    image_max = np.max(input_data)
    reference_max = np.max(reference_data)
    if image_max == 0:
        result = input_data
    else:
        result = input_data * reference_max / image_max
    return result.astype(np.float32)[np.newaxis, :, :]
