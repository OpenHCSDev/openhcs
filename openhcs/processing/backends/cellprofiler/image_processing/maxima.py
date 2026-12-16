"""CellProfiler-compatible local maxima detection backend."""

from __future__ import annotations

from arraypipe.artifacts.payload_kinds import (
    ImageArtifactType,
    ObjectLabelsArtifactType,
)
from arraypipe.callable.function_pattern_syntax import FunctionInvocationKey
from arraypipe.callable.processing_contracts import (
    Pure2DContract,
    Pure3DContract,
)
from arraypipe.measurements.measurement_row_materialization import DataclassMeasurementColumnarRows
from arraypipe.measurements.runtime_measurements import MeasurementRowAxisField

from abc import ABC, abstractmethod
from dataclasses import dataclass
from enum import Enum

from arraypipe.memory.decorators import numpy

from openhcs.interop.cellprofiler.cellprofiler_literals import CellProfilerLiteralEnumMixin
from typing import Annotated, ClassVar
from metaclass_registry import AutoRegisterMeta
import numpy as np
import scipy.ndimage
from skimage.feature import peak_local_max
from metaclass_registry.strategies import EnumKeyedStrategyMixin
from python_introspect import public_names_from_objects
from openhcs.interop.cellprofiler.module_artifact_declarations import (
    MeasurementArtifactOutputModule,
    StandardImageInputOutputSettingsMixin,
)
from openhcs.interop.cellprofiler.parser_models import ModuleBlock
from openhcs.interop.cellprofiler.runtime.field_derived_measurement_features import MeasurementFeatureRecord
from openhcs.interop.cellprofiler.runtime.measurement_record_mixins import (
    NoObjectNameMeasurementRecordMixin,
    ProducedImageMeasurementRecordMixin,
)
from openhcs.interop.cellprofiler.setting_names import (
    SettingNameFamily,
    setting_values,
)
from openhcs.interop.cellprofiler.settings_binder import (
    SettingToKeywordBinding,
    cellprofiler_enum_setting_parser,
    coerce_cellprofiler_enum,
    parse_cellprofiler_bool,
    parse_cellprofiler_float,
    parse_cellprofiler_int,
)
from openhcs.processing.backends.cellprofiler.image_processing.flip_and_rotate import MeasurementOutputRelationsMixin

class ExcludeMode(CellProfilerLiteralEnumMixin, Enum):
    THRESHOLD = "threshold"
    MASK = "mask"
    OBJECTS = "objects"


ExcludeMode.THRESHOLD.cellprofiler_literals = ("Threshold",)
ExcludeMode.MASK.cellprofiler_literals = ("Mask",)
ExcludeMode.OBJECTS.cellprofiler_literals = ("Within Objects",)


@dataclass(frozen=True, slots=True)
class MaximaResult(MeasurementFeatureRecord):
    """OpenHCS maxima diagnostics; CellProfiler declares no native measurements."""

    slice_index: Annotated[int, MeasurementRowAxisField.SLICE_INDEX]
    maxima_count: int
    min_distance_used: int
    threshold_used: float


def _detect_maxima(
    image: np.ndarray,
    *,
    exclude_mode: ExcludeMode,
    min_distance: int,
    min_intensity: float,
    label_maxima: bool,
) -> tuple[np.ndarray, MaximaResult]:
    """Detect local maxima after applying the CP exclusion strategy."""
    effective_image = MaximaInputStrategy.for_enum_member(exclude_mode).image(image)
    threshold_abs = min_intensity if min_intensity > 0 else None
    maxima_coords = peak_local_max(
        effective_image, min_distance=min_distance, threshold_abs=threshold_abs
    )
    output = np.zeros(effective_image.shape, dtype=np.float32)
    if len(maxima_coords) > 0:
        output[tuple(maxima_coords.T)] = 1.0
    if label_maxima:
        output = scipy.ndimage.label(output > 0)[0].astype(np.float32)
    return (
        output,
        MaximaResult(
            slice_index=0,
            maxima_count=len(maxima_coords),
            min_distance_used=min_distance,
            threshold_used=threshold_abs if threshold_abs is not None else 0.0,
        ),
    )


class MaximaInputStrategy(
    EnumKeyedStrategyMixin[ExcludeMode], ABC, metaclass=AutoRegisterMeta
):
    """Build the effective maxima source image for one CP exclusion mode."""

    __registry_key__ = "exclude_mode_label"
    __enum_member_attr__ = "exclude_mode"
    exclude_mode: ClassVar[ExcludeMode | None] = None
    exclude_mode_label: ClassVar[str | None] = None

    @abstractmethod
    def image(self, image: np.ndarray) -> np.ndarray:
        """Return the effective image for peak detection."""


class ThresholdMaximaInputStrategy(MaximaInputStrategy):
    exclude_mode = ExcludeMode.THRESHOLD

    def image(self, image: np.ndarray) -> np.ndarray:
        return image.copy()


class MaskMaximaInputStrategy(MaximaInputStrategy):
    exclude_mode = ExcludeMode.MASK

    def image(self, image: np.ndarray) -> np.ndarray:
        intensity_image = image[0].copy()
        intensity_image[~image[1].astype(bool)] = 0
        return intensity_image


class ObjectMaximaInputStrategy(MaskMaximaInputStrategy):
    exclude_mode = ExcludeMode.OBJECTS


@numpy(contract=Pure2DContract)
def find_maxima(
    image: np.ndarray,
    min_distance: int = 5,
    exclude_mode: ExcludeMode = ExcludeMode.THRESHOLD,
    min_intensity: float = 0.0,
    label_maxima: bool = True,
) -> tuple[np.ndarray, DataclassMeasurementColumnarRows]:
    """Find local maxima under the requested CP exclusion policy.

    Args:
        min_distance: Minimum center-to-center separation between retained peaks,
            in pixels.
        exclude_mode: Policy for excluding background, masked, or object pixels
            from peak detection.
        min_intensity: Lowest pixel value eligible to become a maximum.
        label_maxima: Assign a distinct positive label to each peak instead of a
            binary peak mask.
    """
    maxima, result = _detect_maxima(
        image,
        exclude_mode=exclude_mode,
        min_distance=min_distance,
        min_intensity=min_intensity,
        label_maxima=label_maxima,
    )
    return (
        maxima,
        DataclassMeasurementColumnarRows((result,), row_type=MaximaResult),
    )


@numpy(contract=Pure3DContract)
def find_maxima_with_mask(
    image: np.ndarray,
    min_distance: int = 5,
    min_intensity: float = 0.0,
    label_maxima: bool = True,
) -> tuple[np.ndarray, DataclassMeasurementColumnarRows]:
    """Find local maxima within a stacked mask input."""
    maxima, result = _detect_maxima(
        image,
        exclude_mode=ExcludeMode.MASK,
        min_distance=min_distance,
        min_intensity=min_intensity,
        label_maxima=label_maxima,
    )
    return (
        maxima[np.newaxis, ...],
        DataclassMeasurementColumnarRows((result,), row_type=MaximaResult),
    )


class FindMaximaModule(
    MeasurementOutputRelationsMixin,
    StandardImageInputOutputSettingsMixin,
    NoObjectNameMeasurementRecordMixin,
    ProducedImageMeasurementRecordMixin,
    MeasurementArtifactOutputModule,
):
    module_name = "FindMaxima"
    function_name = "find_maxima"
    function_variants = ("find_maxima_with_mask",)

    label_maxima_setting = SettingNameFamily("Individually label maxima?")
    min_distance_setting = SettingNameFamily("Minimum distance between maxima")
    exclude_mode_setting = SettingNameFamily("Method for excluding background")
    min_intensity_setting = SettingNameFamily("Specify the minimum intensity of a peak")
    mask_image_setting = SettingNameFamily("Select the image to use as a mask")
    mask_objects_setting = SettingNameFamily("Select the objects to search within")

    mask_image_binding = SettingToKeywordBinding.input(
        mask_image_setting,
        ImageArtifactType,
    )
    mask_objects_binding = SettingToKeywordBinding.input(
        mask_objects_setting,
        ObjectLabelsArtifactType,
    )
    setting_bindings = (
        StandardImageInputOutputSettingsMixin.input_image_binding,
        StandardImageInputOutputSettingsMixin.output_image_binding,
        SettingToKeywordBinding(
            label_maxima_setting,
            "label_maxima",
            parse_cellprofiler_bool,
        ),
        SettingToKeywordBinding(
            min_distance_setting,
            "min_distance",
            parse_cellprofiler_int,
        ),
        SettingToKeywordBinding(
            exclude_mode_setting,
            "exclude_mode",
            cellprofiler_enum_setting_parser(ExcludeMode),
        ),
        SettingToKeywordBinding(
            min_intensity_setting,
            "min_intensity",
            parse_cellprofiler_float,
        ),
        mask_image_binding,
        mask_objects_binding,
    )

    @classmethod
    def _exclude_mode(cls, module: ModuleBlock) -> ExcludeMode:
        values = setting_values(module, cls.exclude_mode_setting)
        if len(values) > 1:
            raise ValueError(
                f"FindMaxima declares multiple exclusion modes: {values!r}."
            )
        return coerce_cellprofiler_enum(
            ExcludeMode,
            values[0] if values else ExcludeMode.THRESHOLD.value,
        )

    @classmethod
    def active_artifact_bindings(
        cls,
        module: ModuleBlock | None = None,
        *,
        invocation_key: FunctionInvocationKey | None = None,
    ) -> tuple[SettingToKeywordBinding, ...]:
        """Select the declared threshold, mask-image, or object input domain."""

        bindings = super().active_artifact_bindings(
            module,
            invocation_key=invocation_key,
        )
        if module is None:
            return bindings
        mode = cls._exclude_mode(module)
        inactive = {
            ExcludeMode.THRESHOLD: (cls.mask_image_binding, cls.mask_objects_binding),
            ExcludeMode.MASK: (cls.mask_objects_binding,),
            ExcludeMode.OBJECTS: (cls.mask_image_binding,),
        }[mode]
        return tuple(binding for binding in bindings if binding not in inactive)

    @classmethod
    def resolve_function(
        cls,
        module: ModuleBlock,
        *,
        contract,
        source_bindings,
    ):
        """Use one composed intensity/mask invocation outside threshold mode."""

        if cls._exclude_mode(module) is not ExcludeMode.THRESHOLD:
            return cls.require_callable("find_maxima_with_mask")
        return super().resolve_function(
            module,
            contract=contract,
            source_bindings=source_bindings,
        )


__all__ = public_names_from_objects(
    ExcludeMode,
    MaskMaximaInputStrategy,
    MaximaInputStrategy,
    MaximaResult,
    ObjectMaximaInputStrategy,
    ThresholdMaximaInputStrategy,
    find_maxima,
    find_maxima_with_mask,
)
