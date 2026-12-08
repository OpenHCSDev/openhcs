from __future__ import annotations

from abc import ABC, abstractmethod
from dataclasses import dataclass, field, replace
from enum import Enum
from typing import Annotated, ClassVar, Self, TypedDict, Unpack, get_type_hints

import numpy as np
from metaclass_registry import AutoRegisterMeta
from metaclass_registry.strategies import EnumKeyedStrategyMixin

from openhcs._presence import OptionalPresence
from openhcs.core.measurements.measurement_row_materialization import DataclassMeasurementColumnarRows
from openhcs.core.measurements.runtime_measurements import MeasurementRowAxisField
from openhcs.interop.cellprofiler.module_settings import CellProfilerModuleSettings
from openhcs.interop.cellprofiler.parser import ModuleBlock
from openhcs.interop.cellprofiler.settings_binder import coerce_cellprofiler_enum
from openhcs.processing.backends.cellprofiler.shared.enum_attributes import CellProfilerEnumAttributeMixin
from openhcs.processing.backends.cellprofiler.thresholding_family.threshold_primitives import (
    CELLPROFILER_BASIC_THRESHOLD_SMOOTHING_SCALE,
    CELLPROFILER_LOG_MULTI_OTSU_BINS,
    CELLPROFILER_MULTI_OTSU_BINS,
    CellProfilerAveragingMethod,
    CellProfilerOtsuMethod,
    CellProfilerThresholdAssignment,
    CellProfilerVarianceMethod,
    GuideThresholdMeasurementField,
    RobustBackgroundCenterStrategy,
    RobustBackgroundSpreadStrategy,
    ThresholdMeasurementFeatureRecord,
)


class CellProfilerThresholdMethod(CellProfilerEnumAttributeMixin, Enum):
    """Closed CP threshold methods with global-threshold source semantics."""

    __cellprofiler_attribute_names__ = (
        "_uses_raw_global_threshold_source",
        "_uses_raw_global_threshold_source_when_log_transformed",
    )
    OTSU = ("Otsu", True, False)
    MINIMUM_CROSS_ENTROPY = ("Minimum Cross-Entropy", True, False)
    ROBUST_BACKGROUND = ("Robust Background", False, False)
    MULTI_OTSU = ("Multi-Otsu", False, True)
    SAUVOLA = ("Sauvola", False, False)
    MAX_INTENSITY_PERCENTAGE = ("Max Intensity Percentage", False, False)
    MANUAL = ("Manual", False, False)
    MEASUREMENT = ("Measurement", False, False)
    LI = ("Li", True, False)
    TRIANGLE = ("Triangle", False, False)
    ISODATA = ("Isodata", False, False)

    @property
    def is_manual(self) -> bool:
        return self is CellProfilerThresholdMethod.MANUAL

    @property
    def is_measurement(self) -> bool:
        return self is CellProfilerThresholdMethod.MEASUREMENT

    @property
    def is_sauvola(self) -> bool:
        return self is CellProfilerThresholdMethod.SAUVOLA

    @property
    def is_multi_otsu(self) -> bool:
        return self is CellProfilerThresholdMethod.MULTI_OTSU

    @property
    def is_otsu(self) -> bool:
        return self is CellProfilerThresholdMethod.OTSU

    def global_threshold_selection(
        self,
        *,
        log_transform: bool,
        image: np.ndarray,
        threshold_image: np.ndarray,
        method_parameters: GlobalThresholdMethodParameters,
    ) -> GlobalThresholdSourceSelection:
        """Return the source image and kwargs for global threshold estimation."""
        if self._uses_raw_global_threshold_source:
            return GlobalThresholdSourceSelection(np.asarray(image), method_parameters)
        if (
            self._uses_raw_global_threshold_source_when_log_transformed
            and log_transform
        ):
            return GlobalThresholdSourceSelection(
                np.asarray(image),
                method_parameters.with_multiotsu_nbins(
                    CELLPROFILER_LOG_MULTI_OTSU_BINS
                ),
            )
        return GlobalThresholdSourceSelection(threshold_image, method_parameters)


class CellProfilerThresholdScope(Enum):
    """Closed CP global/adaptive threshold scope."""

    GLOBAL = "Global"
    ADAPTIVE = "Adaptive"

    @classmethod
    def from_module(
        cls,
        module: ModuleBlock,
    ) -> CellProfilerThresholdScope | None:
        """Return the threshold scope declared by one CellProfiler module."""

        value = CellProfilerModuleSettings.setting_value(module, "Threshold strategy")
        if value is None:
            return None
        return coerce_cellprofiler_enum(cls, value)


class GlobalThresholdKeywordArguments(TypedDict, total=False):
    """Keyword surface for CP global threshold method parameters."""

    lower_outlier_fraction: float
    upper_outlier_fraction: float
    averaging_method: CellProfilerAveragingMethod
    variance_method: CellProfilerVarianceMethod
    number_of_deviations: float
    nbins: int
    window_size: int
    fraction: float


@dataclass(frozen=True)
class CellProfilerThresholdDiagnostics:
    """CellProfiler threshold measurements emitted as runtime facts."""

    final_threshold: float
    original_threshold: float
    weighted_variance: float
    sum_of_entropies: float


@dataclass(frozen=True)
class RobustBackgroundThresholdSettings:
    """Settings meaningful to CP robust-background thresholding."""

    lower_outlier_fraction: float = 0.05
    upper_outlier_fraction: float = 0.05
    averaging_method: CellProfilerAveragingMethod = CellProfilerAveragingMethod.MEAN
    variance_method: CellProfilerVarianceMethod = (
        CellProfilerVarianceMethod.STANDARD_DEVIATION
    )
    number_of_deviations: float = 2.0

    @classmethod
    def from_values(
        cls,
        *,
        lower_outlier_fraction: float = 0.05,
        upper_outlier_fraction: float = 0.05,
        averaging_method: CellProfilerAveragingMethod = CellProfilerAveragingMethod.MEAN,
        variance_method: CellProfilerVarianceMethod = CellProfilerVarianceMethod.STANDARD_DEVIATION,
        number_of_deviations: float = 2.0,
    ) -> Self:
        """Return canonical robust-background settings."""
        return cls(
            lower_outlier_fraction=float(lower_outlier_fraction),
            upper_outlier_fraction=float(upper_outlier_fraction),
            averaging_method=averaging_method,
            variance_method=variance_method,
            number_of_deviations=float(number_of_deviations),
        )

    def threshold(self, image: np.ndarray) -> float:
        """Return CP robust-background threshold for ``image``."""
        flat = np.asarray(image).flatten()
        if flat.size < 3:
            return 0.0
        flat.sort()
        if flat[0] == flat[-1]:
            return float(flat[0])
        low_chop = int(round(flat.size * self.lower_outlier_fraction))
        high_chop = flat.size - int(round(flat.size * self.upper_outlier_fraction))
        trimmed = flat if low_chop == 0 else flat[low_chop:high_chop]
        center = RobustBackgroundCenterStrategy.for_averaging_method(
            self.averaging_method
        ).center(trimmed)
        spread = RobustBackgroundSpreadStrategy.for_variance_method(
            self.variance_method
        ).spread(trimmed)
        return float(center + spread * self.number_of_deviations)


@dataclass(frozen=True)
class _GlobalThresholdKwargs:
    lower_outlier_fraction: float | None = None
    upper_outlier_fraction: float | None = None
    averaging_method: CellProfilerAveragingMethod | str | None = None
    variance_method: CellProfilerVarianceMethod | str | None = None
    number_of_deviations: float | None = None
    nbins: int | None = None
    window_size: int | None = None
    fraction: float | None = None


@dataclass(frozen=True)
class GlobalThresholdMethodParameters:
    """Method-specific parameters for CellProfiler global thresholding."""

    robust_background: RobustBackgroundThresholdSettings = field(
        default_factory=RobustBackgroundThresholdSettings
    )
    multiotsu_nbins: int = CELLPROFILER_MULTI_OTSU_BINS
    sauvola_window_size: int = 15
    max_intensity_fraction: float = 0.75

    @classmethod
    def from_kwargs(cls, **kwargs: Unpack[GlobalThresholdKeywordArguments]) -> Self:
        """Return canonical method parameters from public threshold kwargs."""
        unknown = set(kwargs) - get_type_hints(GlobalThresholdKeywordArguments).keys()
        if unknown:
            raise TypeError(
                "Unknown CellProfiler global threshold parameter(s): "
                + ", ".join(sorted(unknown))
            )
        decoded = _GlobalThresholdKwargs(
            lower_outlier_fraction=kwargs.get("lower_outlier_fraction"),
            upper_outlier_fraction=kwargs.get("upper_outlier_fraction"),
            averaging_method=kwargs.get("averaging_method"),
            variance_method=kwargs.get("variance_method"),
            number_of_deviations=kwargs.get("number_of_deviations"),
            nbins=kwargs.get("nbins"),
            window_size=kwargs.get("window_size"),
            fraction=kwargs.get("fraction"),
        )
        return cls(
            robust_background=RobustBackgroundThresholdSettings.from_values(
                lower_outlier_fraction=(
                    decoded.lower_outlier_fraction
                    if "lower_outlier_fraction" in kwargs
                    else 0.05
                ),
                upper_outlier_fraction=(
                    decoded.upper_outlier_fraction
                    if "upper_outlier_fraction" in kwargs
                    else 0.05
                ),
                averaging_method=(
                    decoded.averaging_method
                    if "averaging_method" in kwargs
                    else CellProfilerAveragingMethod.MEAN
                ),
                variance_method=(
                    decoded.variance_method
                    if "variance_method" in kwargs
                    else CellProfilerVarianceMethod.STANDARD_DEVIATION
                ),
                number_of_deviations=(
                    decoded.number_of_deviations
                    if "number_of_deviations" in kwargs
                    else 2.0
                ),
            ),
            multiotsu_nbins=int(
                decoded.nbins if "nbins" in kwargs else CELLPROFILER_MULTI_OTSU_BINS
            ),
            sauvola_window_size=int(
                decoded.window_size if "window_size" in kwargs else 15
            ),
            max_intensity_fraction=float(
                decoded.fraction if "fraction" in kwargs else 0.75
            ),
        )

    def with_multiotsu_nbins(self, nbins: int) -> Self:
        """Return a copy with the Multi-Otsu histogram resolution overridden."""
        return replace(self, multiotsu_nbins=int(nbins))


@dataclass(frozen=True)
class GlobalThresholdSourceSelection:
    """Image and method parameters selected for one global threshold estimate."""

    image: np.ndarray
    method_parameters: GlobalThresholdMethodParameters


def threshold_mask_for_image_domain(
    mask: np.ndarray | None, image_shape: tuple[int, ...], *, context: str
) -> np.ndarray | None:
    """Return the semantic threshold mask, dropping explicit all-true masks."""
    for present_mask in OptionalPresence.from_optional(mask):
        mask_array = np.asarray(present_mask, dtype=np.bool_)
        if mask_array.shape != image_shape:
            raise ValueError(
                f"{context} mask must match the image shape; got mask {mask_array.shape!r} for image {image_shape!r}."
            )
        if bool(np.all(mask_array)):
            return None
        return mask_array
    return None


@dataclass(frozen=True)
class ThresholdDiagnosticFields:
    """Diagnostic fields shared by global and adaptive threshold rows."""

    weighted_variance: float = 0.0
    sum_of_entropies: float = 0.0


@dataclass(frozen=True, kw_only=True)
class CellProfilerThresholdResult(ThresholdDiagnosticFields):
    """Threshold mask and diagnostics from one CP-compatible threshold request."""

    final_threshold: float
    original_threshold: float
    mask: np.ndarray
    guide_threshold: float | None = None
    threshold_scope: CellProfilerThresholdScope = CellProfilerThresholdScope.GLOBAL

    def measurement_record(
        self,
        *,
        slice_index: int,
    ) -> ThresholdMeasurementFeatureRecord:
        """Return the exact nominal measurement row for this threshold scope."""

        return ThresholdMethodRowSelectionPolicy.for_enum_member(
            self.threshold_scope
        ).measurement_record(
            self,
            slice_index=slice_index,
        )

    def measurement_rows(
        self,
        *,
        slice_index: int = 0,
    ) -> DataclassMeasurementColumnarRows:
        """Return schema-bearing rows without mirroring the result fields."""

        record = self.measurement_record(slice_index=slice_index)
        return DataclassMeasurementColumnarRows((record,), row_type=type(record))


@dataclass(frozen=True)
class CellProfilerThresholdSettings:
    """CellProfiler threshold settings independent of image provenance."""

    use_advanced_settings: bool
    threshold_scope: CellProfilerThresholdScope
    threshold_method: CellProfilerThresholdMethod
    threshold_correction_factor: float
    threshold_min: float
    threshold_max: float
    threshold_smoothing_scale: float
    otsu_class_count: CellProfilerOtsuMethod
    assign_middle_to_foreground: CellProfilerThresholdAssignment
    log_transform: bool
    adaptive_window_size: int
    lower_outlier_fraction: float
    upper_outlier_fraction: float
    averaging_method: CellProfilerAveragingMethod
    variance_method: CellProfilerVarianceMethod
    number_of_deviations: float
    manual_threshold: float
    smooth_threshold_application: bool = True

    def normalized(self) -> Self:
        """Return settings with CellProfiler basic-mode defaults applied."""
        if self.use_advanced_settings:
            return self
        return replace(
            self,
            threshold_scope=CellProfilerThresholdScope.GLOBAL,
            threshold_method=CellProfilerThresholdMethod.MINIMUM_CROSS_ENTROPY,
            log_transform=False,
            threshold_smoothing_scale=CELLPROFILER_BASIC_THRESHOLD_SMOOTHING_SCALE,
        )

    def effective_method(self) -> CellProfilerThresholdMethod:
        """Return the method CP actually evaluates for these settings."""
        return threshold_method_for_class_count(
            self.threshold_method,
            self.otsu_class_count,
        )

    def method_parameters(self) -> GlobalThresholdMethodParameters:
        """Return global-threshold method parameters for these settings."""
        return GlobalThresholdMethodParameters(
            robust_background=RobustBackgroundThresholdSettings.from_values(
                lower_outlier_fraction=self.lower_outlier_fraction,
                upper_outlier_fraction=self.upper_outlier_fraction,
                averaging_method=self.averaging_method,
                variance_method=self.variance_method,
                number_of_deviations=self.number_of_deviations,
            )
        )

    def application_smoothing(self) -> float:
        """Return the smoothing used when applying the final threshold."""
        if not self.smooth_threshold_application:
            return 0.0
        return float(self.threshold_smoothing_scale)

    def with_threshold_module_controls(
        self, *, automatic: bool, predefined_threshold: float | None
    ) -> Self:
        """Return settings after applying public Threshold-module controls."""
        settings = self
        if automatic:
            settings = replace(
                settings,
                threshold_scope=CellProfilerThresholdScope.GLOBAL,
                threshold_method=CellProfilerThresholdMethod.MINIMUM_CROSS_ENTROPY,
                log_transform=False,
                threshold_smoothing_scale=1.0,
            )
        method = settings.threshold_method
        manual_threshold = predefined_threshold
        if method.is_manual and manual_threshold is None:
            manual_threshold = 0.0
        if manual_threshold is None:
            return settings
        return replace(
            settings,
            threshold_method=CellProfilerThresholdMethod.MANUAL,
            manual_threshold=float(manual_threshold),
        )


def threshold_method_for_class_count(
    threshold_method: CellProfilerThresholdMethod,
    otsu_class_count: CellProfilerOtsuMethod,
) -> CellProfilerThresholdMethod:
    if (
        threshold_method.is_otsu
        and otsu_class_count.is_three_class
    ):
        return CellProfilerThresholdMethod.MULTI_OTSU
    return threshold_method


def clip_threshold(
    threshold: float, threshold_min: float, threshold_max: float
) -> float:
    return float(min(max(float(threshold), threshold_min), threshold_max))


ThresholdScope = CellProfilerThresholdScope


ThresholdMethod = CellProfilerThresholdMethod


@dataclass(frozen=True)
class ThresholdMeasurementFields(ThresholdMeasurementFeatureRecord):
    """Fields shared by every threshold measurement row schema."""

    slice_index: Annotated[int, MeasurementRowAxisField.SLICE_INDEX]
    final_threshold: float
    original_threshold: float = 0.0


@dataclass(frozen=True)
class ObjectThresholdResult(ThresholdDiagnosticFields, ThresholdMeasurementFields):
    """Threshold measurement row emitted by global thresholding."""


@dataclass(frozen=True)
class AdaptiveObjectThresholdResult(
    ThresholdDiagnosticFields,
    GuideThresholdMeasurementField,
    ThresholdMeasurementFields,
):
    """Threshold measurement row emitted only by adaptive thresholding."""


class ThresholdMethodRowSelectionPolicy(
    EnumKeyedStrategyMixin[CellProfilerThresholdScope], ABC, metaclass=AutoRegisterMeta
):
    """Own setting and result-row semantics for one threshold scope."""

    __registry_key__ = "scope_label"
    __enum_member_attr__ = "scope"
    scope: ClassVar[CellProfilerThresholdScope | None] = None
    scope_label: ClassVar[str | None] = None
    measurement_row_type: ClassVar[type[ThresholdMeasurementFeatureRecord]]
    include_guide_threshold: ClassVar[bool]

    def measurement_record(
        self,
        result: CellProfilerThresholdResult,
        *,
        slice_index: int,
    ) -> ThresholdMeasurementFeatureRecord:
        """Project the shared result into this scope's exact row schema."""

        values: dict[str, object] = {
            "slice_index": slice_index,
            "final_threshold": float(result.final_threshold),
            "original_threshold": float(result.original_threshold),
            "weighted_variance": float(result.weighted_variance),
            "sum_of_entropies": float(result.sum_of_entropies),
        }
        self.answer_include_guide_threshold(values, result)
        return self.measurement_row_type(**values)

    @abstractmethod
    def selected_value(self, values: tuple[str, ...]) -> str:
        """Return the CellProfiler threshold-method value active for this scope."""

    def answer_include_guide_threshold(self, values: dict[str, object], result: CellProfilerThresholdResult) -> None:
        """Answer include_guide_threshold branch on openhcs.processing.backends.cellprofiler.thresholding_family.threshold_types.ThresholdMethodRowSelectionPolicy."""
        values['guide_threshold'] = result.guide_threshold


class GlobalThresholdMethodRowSelectionPolicy(ThresholdMethodRowSelectionPolicy):
    """Global thresholding uses the first method row in upgraded CP settings."""

    scope = CellProfilerThresholdScope.GLOBAL
    measurement_row_type = ObjectThresholdResult
    include_guide_threshold = False

    def selected_value(self, values: tuple[str, ...]) -> str:
        return values[0]

    def answer_include_guide_threshold(self, values: dict[str, object], result: CellProfilerThresholdResult) -> None:
        pass


class AdaptiveThresholdMethodRowSelectionPolicy(ThresholdMethodRowSelectionPolicy):
    """Adaptive thresholding uses the local-method row in upgraded CP settings."""

    scope = CellProfilerThresholdScope.ADAPTIVE
    measurement_row_type = AdaptiveObjectThresholdResult
    include_guide_threshold = True

    def selected_value(self, values: tuple[str, ...]) -> str:
        return values[-1]
