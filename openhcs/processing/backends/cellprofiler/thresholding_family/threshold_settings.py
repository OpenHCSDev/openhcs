"""CellProfiler threshold method parameters and settings declarations."""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass, field, replace
from enum import Enum
from typing import Self, TypedDict

import numpy as np

from openhcs.processing.backends.cellprofiler.shared.enum_attributes import CellProfilerEnumAttributeMixin
from openhcs.processing.backends.cellprofiler.thresholding_family.threshold_primitive_backends import (
    ThresholdPrimitiveBackendStrategy,
)
from openhcs.processing.backends.cellprofiler.thresholding_family.threshold_primitives import (
    CELLPROFILER_BASIC_THRESHOLD_SMOOTHING_SCALE,
    CELLPROFILER_LOG_MULTI_OTSU_BIN_CENTER_OFFSET,
    CELLPROFILER_LOG_MULTI_OTSU_BINS,
    CELLPROFILER_MULTI_OTSU_BINS,
    CellProfilerAveragingMethod,
    CellProfilerOtsuMethod,
    CellProfilerThresholdAssignment,
    CellProfilerVarianceMethod,
    threshold_histogram_bin_width,
)
from openhcs.processing.backends.cellprofiler.thresholding_family.threshold_types import CellProfilerThresholdScope


@dataclass(frozen=True)
class GlobalThresholdRequest:
    """Context needed by one CellProfiler global threshold method."""

    primitives: ThresholdPrimitiveBackendStrategy
    threshold_image: np.ndarray
    threshold_mask: np.ndarray | None
    values: np.ndarray
    assignment: CellProfilerThresholdAssignment
    log_transform: bool
    proven_unit_interval_scale: int | None
    method_parameters: GlobalThresholdMethodParameters


def _global_otsu_threshold(
    _method: CellProfilerThresholdMethod, request: GlobalThresholdRequest
) -> float:
    return request.primitives.otsu_threshold(request.values)


def _global_minimum_cross_entropy_threshold(
    _method: CellProfilerThresholdMethod, request: GlobalThresholdRequest
) -> float:
    return request.primitives.minimum_cross_entropy_threshold(
        request.threshold_image,
        request.threshold_mask,
        proven_unit_interval_scale=request.proven_unit_interval_scale,
    )


def _global_robust_background_threshold(
    _method: CellProfilerThresholdMethod, request: GlobalThresholdRequest
) -> float:
    return request.method_parameters.robust_background.threshold(request.values)


def _global_multi_otsu_threshold(
    _method: CellProfilerThresholdMethod, request: GlobalThresholdRequest
) -> float:
    bin_wanted = (
        0 if request.assignment is CellProfilerThresholdAssignment.FOREGROUND else 1
    )
    nbins = request.method_parameters.multiotsu_nbins
    thresholds = request.primitives.multiotsu_thresholds(request.values, nbins=nbins)
    threshold = float(thresholds[bin_wanted])
    if request.log_transform:
        threshold += (
            threshold_histogram_bin_width(request.values, nbins)
            * CELLPROFILER_LOG_MULTI_OTSU_BIN_CENTER_OFFSET
        )
    return threshold


def _global_sauvola_threshold(
    _method: CellProfilerThresholdMethod, request: GlobalThresholdRequest
) -> float:
    return float(
        np.mean(
            request.primitives.sauvola_threshold_image(
                request.values.reshape(1, -1),
                window_size=request.method_parameters.sauvola_window_size,
            )
        )
    )


def _global_max_intensity_percentage_threshold(
    _method: CellProfilerThresholdMethod, request: GlobalThresholdRequest
) -> float:
    return float(
        np.max(request.values) * request.method_parameters.max_intensity_fraction
    )


def _global_li_threshold(
    _method: CellProfilerThresholdMethod, request: GlobalThresholdRequest
) -> float:
    return request.primitives.li_threshold(request.values)


def _global_triangle_threshold(
    _method: CellProfilerThresholdMethod, request: GlobalThresholdRequest
) -> float:
    return request.primitives.triangle_threshold(request.values)


def _global_isodata_threshold(
    _method: CellProfilerThresholdMethod, request: GlobalThresholdRequest
) -> float:
    return request.primitives.isodata_threshold(request.values)


def _unsupported_global_threshold(
    method: CellProfilerThresholdMethod, request: GlobalThresholdRequest
) -> float:
    del request
    raise NotImplementedError(f"Threshold method {method} not supported.")


class CellProfilerThresholdMethod(CellProfilerEnumAttributeMixin, Enum):
    """Closed CP threshold methods with global-threshold source semantics."""

    _uses_raw_global_threshold_source: bool
    _uses_raw_global_threshold_source_when_log_transformed: bool
    _global_threshold_fn: Callable[
        [CellProfilerThresholdMethod, GlobalThresholdRequest], float
    ]

    __cellprofiler_attribute_names__ = (
        "_uses_raw_global_threshold_source",
        "_uses_raw_global_threshold_source_when_log_transformed",
        "_global_threshold_fn",
    )
    OTSU = ("Otsu", True, False, _global_otsu_threshold)
    MINIMUM_CROSS_ENTROPY = (
        "Minimum Cross-Entropy",
        True,
        False,
        _global_minimum_cross_entropy_threshold,
    )
    ROBUST_BACKGROUND = (
        "Robust Background",
        False,
        False,
        _global_robust_background_threshold,
    )
    MULTI_OTSU = ("Multi-Otsu", False, True, _global_multi_otsu_threshold)
    SAUVOLA = ("Sauvola", False, False, _global_sauvola_threshold)
    MAX_INTENSITY_PERCENTAGE = (
        "Max Intensity Percentage",
        False,
        False,
        _global_max_intensity_percentage_threshold,
    )
    MANUAL = ("Manual", False, False, _unsupported_global_threshold)
    MEASUREMENT = ("Measurement", False, False, _unsupported_global_threshold)
    LI = ("Li", True, False, _global_li_threshold)
    TRIANGLE = ("Triangle", False, False, _global_triangle_threshold)
    ISODATA = ("Isodata", False, False, _global_isodata_threshold)

    def compute_global_threshold(self, request: GlobalThresholdRequest) -> float:
        """Compute the unclipped global threshold for this method."""
        return self._global_threshold_fn(self, request)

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
        center = self.averaging_method.center(trimmed)
        spread = self.variance_method.spread(trimmed)
        return float(center + spread * self.number_of_deviations)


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
    def from_kwargs(
        cls,
        *,
        lower_outlier_fraction: float = 0.05,
        upper_outlier_fraction: float = 0.05,
        averaging_method: CellProfilerAveragingMethod | str = CellProfilerAveragingMethod.MEAN,
        variance_method: CellProfilerVarianceMethod | str = CellProfilerVarianceMethod.STANDARD_DEVIATION,
        number_of_deviations: float = 2.0,
        nbins: int = CELLPROFILER_MULTI_OTSU_BINS,
        window_size: int = 15,
        fraction: float = 0.75,
    ) -> Self:
        """Return canonical method parameters from public threshold kwargs."""
        return cls(
            robust_background=RobustBackgroundThresholdSettings.from_values(
                lower_outlier_fraction=lower_outlier_fraction,
                upper_outlier_fraction=upper_outlier_fraction,
                averaging_method=averaging_method,
                variance_method=variance_method,
                number_of_deviations=number_of_deviations,
            ),
            multiotsu_nbins=int(nbins),
            sauvola_window_size=int(window_size),
            max_intensity_fraction=float(fraction),
        )

    def with_multiotsu_nbins(self, nbins: int) -> Self:
        """Return a copy with the Multi-Otsu histogram resolution overridden."""
        return replace(self, multiotsu_nbins=int(nbins))


@dataclass(frozen=True)
class GlobalThresholdSourceSelection:
    """Image and method parameters selected for one global threshold estimate."""

    image: np.ndarray
    method_parameters: GlobalThresholdMethodParameters


@dataclass(frozen=True, kw_only=True)
class OtsuThresholdAssignmentFields:
    """Shared Otsu class-count and middle-class foreground assignment parameters."""

    __slots__ = ()
    otsu_class_count: CellProfilerOtsuMethod
    assign_middle_to_foreground: CellProfilerThresholdAssignment


@dataclass(frozen=True, kw_only=True)
class CellProfilerThresholdSettings(OtsuThresholdAssignmentFields):
    """CellProfiler threshold settings independent of image provenance."""

    use_advanced_settings: bool = True
    threshold_scope: CellProfilerThresholdScope
    threshold_method: CellProfilerThresholdMethod
    threshold_correction_factor: float
    threshold_min: float
    threshold_max: float
    threshold_smoothing_scale: float
    log_transform: bool
    adaptive_window_size: int
    lower_outlier_fraction: float
    upper_outlier_fraction: float
    averaging_method: CellProfilerAveragingMethod
    variance_method: CellProfilerVarianceMethod
    number_of_deviations: float
    manual_threshold: float = 0.0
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


ThresholdMethod = CellProfilerThresholdMethod
