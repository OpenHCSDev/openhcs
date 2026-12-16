from __future__ import annotations

import logging
import time
from abc import ABC, abstractmethod
from dataclasses import dataclass, field, replace

import numpy as np
from arraypipe.callable.callable_request_decorators import processing_prepare
from arraypipe.callable.processing_contracts import FlexibleContract
from arraypipe.memory.decorators import numpy
from arraypipe.payload.aligned_image_stacks import AlignedImageStack
from arraypipe.payload.runtime_array_values import RuntimeArrayData
from arraypipe.payload.runtime_image_values import (
    ImagePayload,
    ImagePayloadMetadata,
    project_image_mask_to_data_domain,
)
from arraypipe.payload.runtime_profile import RuntimeProfiler
from metaclass_registry import AutoRegisterMeta

from openhcs.processing.backends.cellprofiler.enhancement.illumination import (
    CalculationScope,
    FilterSizeMethod,
    IntensityChoice,
    RescaleOption,
    SmoothingMethod,
    SplineBgMode,
)
from openhcs.processing.backends.cellprofiler.enhancement.illumination_convex_hull import ConvexHullSmoothingBackendStrategy
from openhcs.processing.backends.cellprofiler.enhancement.illumination_polynomial import (
    fit_polynomial_surface_masked,
    fit_polynomial_surface_unmasked,
)
from openhcs.processing.backends.cellprofiler.image_processing.smoothing_kernels import (
    masked_linear_filter,
    unmasked_linear_filter,
)
from openhcs.processing.backends.cellprofiler.morphology_family.morphology_types import MorphologyBackendStrategy
from openhcs.processing.backends.cellprofiler.shared._backend import (
    DEFAULT_CELLPROFILER_BACKEND_SELECTION,
    BackendProviderInput,
    BackendProviderSelectionInput,
    CellProfilerBackendStrategyMixin,
    MethodKeyedStrategy,
)
from scipy.ndimage import gaussian_filter
from scipy.interpolate import RectBivariateSpline

logger = logging.getLogger(__name__)


NDIMAGE_CONSTANT_MODE = "constant"


CORRECT_ILLUMINATION_CALCULATE_NAME = "correct_illumination_calculate"


runtime_profiler = RuntimeProfiler(logger)


IlluminationCalculationResult = RuntimeArrayData | AlignedImageStack


@dataclass(slots=True)
class IlluminationCalculationRequest:
    """Complete semantic request for CorrectIlluminationCalculate."""

    image_data: np.ndarray
    mask: np.ndarray | None
    intensity_choice: IntensityChoice
    dilate_objects: bool
    object_dilation_radius: int
    block_size: int
    rescale_option: RescaleOption
    smoothing_method: SmoothingMethod
    filter_size_method: FilterSizeMethod
    object_width: int
    manual_filter_size: int
    automatic_splines: bool
    spline_bg_mode: SplineBgMode
    spline_points: int
    spline_threshold: float
    spline_rescale: float
    spline_max_iterations: int
    spline_convergence: float
    calculation_scope: CalculationScope
    morphology: MorphologyBackendStrategy
    convex_hull_backend_provider: BackendProviderSelectionInput
    rank_median_backend_provider: BackendProviderSelectionInput
    retain_average: bool = False
    retain_dilated: bool = False
    slice_index: int = 0
    image_metadata: ImagePayloadMetadata = field(default_factory=ImagePayloadMetadata)

    def __post_init__(self) -> None:
        if self.mask is None:
            return
        self.mask = project_image_mask_to_data_domain(
            self.mask,
            self.image_data,
            metadata=self.image_metadata,
        )

    def resolved_mask(self, pixel_data: np.ndarray) -> np.ndarray:
        """Return a concrete 2-D boolean mask matching ``pixel_data``."""
        if self.mask is None:
            return np.ones(pixel_data.shape, dtype=bool)
        return np.asarray(self.mask, dtype=bool)

    @property
    def spatial_image_shape(self) -> tuple[int, ...]:
        return self.calculation_scope.spatial_shape(self.image_data.shape)

    def mask_for_stack_slice(self, slice_index: int) -> np.ndarray | None:
        if self.mask is None:
            return None
        return self.calculation_scope.slice_mask(self.mask, slice_index)

    def mask_for_output(self, illumination: np.ndarray) -> np.ndarray | None:
        if self.mask is None:
            return None
        output_mask = self.calculation_scope.output_mask(self.mask)
        return project_image_mask_to_data_domain(output_mask, illumination)

    def for_stack_slice(self, slice_index: int) -> IlluminationCalculationRequest:
        return replace(
            self,
            image_data=np.asarray(self.image_data[slice_index]),
            mask=self.mask_for_stack_slice(slice_index),
            calculation_scope=CalculationScope.EACH,
            slice_index=slice_index,
        )

    def calculate(
        self,
    ) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
        total_started_at = time.perf_counter()
        filter_size = self.filter_size()
        avg_image = self.average_image()
        dilated_image = self.apply_dilation(avg_image)
        smoothed_image = self.smooth(dilated_image, filter_size)
        output_image = self.apply_scaling(smoothed_image)
        runtime_profiler.log(
            "cic_total",
            time.perf_counter() - total_started_at,
            function=CORRECT_ILLUMINATION_CALCULATE_NAME,
        )
        return (output_image, avg_image, dilated_image)

    def filter_size(self) -> float:
        phase_started_at = time.perf_counter()
        filter_size = SmoothingFilterSizeStrategy.for_enum_member(
            self.filter_size_method
        ).calculate(self)
        runtime_profiler.log(
            "cic_filter_size",
            time.perf_counter() - phase_started_at,
            function=CORRECT_ILLUMINATION_CALCULATE_NAME,
            method=self.filter_size_method.value,
            smoothing=self.smoothing_method.value,
        )
        return filter_size

    def average_image(self) -> np.ndarray:
        phase_started_at = time.perf_counter()
        average_image = self.calculation_scope.compute_average_image(self)
        runtime_profiler.log(
            "cic_average_image",
            time.perf_counter() - phase_started_at,
            function=CORRECT_ILLUMINATION_CALCULATE_NAME,
            method=self.intensity_choice.value,
            scope=self.calculation_scope.value,
        )
        return average_image

    def preprocess_for_averaging(self) -> np.ndarray:
        if (
            self.intensity_choice == IntensityChoice.REGULAR
            or self.smoothing_method == SmoothingMethod.SPLINES
        ):
            result = self.image_data.copy()
            if self.mask is not None:
                result[~self.mask] = 0
            return result
        if self.mask is None:
            return self.morphology.blockwise_minimum(self.image_data, self.block_size)
        return self.morphology.blockwise_minimum_masked(
            self.image_data, self.mask, self.block_size
        )

    def gaussian_filter_plane(self, pixel_data: np.ndarray, sigma: float) -> np.ndarray:
        """Apply CellProfiler Gaussian filtering with this request's mask."""
        operation = lambda image: gaussian_filter(
            image, sigma, mode=NDIMAGE_CONSTANT_MODE, cval=0
        )
        if self.mask is None:
            return unmasked_linear_filter(pixel_data, operation)
        return masked_linear_filter(pixel_data, self.mask, operation)

    def apply_dilation(self, pixel_data: np.ndarray) -> np.ndarray:
        phase_started_at = time.perf_counter()
        if not self.dilate_objects:
            result = pixel_data
        else:
            result = self.gaussian_filter_plane(
                pixel_data, self.object_dilation_radius
            )
            if self.mask is not None:
                result[~self.mask] = 0
        runtime_profiler.log(
            "cic_dilation",
            time.perf_counter() - phase_started_at,
            function=CORRECT_ILLUMINATION_CALCULATE_NAME,
            enabled=self.dilate_objects,
        )
        return result

    def smooth(self, pixel_data: np.ndarray, filter_size: float) -> np.ndarray:
        phase_started_at = time.perf_counter()
        smoothed_image = SmoothingPlaneStrategy.for_enum_member(
            self.smoothing_method
        ).smooth(self, pixel_data, filter_size)
        runtime_profiler.log(
            "cic_smoothing",
            time.perf_counter() - phase_started_at,
            function=CORRECT_ILLUMINATION_CALCULATE_NAME,
            method=self.smoothing_method.value,
        )
        return smoothed_image

    def apply_scaling(self, pixel_data: np.ndarray) -> np.ndarray:
        phase_started_at = time.perf_counter()
        result = self.rescale_option.rescale_image(pixel_data, self.mask)
        runtime_profiler.log(
            "cic_scaling",
            time.perf_counter() - phase_started_at,
            function=CORRECT_ILLUMINATION_CALCULATE_NAME,
            method=self.rescale_option.value,
        )
        return result

    def calculate_payload(
        self, metadata: ImagePayloadMetadata
    ) -> IlluminationCalculationResult:
        illumination, average, dilated = self.calculate()
        output_metadata = (
            metadata.plane_axis.collapse_leading_axis_on(metadata)
            if self.calculation_scope.uses_all_images
            else metadata
        )
        return self.payload_result(
            illumination,
            average,
            dilated,
            metadata=output_metadata,
        )

    def payload_result(
        self,
        illumination: np.ndarray,
        average: np.ndarray,
        dilated: np.ndarray,
        *,
        metadata: ImagePayloadMetadata,
    ) -> IlluminationCalculationResult:
        image_outputs = [self.image_payload(illumination, metadata)]
        if self.retain_average:
            image_outputs.append(self.image_payload(average, metadata))
        if self.retain_dilated:
            image_outputs.append(self.image_payload(dilated, metadata))
        main_output = (
            image_outputs[0]
            if len(image_outputs) == 1
            else AlignedImageStack(tuple(image_outputs))
        )
        return main_output

    def image_payload(
        self,
        image: np.ndarray,
        metadata: ImagePayloadMetadata,
    ) -> RuntimeArrayData:
        return metadata.payload_with(image, self.mask_for_output(image))

    def for_request_smooth(self, pixel_data: np.ndarray):
        """Handle request presence for AverageSmoothingPlaneStrategy.smooth."""
        if self.mask is not None:
            mean_val = np.mean(pixel_data[self.mask])
        else:
            mean_val = np.mean(pixel_data)
        return mean_val

    def subtract_masked_mean(self, result):
        """Handle request presence for SplinesSmoothingPlaneStrategy.smooth."""
        if self.mask is not None:
            result[self.mask] -= np.mean(result[self.mask])
        else:
            result -= np.mean(result)
        return result

    def fit_polynomial_surface(self, pixel_data: np.ndarray) -> np.ndarray:
        """Fit a polynomial illumination surface using this request's mask state."""
        if self.mask is None:
            return fit_polynomial_surface_unmasked(pixel_data)
        return fit_polynomial_surface_masked(pixel_data, self.mask)


@numpy(contract=FlexibleContract)
def correct_illumination_calculate(
    image: ImagePayload,
    intensity_choice: IntensityChoice = IntensityChoice.REGULAR,
    dilate_objects: bool = False,
    object_dilation_radius: int = 1,
    block_size: int = 60,
    rescale_option: RescaleOption = RescaleOption.YES,
    smoothing_method: SmoothingMethod = SmoothingMethod.FIT_POLYNOMIAL,
    filter_size_method: FilterSizeMethod = FilterSizeMethod.AUTOMATIC,
    object_width: int = 10,
    manual_filter_size: int = 10,
    automatic_splines: bool = True,
    spline_bg_mode: SplineBgMode = SplineBgMode.AUTO,
    spline_points: int = 5,
    spline_threshold: float = 2.0,
    spline_rescale: float = 2.0,
    spline_max_iterations: int = 40,
    spline_convergence: float = 0.001,
    calculation_scope: CalculationScope = CalculationScope.EACH,
    retain_average: bool = False,
    retain_dilated: bool = False,
    convex_hull_backend_provider: BackendProviderInput = DEFAULT_CELLPROFILER_BACKEND_SELECTION,
    rank_median_backend_provider: BackendProviderInput = DEFAULT_CELLPROFILER_BACKEND_SELECTION,
) -> IlluminationCalculationResult:
    """Estimate a smooth illumination correction function from image data.

    Use this for repeatable spatial shading or background bias. ``EACH`` fits
    from the current invocation; an all-images scope averages the leading-axis
    observations before fitting one shared field. Apply the result with
    ``correct_illumination_apply`` using division for multiplicative shading or
    subtraction for additive background.

    Do not use the fitted field as a substitute for local object-scale
    background removal, and do not pool acquisition channels or conditions that
    have distinct illumination profiles. Validate the field itself and
    raw/corrected images across representative plate positions; it should track
    acquisition bias rather than foreground biology.
    """
    morphology = MorphologyBackendStrategy.for_callable(correct_illumination_calculate)
    pixel_data = np.asarray(image.data)
    raw_mask = image.mask
    metadata = image.metadata.without_unit_interval_intensity_scale()
    request = IlluminationCalculationRequest(
        image_data=pixel_data,
        mask=None if raw_mask is None else np.asarray(raw_mask, dtype=bool),
        intensity_choice=intensity_choice,
        dilate_objects=dilate_objects,
        object_dilation_radius=object_dilation_radius,
        block_size=block_size,
        rescale_option=rescale_option,
        smoothing_method=smoothing_method,
        filter_size_method=filter_size_method,
        object_width=object_width,
        manual_filter_size=manual_filter_size,
        automatic_splines=automatic_splines,
        spline_bg_mode=spline_bg_mode,
        spline_points=spline_points,
        spline_threshold=spline_threshold,
        spline_rescale=spline_rescale,
        spline_max_iterations=spline_max_iterations,
        spline_convergence=spline_convergence,
        calculation_scope=calculation_scope,
        retain_average=retain_average,
        retain_dilated=retain_dilated,
        morphology=morphology,
        convex_hull_backend_provider=convex_hull_backend_provider,
        rank_median_backend_provider=rank_median_backend_provider,
        image_metadata=metadata,
    )
    return request.calculate_payload(metadata)


@processing_prepare(correct_illumination_calculate)
def _prepare_correct_illumination_calculate() -> None:
    """Compile common illumination kernels outside measured step execution."""
    RankMedianSmoothingBackendStrategy.prepare_registered_family()
    ConvexHullSmoothingBackendStrategy.prepare_registered_family()
    image = np.linspace(0.0, 1.0, 64 * 64, dtype=np.float32).reshape((64, 64))
    correct_illumination_calculate.__wrapped__(
        image,
        smoothing_method=SmoothingMethod.FIT_POLYNOMIAL,
        filter_size_method=FilterSizeMethod.AUTOMATIC,
        rescale_option=RescaleOption.YES,
    )
    # Polynomial fitting canonicalizes dtype/layout, but retains read-only
    # contiguous arrays. Prepare masked and unmasked mutability signatures.
    polynomial_image = np.ascontiguousarray(image, dtype=np.float64)
    polynomial_mask = np.ones(image.shape, dtype=np.bool_)
    for image_writeable in (True, False):
        polynomial_image.flags.writeable = image_writeable
        fit_polynomial_surface_unmasked(polynomial_image)
        for mask_writeable in (True, False):
            polynomial_mask.flags.writeable = mask_writeable
            fit_polynomial_surface_masked(polynomial_image, polynomial_mask)
    convex_hull_image = np.linspace(0.0, 1.0, 32 * 32, dtype=np.float32).reshape(
        (32, 32)
    )
    correct_illumination_calculate.__wrapped__(
        convex_hull_image,
        smoothing_method=SmoothingMethod.CONVEX_HULL,
        filter_size_method=FilterSizeMethod.AUTOMATIC,
        rescale_option=RescaleOption.NO,
    )
    background = np.zeros((64, 64), dtype=np.float32)
    background[::8, ::8] = 1.0
    correct_illumination_calculate.__wrapped__(
        background,
        intensity_choice=IntensityChoice.BACKGROUND,
        block_size=8,
        smoothing_method=SmoothingMethod.MEDIAN_FILTER,
        filter_size_method=FilterSizeMethod.MANUALLY,
        manual_filter_size=32,
        rescale_option=RescaleOption.NO,
    )
    nonconstant_background = np.linspace(0.0, 1.0, 96 * 96, dtype=np.float32).reshape(
        (96, 96)
    )
    correct_illumination_calculate.__wrapped__(
        nonconstant_background,
        intensity_choice=IntensityChoice.REGULAR,
        smoothing_method=SmoothingMethod.MEDIAN_FILTER,
        filter_size_method=FilterSizeMethod.MANUALLY,
        manual_filter_size=96,
        rescale_option=RescaleOption.NO,
    )


class SmoothingFilterSizeStrategy(
    MethodKeyedStrategy[FilterSizeMethod], ABC, metaclass=AutoRegisterMeta
):
    """Nominal filter-size derivation for one closed CellProfiler mode."""

    @abstractmethod
    def calculate(self, request: IlluminationCalculationRequest) -> float:
        """Return the smoothing filter size."""


class ManualSmoothingFilterSizeStrategy(SmoothingFilterSizeStrategy):
    method = FilterSizeMethod.MANUALLY

    def calculate(self, request: IlluminationCalculationRequest) -> float:
        return float(request.manual_filter_size)


class ObjectWidthSmoothingFilterSizeStrategy(SmoothingFilterSizeStrategy):
    method = FilterSizeMethod.OBJECT_SIZE

    def calculate(self, request: IlluminationCalculationRequest) -> float:
        return request.object_width * 2.35 / 3.5


class AutomaticSmoothingFilterSizeStrategy(SmoothingFilterSizeStrategy):
    method = FilterSizeMethod.AUTOMATIC

    def calculate(self, request: IlluminationCalculationRequest) -> float:
        return min(30.0, float(np.max(request.spatial_image_shape)) / 40.0)


class SmoothingPlaneStrategy(
    MethodKeyedStrategy[SmoothingMethod], ABC, metaclass=AutoRegisterMeta
):
    """Nominal smoothing implementation for one closed CellProfiler mode."""

    @abstractmethod
    def smooth(
        self,
        request: IlluminationCalculationRequest,
        pixel_data: np.ndarray,
        filter_size: float,
    ) -> np.ndarray:
        """Return the smoothed illumination plane."""


class NoSmoothingPlaneStrategy(SmoothingPlaneStrategy):
    method = SmoothingMethod.NONE

    def smooth(
        self,
        request: IlluminationCalculationRequest,
        pixel_data: np.ndarray,
        filter_size: float,
    ) -> np.ndarray:
        del request, filter_size
        return pixel_data


class FitPolynomialSmoothingPlaneStrategy(SmoothingPlaneStrategy):
    method = SmoothingMethod.FIT_POLYNOMIAL

    def smooth(
        self,
        request: IlluminationCalculationRequest,
        pixel_data: np.ndarray,
        filter_size: float,
    ) -> np.ndarray:
        del filter_size
        return request.fit_polynomial_surface(pixel_data)


class GaussianFilterSmoothingPlaneStrategy(SmoothingPlaneStrategy):
    method = SmoothingMethod.GAUSSIAN_FILTER

    def smooth(
        self,
        request: IlluminationCalculationRequest,
        pixel_data: np.ndarray,
        filter_size: float,
    ) -> np.ndarray:
        return request.gaussian_filter_plane(pixel_data, filter_size / 2.35)


class MedianFilterSmoothingPlaneStrategy(SmoothingPlaneStrategy):
    method = SmoothingMethod.MEDIAN_FILTER

    def smooth(
        self,
        request: IlluminationCalculationRequest,
        pixel_data: np.ndarray,
        filter_size: float,
    ) -> np.ndarray:
        filter_sigma = max(1, int(filter_size / 2.35 + 0.5))
        return RankMedianSmoothingBackendStrategy.for_memory_type(
            backend_provider=request.rank_median_backend_provider
        ).smooth_background_plane(
            pixel_data,
            mask=request.mask,
            radius=filter_sigma,
            morphology=request.morphology,
        )


class AverageSmoothingPlaneStrategy(SmoothingPlaneStrategy):
    method = SmoothingMethod.TO_AVERAGE

    def smooth(
        self,
        request: IlluminationCalculationRequest,
        pixel_data: np.ndarray,
        filter_size: float,
    ) -> np.ndarray:
        del filter_size
        mean_val = request.for_request_smooth(pixel_data)
        return np.full(pixel_data.shape, mean_val, dtype=pixel_data.dtype)


class ConvexHullSmoothingPlaneStrategy(SmoothingPlaneStrategy):
    method = SmoothingMethod.CONVEX_HULL

    def smooth(
        self,
        request: IlluminationCalculationRequest,
        pixel_data: np.ndarray,
        filter_size: float,
    ) -> np.ndarray:
        return ConvexHullSmoothingBackendStrategy.for_memory_type(
            backend_provider=request.convex_hull_backend_provider
        ).smooth_background_plane(
            pixel_data,
            mask=request.resolved_mask(pixel_data),
            filter_size=filter_size,
            morphology=request.morphology,
        )


class SplinesSmoothingPlaneStrategy(SmoothingPlaneStrategy):
    method = SmoothingMethod.SPLINES

    def smooth(
        self,
        request: IlluminationCalculationRequest,
        pixel_data: np.ndarray,
        filter_size: float,
    ) -> np.ndarray:
        del filter_size

        h, w = pixel_data.shape
        if request.automatic_splines:
            shortest_side = min(h, w)
            scale = max(1, shortest_side // 200)
            n_points = 5
        else:
            scale = int(request.spline_rescale)
            n_points = request.spline_points
        downsampled = pixel_data[::scale, ::scale]
        dh, dw = downsampled.shape
        y_points = np.linspace(0, dh - 1, n_points)
        x_points = np.linspace(0, dw - 1, n_points)
        yi = np.clip(np.round(y_points).astype(int), 0, dh - 1)
        xi = np.clip(np.round(x_points).astype(int), 0, dw - 1)
        spline = RectBivariateSpline(
            y_points, x_points, downsampled[np.ix_(yi, xi)], kx=3, ky=3
        )
        result = spline(np.linspace(0, dh - 1, h), np.linspace(0, dw - 1, w))
        result = request.subtract_masked_mean(result)
        return result


class RankMedianSmoothingBackendStrategy(
    CellProfilerBackendStrategyMixin,
    metaclass=AutoRegisterMeta,
):
    """Rank-median illumination smoothing keyed by OpenHCS memory/provider."""

    @staticmethod
    def disk_rows(footprint: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
        """Collapse a dense disk footprint into per-row horizontal radii."""
        center_y = footprint.shape[0] // 2
        center_x = footprint.shape[1] // 2
        rows: list[int] = []
        radii: list[int] = []
        for y in range(footprint.shape[0]):
            xs = np.flatnonzero(footprint[y])
            if xs.size == 0:
                continue
            rows.append(y - center_y)
            radii.append(int(np.max(np.abs(xs - center_x))))
        return (np.asarray(rows, dtype=np.int64), np.asarray(radii, dtype=np.int64))

    def _validate_plane_image(self, image: np.ndarray) -> None:
        del image

    def smooth_background_plane(
        self,
        pixel_data: np.ndarray,
        *,
        mask: np.ndarray | None,
        radius: int,
        morphology: MorphologyBackendStrategy,
    ) -> np.ndarray:
        """Return a rank-median smoothed illumination background plane."""
        image = np.asarray(pixel_data, dtype=np.float32)
        self._validate_plane_image(image)
        projected_mask = project_image_mask_to_data_domain(mask, image)
        mask_array = (
            None
            if projected_mask is None
            else np.asarray(projected_mask, dtype=np.bool_)
        )
        if mask_array is not None and mask_array.shape != image.shape:
            raise ValueError(
                f"Rank-median illumination mask must match the image shape; got mask {mask_array.shape!r} for image {image.shape!r}."
            )
        footprint = np.asarray(morphology.disk_footprint(radius), dtype=np.bool_)
        scaled = (image * 65535.0).astype(np.uint16)
        effective_scaled = scaled if mask_array is None else scaled.copy()
        if mask_array is not None:
            effective_scaled[~mask_array] = np.uint16(0)
        return self._smooth_effective_scaled(
            effective_scaled, footprint, radius=radius
        )

    @abstractmethod
    def _smooth_effective_scaled(
        self,
        effective_scaled: np.ndarray,
        footprint: np.ndarray,
        *,
        radius: int,
    ) -> np.ndarray:
        """Smooth a validated uint16 plane with mask already applied."""
