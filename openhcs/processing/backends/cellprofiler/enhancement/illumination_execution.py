from __future__ import annotations

import logging
import time
from abc import abstractmethod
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
from openhcs.processing.backends.cellprofiler.morphology_family.morphology_types import MorphologyBackendStrategy
from openhcs.processing.backends.cellprofiler.shared._backend import (
    CellProfilerBackendStrategyMixin,
    LegacyFastNumpyBackend,
    NativeNumpyBackend,
    NumbaNumpyBackend,
    NumpyDefaultBackend,
)
from openhcs.processing.backends.cellprofiler.shared.label_hull_geometry import (
    CellProfilerLabelHull,
    _cellprofiler_column_envelope_vertices_numba,
)
from openhcs.processing.backends.cellprofiler.shared.worm_geometry import (
    _cellprofiler_line_points,
    _fill_cellprofiler_line_points_numba,
)
from scipy.ndimage import grey_dilation
from scipy.ndimage import grey_erosion
from scipy.ndimage import maximum_filter
from scipy import ndimage as ndi
from openhcs.processing.backends.cellprofiler.image_processing.smoothing_kernels import (
    masked_linear_filter,
    unmasked_linear_filter,
)
from openhcs.processing.backends.cellprofiler.shared._backend import (
    DEFAULT_CELLPROFILER_BACKEND_SELECTION,
    BackendProviderInput,
    BackendProviderSelectionInput,
)
from scipy.ndimage import gaussian_filter
from scipy.interpolate import RectBivariateSpline
from functools import lru_cache
from arraypipe.util.numba_runtime import njit


class ConvexHullSmoothingBackendStrategy(
    CellProfilerBackendStrategyMixin,
    metaclass=AutoRegisterMeta,
):
    """Convex-hull illumination smoothing keyed by OpenHCS memory/provider."""

    def smooth_background_plane(
        self,
        pixel_data: np.ndarray,
        *,
        mask: np.ndarray,
        filter_size: float,
        morphology: MorphologyBackendStrategy,
    ) -> np.ndarray:
        """Return a smoothed illumination background plane."""
        del filter_size
        return _native_exact_level_set_convex_hull_smoothing(
            np.asarray(pixel_data, dtype=np.float32),
            mask,
            morphology,
        )

class LegacyFastNumpyConvexHullSmoothingBackendStrategy(
    LegacyFastNumpyBackend,
    ConvexHullSmoothingBackendStrategy,
):
    """Fast CP3-compatible convex-hull smoothing for NumPy planes."""

    def smooth_background_plane(
        self,
        pixel_data: np.ndarray,
        *,
        mask: np.ndarray,
        filter_size: float,
        morphology: MorphologyBackendStrategy,
    ) -> np.ndarray:
        del morphology

        image = np.asarray(pixel_data, dtype=np.float32)
        if image.ndim != 2:
            raise NotImplementedError(
                f"Legacy-fast convex-hull smoothing currently supports 2-D NumPy planes, got shape {image.shape!r}."
            )
        result = grey_dilation(
            maximum_filter(grey_erosion(image, size=3), size=max(1, int(filter_size))),
            size=3,
        )
        result = np.asarray(result, dtype=np.float32)
        result[~np.asarray(mask, dtype=bool)] = 0
        return result.astype(np.float32, copy=False)

class ExactLevelSetNumpyConvexHullSmoothingBackendStrategy(
    NumbaNumpyBackend,
    ConvexHullSmoothingBackendStrategy,
):
    """Numba-accelerated level-set convex-hull reconstruction."""

    def prepare_backend(self) -> None:
        """Compile exact convex-hull smoothing kernels during compiler preparation."""
        image = np.linspace(0.0, 1.0, 32 * 32, dtype=np.float32).reshape((32, 32))
        mask = np.ones(image.shape, dtype=np.bool_)
        morphology = MorphologyBackendStrategy.for_memory_type()
        self.smooth_background_plane(
            image, mask=mask, filter_size=3, morphology=morphology
        )
        _cellprofiler_convex_hull_transform(np.asfortranarray(image), mask)
        endpoints = np.array([0, 3], dtype=int)
        _cellprofiler_line_points(endpoints, endpoints, endpoints[::-1], endpoints)
        CellProfilerLabelHull.from_labels(
            (image > 0.5).astype(np.int32), np.array([1], dtype=np.int32)
        ).vertices()

class NativeExactLevelSetNumpyConvexHullSmoothingBackendStrategy(
    NativeNumpyBackend,
    NumpyDefaultBackend,
    ConvexHullSmoothingBackendStrategy,
):
    """Reference exact level-set convex-hull reconstruction for NumPy planes."""

def _native_exact_level_set_convex_hull_smoothing(
    image: np.ndarray, mask: np.ndarray, morphology: MorphologyBackendStrategy
) -> np.ndarray:
    if image.ndim != 2:
        raise NotImplementedError(
            f"Native exact convex-hull smoothing currently supports 2-D NumPy planes, got shape {image.shape!r}."
        )
    valid_mask = np.asarray(mask, dtype=bool)
    if valid_mask.shape != image.shape:
        raise ValueError(
            f"Convex-hull smoothing requires a mask matching the 2-D image plane, got mask {valid_mask.shape!r} for image {image.shape!r}."
        )
    if not np.any(valid_mask):
        return np.zeros(image.shape, dtype=np.float32)
    footprint = np.asarray(morphology.disk_footprint(2), dtype=bool)
    eroded = _masked_grey_morphology(
        image, valid_mask, footprint, ndi.grey_erosion, fill_value=1
    )
    output = _cellprofiler_convex_hull_transform(eroded, valid_mask)
    return _masked_grey_morphology(
        output, valid_mask, footprint, ndi.grey_dilation, fill_value=0
    ).astype(image.dtype, copy=False)

def _cellprofiler_convex_hull_transform(
    image: np.ndarray,
    mask: np.ndarray | None = None,
    *,
    levels: int = 256,
) -> np.ndarray:
    """Apply Centrosome's quantized pixel-center convex-hull transform."""
    image_array = np.asarray(image)
    valid_mask = (
        np.ones(image_array.shape, dtype=bool)
        if mask is None
        else np.asarray(mask, dtype=bool)
    )
    valid_values = image_array[valid_mask]
    if valid_values.size == 0:
        return np.zeros(image_array.shape, dtype=image_array.dtype)
    minimum = np.min(valid_values)
    maximum = np.max(valid_values)
    if minimum == maximum:
        return image_array.copy()

    scale = minimum + np.arange(levels, dtype=image_array.dtype) * (
        maximum - minimum
    ) / float(levels - 1)
    scaled = (image_array - minimum) * (levels - 1) / (maximum - minimum)
    scaled[~valid_mask] = 0
    if levels > 16:
        rough = _cellprofiler_convex_hull_transform(
            np.floor(scaled),
            levels=int(np.sqrt(levels)),
        )
        scaled = np.maximum(scaled, rough)
    scaled = scaled.astype(np.int32)
    output_levels = _incremental_quantized_hulls_numba(scaled)
    return scale[output_levels]

@njit(cache=True, inline="always")
def _next_unpainted_column_row_numba(
    successor: np.ndarray, row: int, column: int
) -> int:
    """Find the next unpainted row, compressing already-painted column runs."""
    while successor[row, column] != row:
        following = successor[row, column]
        successor[row, column] = successor[following, column]
        row = following
    return row

@njit(cache=True)
def _paint_column_envelope_level_numba(
    vertices: np.ndarray,
    vertex_count: int,
    output: np.ndarray,
    successor: np.ndarray,
    level: int,
    line_rows: np.ndarray,
    line_columns: np.ndarray,
) -> None:
    """Fill each column enclosed by the canonical CP rasterized hull edges."""
    width = output.shape[1]
    low = np.full(width, np.iinfo(np.int64).max, np.int64)
    high = np.full(width, np.iinfo(np.int64).min, np.int64)
    for segment in range(vertex_count):
        following = (segment + 1) % vertex_count
        count = _fill_cellprofiler_line_points_numba(
            vertices[segment, 0],
            vertices[segment, 1],
            vertices[following, 0],
            vertices[following, 1],
            line_rows,
            line_columns,
            0,
        )
        for position in range(count):
            column = line_columns[position]
            row = line_rows[position]
            low[column] = min(low[column], row)
            high[column] = max(high[column], row)
    for column in range(width):
        if low[column] == np.iinfo(np.int64).max:
            continue
        row = _next_unpainted_column_row_numba(successor, low[column], column)
        while row <= high[column]:
            output[row, column] = level
            successor[row, column] = _next_unpainted_column_row_numba(
                successor, row + 1, column
            )
            row = successor[row, column]

@njit(cache=True)
def _incremental_quantized_hulls_numba(scaled: np.ndarray) -> np.ndarray:
    """Reuse cumulative column extrema for descending quantized level sets."""
    height, width = scaled.shape
    flat = scaled.ravel()
    minimum_code = np.int64(np.min(flat))
    span = np.int64(np.max(flat)) - minimum_code + 1
    # Bound dense indexing by the pixel domain; arbitrary sparse int32 codes
    # retain the observed-code calculation without allocating across their range.
    dense = span <= flat.size
    if dense:
        histogram = np.zeros(span, np.int64)
        observed_count = 0
        for value in flat:
            histogram[np.int64(value) - minimum_code] += 1
        for count in histogram:
            if count:
                observed_count += 1
        levels = np.empty(observed_count, np.int32)
        counts = np.empty(observed_count, np.int64)
        lookup = np.empty(span, np.int64)
        index = 0
        for code in range(span):
            if histogram[code]:
                levels[index] = minimum_code + code
                counts[index] = histogram[code]
                lookup[code] = index
                index += 1
    else:
        levels = np.unique(flat)
        counts = np.zeros(levels.size, np.int64)
        lookup = np.empty(0, np.int64)
        for value in flat:
            counts[np.searchsorted(levels, value)] += 1
    offsets = np.zeros(levels.size + 1, np.int64)
    for index in range(levels.size):
        offsets[index + 1] = offsets[index] + counts[index]
    cursors = offsets.copy()
    positions = np.empty(flat.size, np.int64)
    for position in range(flat.size):
        index = (
            lookup[np.int64(flat[position]) - minimum_code]
            if dense
            else np.searchsorted(levels, flat[position])
        )
        positions[cursors[index]] = position
        cursors[index] += 1
    row_minimum = np.full(width, np.iinfo(np.int64).max, np.int64)
    row_maximum = np.full(width, np.iinfo(np.int64).min, np.int64)
    vertices = np.empty((width * 2, 2), np.int64)
    line_rows = np.empty(max(height, width), np.int64)
    line_columns = np.empty(line_rows.size, np.int64)
    output = np.full((height, width), levels[0], np.int32)
    successor = np.empty((height + 1, width), np.int64)
    for row in range(height + 1):
        for column in range(width):
            successor[row, column] = row
    for level_index in range(levels.size - 1, 0, -1):
        changed = False
        for cursor in range(offsets[level_index], offsets[level_index + 1]):
            position = positions[cursor]
            row, column = position // width, position % width
            if row < row_minimum[column]:
                row_minimum[column] = row
                changed = True
            if row > row_maximum[column]:
                row_maximum[column] = row
                changed = True
        if changed:
            vertex_count = _cellprofiler_column_envelope_vertices_numba(
                row_minimum, row_maximum, 0, vertices
            )
            _paint_column_envelope_level_numba(
                vertices,
                vertex_count,
                output,
                successor,
                levels[level_index],
                line_rows,
                line_columns,
            )
    return output

def _masked_grey_morphology(
    image: np.ndarray,
    mask: np.ndarray,
    footprint: np.ndarray,
    morph_fn,
    *,
    fill_value: int,
) -> np.ndarray:
    """Match centrosome.cpmorphology masked grey erosion/dilation semantics."""
    radius = max(1, int(np.ceil(np.max(np.asarray(footprint.shape)) / 2 - 0.5)))
    padded = np.full(
        np.asarray(image.shape) + radius * 2, fill_value, dtype=image.dtype
    )
    core = tuple(slice(radius, -radius) for _ in image.shape)
    padded[core] = image
    padded[core][~mask] = fill_value
    result = np.asarray(morph_fn(padded, footprint=footprint)[core], dtype=np.float64)
    result[~mask] = image[~mask]
    return result



def _prepare_polynomial_image(pixel_data: np.ndarray) -> np.ndarray:
    image = np.ascontiguousarray(pixel_data, dtype=np.float64)
    if image.ndim != 2:
        raise NotImplementedError(
            f"Fit-polynomial illumination smoothing currently supports 2-D NumPy planes, got shape {image.shape!r}."
        )
    return image

def _solve_and_evaluate_polynomial_surface(
    image: np.ndarray, gram: np.ndarray, rhs: np.ndarray
) -> np.ndarray:
    coeffs = np.linalg.lstsq(gram, rhs, rcond=None)[0]
    return _evaluate_polynomial_surface_numba(
        image.shape[0], image.shape[1], np.ascontiguousarray(coeffs, dtype=np.float64)
    )

def fit_polynomial_surface_unmasked(pixel_data: np.ndarray) -> np.ndarray:
    """Fit CP's quadratic illumination surface across all pixels."""
    image = _prepare_polynomial_image(pixel_data)
    gram = fit_polynomial_unmasked_gram(image.shape[0], image.shape[1])
    rhs = _fit_polynomial_unmasked_rhs_numba(image)
    return _solve_and_evaluate_polynomial_surface(image, gram, rhs)

def fit_polynomial_surface_masked(
    pixel_data: np.ndarray, mask: np.ndarray
) -> np.ndarray:
    """Fit CP's quadratic illumination surface over a boolean mask."""
    image = _prepare_polynomial_image(pixel_data)
    mask_array = np.ascontiguousarray(mask, dtype=np.bool_)
    if mask_array.shape != image.shape:
        raise ValueError(
            f"Fit-polynomial illumination mask must match the image shape; got mask {mask_array.shape!r} for image {image.shape!r}."
        )
    gram, rhs = _fit_polynomial_normal_equations_numba(image, mask_array, True)
    return _solve_and_evaluate_polynomial_surface(image, gram, rhs)

@lru_cache(maxsize=16)
def fit_polynomial_unmasked_gram(height: int, width: int) -> np.ndarray:
    return _fit_polynomial_unmasked_gram_numba(int(height), int(width))

@njit(cache=True)
def _fit_polynomial_unmasked_gram_numba(height: int, width: int) -> np.ndarray:
    gram = np.zeros((6, 6), dtype=np.float64)
    features = np.empty(6, dtype=np.float64)
    for row in range(height):
        y_value = row / height - 0.5
        y2 = y_value * y_value
        for col in range(width):
            x_value = col / width - 0.5
            features[0] = x_value * x_value
            features[1] = y2
            features[2] = x_value * y_value
            features[3] = x_value
            features[4] = y_value
            features[5] = 1.0
            for i in range(6):
                for j in range(6):
                    gram[i, j] += features[i] * features[j]
    return gram

@njit(cache=True)
def _fit_polynomial_unmasked_rhs_numba(pixel_data: np.ndarray) -> np.ndarray:
    height, width = pixel_data.shape
    rhs = np.zeros(6, dtype=np.float64)
    for row in range(height):
        y_value = row / height - 0.5
        y2 = y_value * y_value
        for col in range(width):
            x_value = col / width - 0.5
            value = pixel_data[row, col]
            rhs[0] += x_value * x_value * value
            rhs[1] += y2 * value
            rhs[2] += x_value * y_value * value
            rhs[3] += x_value * value
            rhs[4] += y_value * value
            rhs[5] += value
    return rhs

@njit(cache=True)
def _fit_polynomial_normal_equations_numba(
    pixel_data: np.ndarray, mask: np.ndarray, has_mask: bool
) -> tuple[np.ndarray, np.ndarray]:
    height, width = pixel_data.shape
    gram = np.zeros((6, 6), dtype=np.float64)
    rhs = np.zeros(6, dtype=np.float64)
    features = np.empty(6, dtype=np.float64)
    for row in range(height):
        y_value = row / height - 0.5
        y2 = y_value * y_value
        for col in range(width):
            if has_mask and (not mask[row, col]):
                continue
            x_value = col / width - 0.5
            features[0] = x_value * x_value
            features[1] = y2
            features[2] = x_value * y_value
            features[3] = x_value
            features[4] = y_value
            features[5] = 1.0
            value = pixel_data[row, col]
            for i in range(6):
                rhs[i] += features[i] * value
                for j in range(6):
                    gram[i, j] += features[i] * features[j]
    return (gram, rhs)

@njit(cache=True)
def _evaluate_polynomial_surface_numba(
    height: int, width: int, coeffs: np.ndarray
) -> np.ndarray:
    output = np.empty((height, width), dtype=np.float64)
    for row in range(height):
        y_value = row / height - 0.5
        y2 = y_value * y_value
        for col in range(width):
            x_value = col / width - 0.5
            output[row, col] = (
                coeffs[0] * x_value * x_value
                + coeffs[1] * y2
                + coeffs[2] * x_value * y_value
                + coeffs[3] * x_value
                + coeffs[4] * y_value
                + coeffs[5]
            )
    return output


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
        filter_size = self.filter_size_method.calculate(
            manual_filter_size=self.manual_filter_size,
            object_width=self.object_width,
            spatial_image_shape=self.spatial_image_shape,
        )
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
        smoothed_image = self.smoothing_method.smooth(
            pixel_data,
            filter_size,
            fit_polynomial=self.fit_polynomial_surface,
            gaussian_plane=self.gaussian_filter_plane,
            median_plane=self.smooth_median_plane,
            average_plane=self.smooth_average_plane,
            convex_hull_plane=self.smooth_convex_hull_plane,
            splines_plane=self.smooth_splines_plane,
        )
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

    def smooth_median_plane(
        self, pixel_data: np.ndarray, filter_size: float
    ) -> np.ndarray:
        filter_sigma = max(1, int(filter_size / 2.35 + 0.5))
        return RankMedianSmoothingBackendStrategy.for_memory_type(
            backend_provider=self.rank_median_backend_provider
        ).smooth_background_plane(
            pixel_data,
            mask=self.mask,
            radius=filter_sigma,
            morphology=self.morphology,
        )

    def smooth_convex_hull_plane(
        self, pixel_data: np.ndarray, filter_size: float
    ) -> np.ndarray:
        return ConvexHullSmoothingBackendStrategy.for_memory_type(
            backend_provider=self.convex_hull_backend_provider
        ).smooth_background_plane(
            pixel_data,
            mask=self.resolved_mask(pixel_data),
            filter_size=filter_size,
            morphology=self.morphology,
        )

    def smooth_average_plane(self, pixel_data: np.ndarray) -> np.ndarray:
        mean_val = (
            np.mean(pixel_data[self.mask])
            if self.mask is not None
            else np.mean(pixel_data)
        )
        return np.full(pixel_data.shape, mean_val, dtype=pixel_data.dtype)

    def smooth_splines_plane(self, pixel_data: np.ndarray) -> np.ndarray:
        h, w = pixel_data.shape
        if self.automatic_splines:
            shortest_side = min(h, w)
            scale = max(1, shortest_side // 200)
            n_points = 5
        else:
            scale = int(self.spline_rescale)
            n_points = self.spline_points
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
