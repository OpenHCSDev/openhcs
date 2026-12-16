from __future__ import annotations

import math
from abc import abstractmethod
from dataclasses import dataclass
from typing import ClassVar

import numpy as np
from metaclass_registry import AutoRegisterMeta

from openhcs.processing.backends.cellprofiler.shared._backend import (
    CellProfilerBackendStrategyMixin,
    NativeNumpyBackend,
    NumbaNumpyDefaultBackend,
)
from openhcs.processing.backends.cellprofiler.shared.field_mixins import (
    ImageOptionalMaskFieldsMixin,
)
from openhcs.processing.backends.cellprofiler.thresholding_family.threshold_primitives import (
    _numpy_threshold_sum_of_entropies,
    _numpy_threshold_weighted_variance,
)
from openhcs.processing.backends.cellprofiler.thresholding_family.threshold_types import threshold_mask_for_image_domain
from openhcs.processing.backends.cellprofiler.thresholding_family.thresholding_threshold_numba_diagnostics import (
    _deterministic_normal_noise,
    _threshold_diagnostics_numba,
    _threshold_diagnostics_unmasked_finite_numba,
    rectangular_mask_domain,
)
from typing import NamedTuple
from openhcs.processing.backends.cellprofiler.thresholding_family.thresholding_threshold_numba_diagnostics import (
    CELLPROFILER_THRESHOLD_ENTROPY_BINS,
    CELLPROFILER_THRESHOLD_ENTROPY_DELTA,
    _histogram_entropy_numba,
    _threshold_weighted_variance_from_sums,
)
from arraypipe.registry import KeyedAutoRegistry


class QuantizedThresholdDiagnosticContext(NamedTuple):
    """Shared quantized diagnostic arrays for CellProfiler threshold scoring."""

    codes: np.ndarray
    binary_image: np.ndarray
    noise: np.ndarray
    values: np.ndarray
    weighted_log_values: np.ndarray
    entropy_log_values: np.ndarray
    entropy_log_delta_values: np.ndarray

class QuantizedThresholdCodebook(NamedTuple):
    """Exact runtime values associated with one proven quantized image."""

    codes: np.ndarray
    values: np.ndarray

def _populate_quantized_threshold_codebook_numba(
    image: np.ndarray,
    scale: int,
    codes: np.ndarray,
    values: np.ndarray,
    populated: np.ndarray,
) -> bool:
    flat_image = image.ravel()
    flat_codes = codes.ravel()
    scale_float = float(scale)
    for index in range(flat_image.size):
        value = flat_image[index]
        if not np.isfinite(value):
            return False
        code = int(np.rint(value * scale_float))
        if code < 0 or code > scale:
            return False
        if populated[code]:
            if values[code] != value:
                return False
        else:
            values[code] = value
            populated[code] = True
        flat_codes[index] = code
    return True

def quantized_threshold_codebook(
    image: np.ndarray, scale: int
) -> QuantizedThresholdCodebook | None:
    """Return exact per-code runtime values for a proven quantized image."""
    image_array = np.asarray(image)
    scale_value = int(scale)
    if scale_value <= 0 or not np.issubdtype(image_array.dtype, np.floating):
        return None
    code_dtype = np.uint8 if scale_value <= int(np.iinfo(np.uint8).max) else np.uint16
    codes = np.empty(image_array.shape, dtype=code_dtype)
    values = np.zeros(scale_value + 1, dtype=image_array.dtype)
    populated = np.zeros(scale_value + 1, dtype=np.bool_)
    if not _populate_quantized_threshold_codebook_numba(
        image_array,
        scale_value,
        codes,
        values,
        populated,
    ):
        return None
    return QuantizedThresholdCodebook(
        codes=np.ascontiguousarray(codes),
        values=values,
    )

def quantized_threshold_diagnostic_context(
    image: np.ndarray,
    binary_image: np.ndarray,
    noise: np.ndarray,
    scale: int,
) -> QuantizedThresholdDiagnosticContext | None:
    """Build exact producer-dtype log tables for the quantized fast path."""
    codebook = quantized_threshold_codebook(image, scale)
    if codebook is None:
        return None
    values = codebook.values
    weighted_log_values = np.zeros(values.shape, dtype=np.float64)
    positive_values = values > 0.0
    weighted_log_values[positive_values] = np.log2(
        values[positive_values].astype(np.float64)
    )
    delta = np.asarray(CELLPROFILER_THRESHOLD_ENTROPY_DELTA, dtype=values.dtype)
    entropy_values = np.clip(
        values,
        delta,
        np.asarray(1.0, dtype=values.dtype),
    )
    return QuantizedThresholdDiagnosticContext(
        codes=codebook.codes,
        binary_image=np.ascontiguousarray(binary_image),
        noise=noise,
        values=values,
        weighted_log_values=weighted_log_values,
        entropy_log_values=np.log2(entropy_values),
        entropy_log_delta_values=np.log2(entropy_values + delta),
    )

def _numpy_uniform_histogram_bin_index_numba(
    value: float,
    lower: float,
    upper: float,
    bin_edges: np.ndarray,
) -> int:
    """Return NumPy's corrected uniform-histogram bin index."""
    bin_count = CELLPROFILER_THRESHOLD_ENTROPY_BINS
    bin_index = int(((value - lower) / (upper - lower)) * float(bin_count))
    if bin_index == bin_count:
        bin_index -= 1
    if bin_index < 0 or bin_index >= bin_count:
        return -1
    if value < bin_edges[bin_index]:
        bin_index -= 1
    if bin_index < 0:
        return -1
    if value >= bin_edges[bin_index + 1] and bin_index != bin_count - 1:
        bin_index += 1
    return bin_index

def _producer_dtype_clamped_entropy_logs_numba(
    minval: float,
    values: np.ndarray,
) -> tuple[float, float]:
    """Return clamp logs after NumPy's producer-dtype scalar cast."""
    typed_scalars = np.empty(2, dtype=values.dtype)
    typed_scalars[0] = minval
    typed_scalars[1] = CELLPROFILER_THRESHOLD_ENTROPY_DELTA
    clipped = typed_scalars[0]
    delta = typed_scalars[1]
    if clipped < delta:
        clipped = delta
    elif clipped > 1.0:
        clipped = 1.0
    clipped_plus_delta = clipped + delta
    typed_scalars[0] = math.log2(float(clipped))
    typed_scalars[1] = math.log2(float(clipped_plus_delta))
    return float(typed_scalars[0]), float(typed_scalars[1])

def _threshold_diagnostics_box_quantized_numba(
    context: QuantizedThresholdDiagnosticContext,
    y0: int,
    y1: int,
    x0: int,
    x1: int,
) -> tuple[float, float]:
    codes = context.codes
    binary_image = context.binary_image
    noise = context.noise
    values = context.values
    weighted_log_values = context.weighted_log_values
    entropy_log_values = context.entropy_log_values
    entropy_log_delta_values = context.entropy_log_delta_values
    height, width = codes.shape
    if height == 0 or width == 0 or y0 >= y1 or x0 >= x1:
        return 0.0, 0.0

    max_value = values[codes[y0, x0]]
    for y in range(y0, y1):
        for x in range(x0, x1):
            value = values[codes[y, x]]
            if value > max_value:
                max_value = value

    weighted_variance = 0.0
    minval = max_value / 256.0
    (
        clamped_entropy_log,
        clamped_entropy_log_delta,
    ) = _producer_dtype_clamped_entropy_logs_numba(minval, values)
    lower = np.inf
    upper = -np.inf
    fg_count = 0
    bg_count = 0
    if minval > 0.0:
        minval_log = math.log2(minval)
        fg_sum = 0.0
        bg_sum = 0.0
        fg_sumsq = 0.0
        bg_sumsq = 0.0
        for y in range(y0, y1):
            for x in range(x0, x1):
                code = codes[y, x]
                value = values[code]
                if value < minval:
                    weighted_log_value = minval_log
                    entropy_log_value = clamped_entropy_log
                    log_delta_value = clamped_entropy_log_delta
                else:
                    weighted_log_value = weighted_log_values[code]
                    entropy_log_value = entropy_log_values[code]
                    log_delta_value = entropy_log_delta_values[code]
                noise_value = noise[y, x]
                log_smoothed_value = (
                    log_delta_value * noise_value
                    + (1.0 - noise_value) * entropy_log_value
                )
                if log_smoothed_value > 0.0:
                    log_smoothed_value = 0.0
                if log_smoothed_value < lower:
                    lower = log_smoothed_value
                if log_smoothed_value > upper:
                    upper = log_smoothed_value
                if binary_image[y, x]:
                    fg_count += 1
                    fg_sum += weighted_log_value
                    fg_sumsq += weighted_log_value * weighted_log_value
                else:
                    bg_count += 1
                    bg_sum += weighted_log_value
                    bg_sumsq += weighted_log_value * weighted_log_value

        weighted_variance = _threshold_weighted_variance_from_sums(
            fg_count,
            bg_count,
            fg_sum,
            bg_sum,
            fg_sumsq,
            bg_sumsq,
        )

    if minval == 0.0:
        return weighted_variance, 0.0

    if upper == lower:
        return weighted_variance, math.log2(float(fg_count + bg_count))
    if fg_count == 0 or bg_count == 0:
        return weighted_variance, 0.0

    foreground_hist = np.zeros(CELLPROFILER_THRESHOLD_ENTROPY_BINS, dtype=np.int64)
    background_hist = np.zeros(CELLPROFILER_THRESHOLD_ENTROPY_BINS, dtype=np.int64)
    bin_edges = np.linspace(
        lower,
        upper,
        CELLPROFILER_THRESHOLD_ENTROPY_BINS + 1,
    )
    for y in range(y0, y1):
        for x in range(x0, x1):
            code = codes[y, x]
            value = values[code]
            if value < minval:
                entropy_log_value = clamped_entropy_log
                log_delta_value = clamped_entropy_log_delta
            else:
                entropy_log_value = entropy_log_values[code]
                log_delta_value = entropy_log_delta_values[code]
            noise_value = noise[y, x]
            log_smoothed_value = (
                log_delta_value * noise_value + (1.0 - noise_value) * entropy_log_value
            )
            if log_smoothed_value > 0.0:
                log_smoothed_value = 0.0
            bin_index = _numpy_uniform_histogram_bin_index_numba(
                log_smoothed_value,
                lower,
                upper,
                bin_edges,
            )
            if bin_index < 0:
                continue
            if binary_image[y, x]:
                foreground_hist[bin_index] += 1
            else:
                background_hist[bin_index] += 1

    return weighted_variance, _histogram_entropy_numba(
        foreground_hist,
        fg_count,
    ) + _histogram_entropy_numba(
        background_hist,
        bg_count,
    )



class ThresholdDiagnosticsBackendStrategy(
    CellProfilerBackendStrategyMixin,
    metaclass=AutoRegisterMeta,
):
    """Memory-backend-specific threshold diagnostic measurements."""

    @abstractmethod
    def diagnostics(
        self,
        image: np.ndarray,
        mask: np.ndarray | None,
        binary_image: np.ndarray,
        *,
        proven_unit_interval_scale: int | None = None,
    ) -> tuple[float, float]:
        """Return weighted variance and sum of entropies."""


class NumpyThresholdDiagnosticsBackendStrategy(NativeNumpyBackend, ThresholdDiagnosticsBackendStrategy):
    """Independent NumPy implementation of CellProfiler threshold diagnostics."""

    def diagnostics(
        self,
        image: np.ndarray,
        mask: np.ndarray | None,
        binary_image: np.ndarray,
        *,
        proven_unit_interval_scale: int | None = None,
    ) -> tuple[float, float]:
        del proven_unit_interval_scale
        return (
            _numpy_threshold_weighted_variance(image, mask, binary_image),
            _numpy_threshold_sum_of_entropies(image, mask, binary_image),
        )


@dataclass(frozen=True)
class ThresholdDiagnosticRequest(ImageOptionalMaskFieldsMixin):
    """Typed inputs for one CellProfiler threshold diagnostic measurement."""

    backend: NumbaNumpyThresholdDiagnosticsBackendStrategy
    domain: type[ThresholdDiagnosticDomain]
    binary_image: np.ndarray
    proven_unit_interval_scale: int | None

    @classmethod
    def from_inputs(
        cls,
        *,
        backend: NumbaNumpyThresholdDiagnosticsBackendStrategy,
        image: np.ndarray,
        mask: np.ndarray | None = None,
        binary_image: np.ndarray,
        proven_unit_interval_scale: int | None,
    ) -> ThresholdDiagnosticRequest:
        image_array = np.asarray(image)
        binary_array = np.asarray(binary_image, dtype=np.bool_)
        if binary_array.shape != image_array.shape:
            raise ValueError(
                "Threshold diagnostics binary image must match the image shape; "
                f"got binary {binary_array.shape!r} for image {image_array.shape!r}."
            )
        mask_array = (
            None
            if mask is None
            else threshold_mask_for_image_domain(
                mask,
                image_array.shape,
                context="Threshold diagnostics",
            )
        )
        return cls(
            backend=backend,
            domain=ThresholdDiagnosticDomain.of_rank(image_array.ndim),
            image=image_array,
            mask=mask_array,
            binary_image=binary_array,
            proven_unit_interval_scale=proven_unit_interval_scale,
        )

    def for_request_diagnostics_whole_image(self, matrix_shape, flat_mask):
        """Handle request presence for NumbaNumpyThresholdDiagnosticsBackendStrategy.diagnostics_whole_image."""
        if self.mask is not None:
            return np.ascontiguousarray(self.mask.reshape(matrix_shape))
        return flat_mask

    def unmasked_finite_diagnostics_numba(self, flat_image, flat_binary, noise) -> tuple[float, float]:
        """Handle request presence for NumbaNumpyThresholdDiagnosticsBackendStrategy.diagnostics_whole_image."""
        if self.proven_unit_interval_scale is not None:
            scale = int(self.proven_unit_interval_scale)
            context = quantized_threshold_diagnostic_context(flat_image, flat_binary, noise, scale)
            if context is not None:
                weighted_variance, sum_of_entropies = _threshold_diagnostics_box_quantized_numba(context, 0, flat_image.shape[0], 0, flat_image.shape[1])
                return (float(weighted_variance), float(sum_of_entropies))
        weighted_variance, sum_of_entropies = _threshold_diagnostics_unmasked_finite_numba(flat_image, flat_binary, noise)
        return (float(weighted_variance), float(sum_of_entropies))


class ThresholdDiagnosticDomain(KeyedAutoRegistry, registry_key="name"):
    """Image domain CellProfiler threshold diagnostics are measured in.

    Each domain is a subclass that applies the diagnostics in that domain.
    """

    __registry__: ClassVar[dict[str, type[ThresholdDiagnosticDomain]]] = {}

    name: ClassVar[str | None]

    @staticmethod
    def of_rank(ndim: int) -> type[ThresholdDiagnosticDomain]:
        """Planar images use the 2-D path; every other rank is one image."""
        return PlanarThresholdDiagnostics if ndim == 2 else WholeImageThresholdDiagnostics

    @classmethod
    @abstractmethod
    def diagnostics(cls, request: ThresholdDiagnosticRequest) -> tuple[float, float]:
        """Return weighted variance and sum of entropies for ``request``."""


class PlanarThresholdDiagnostics(ThresholdDiagnosticDomain):
    """Use the optimized 2-D backend path for planar CellProfiler images."""

    name = "planar_image"

    @classmethod
    def diagnostics(cls, request: ThresholdDiagnosticRequest) -> tuple[float, float]:
        return request.backend.diagnostics_planar(request)


class WholeImageThresholdDiagnostics(ThresholdDiagnosticDomain):
    """Measure ND images as one CellProfiler image domain."""

    name = "nd_image"

    @classmethod
    def diagnostics(cls, request: ThresholdDiagnosticRequest) -> tuple[float, float]:
        return request.backend.diagnostics_whole_image(request)


class NumbaNumpyThresholdDiagnosticsBackendStrategy(
    NumbaNumpyDefaultBackend, ThresholdDiagnosticsBackendStrategy
):
    """Numba-accelerated NumPy implementation of threshold diagnostics."""
    def prepare_backend(self) -> None:
        image64 = np.linspace(0.0, 1.0, 16, dtype=np.float64).reshape((4, 4))
        image32 = image64.astype(np.float32)
        full_mask = np.ones(image32.shape, dtype=np.bool_)
        partial_mask = full_mask.copy()
        partial_mask[:, :1] = False
        for image in (image64, image32):
            binary = image > 0.5
            self.diagnostics(image, full_mask, binary)
            self.diagnostics(image[None, ...], full_mask[None, ...], binary[None, ...])
            self.diagnostics(image, partial_mask, binary)
            self.diagnostics(
                image[None, ...], partial_mask[None, ...], binary[None, ...]
            )
        for image in (image64, image32):
            for code_dtype in (np.uint8, np.uint16):
                scale = int(np.iinfo(code_dtype).max)
                producer_scale = image.dtype.type(scale)
                quantized_image = np.rint(image * producer_scale) / producer_scale
                quantized_binary = quantized_image > 0.5
                self.diagnostics(
                    quantized_image,
                    None,
                    quantized_binary,
                    proven_unit_interval_scale=scale,
                )
                self.diagnostics(
                    quantized_image,
                    partial_mask,
                    quantized_binary,
                    proven_unit_interval_scale=scale,
                )
                self.diagnostics(
                    quantized_image[None, ...],
                    None,
                    quantized_binary[None, ...],
                    proven_unit_interval_scale=scale,
                )
                self.diagnostics(
                    quantized_image[None, ...],
                    partial_mask[None, ...],
                    quantized_binary[None, ...],
                    proven_unit_interval_scale=scale,
                )

    def diagnostics(
        self,
        image: np.ndarray,
        mask: np.ndarray | None,
        binary_image: np.ndarray,
        *,
        proven_unit_interval_scale: int | None = None,
    ) -> tuple[float, float]:
        request = ThresholdDiagnosticRequest.from_inputs(
            backend=self,
            image=image,
            mask=mask,
            binary_image=binary_image,
            proven_unit_interval_scale=proven_unit_interval_scale,
        )
        return request.domain.diagnostics(request)

    def diagnostics_planar(
        self,
        request: ThresholdDiagnosticRequest,
    ) -> tuple[float, float]:
        image_array = request.image
        mask_array = request.mask
        binary_array = request.binary_image
        proven_unit_interval_scale = request.proven_unit_interval_scale
        if mask_array is None:
            self._validate_unmasked_inputs(image_array, binary_array)
            full_mask = True
        else:
            self._validate_inputs(image_array, mask_array, binary_array)
            full_mask = bool(np.all(mask_array))
            if not full_mask and proven_unit_interval_scale is not None:
                mask_domain = rectangular_mask_domain(mask_array)
                if mask_domain is not None:
                    cropped_image = image_array[mask_domain.slices]
                    context = quantized_threshold_diagnostic_context(
                        image_array,
                        binary_array,
                        _deterministic_normal_noise(image_array.shape),
                        int(proven_unit_interval_scale),
                    )
                    if context is not None and bool(np.all(np.isfinite(cropped_image))):
                        y_slice, x_slice = mask_domain.slices
                        weighted_variance, sum_of_entropies = (
                            _threshold_diagnostics_box_quantized_numba(
                                context,
                                int(y_slice.start),
                                int(y_slice.stop),
                                int(x_slice.start),
                                int(x_slice.stop),
                            )
                        )
                        return (float(weighted_variance), float(sum_of_entropies))
        if full_mask and bool(np.all(np.isfinite(image_array))):
            if proven_unit_interval_scale is not None:
                context = quantized_threshold_diagnostic_context(
                    image_array,
                    binary_array,
                    _deterministic_normal_noise(image_array.shape),
                    int(proven_unit_interval_scale),
                )
                if context is not None:
                    height, width = image_array.shape
                    weighted_variance, sum_of_entropies = (
                        _threshold_diagnostics_box_quantized_numba(
                            context, 0, height, 0, width
                        )
                    )
                    return (float(weighted_variance), float(sum_of_entropies))
            weighted_variance, sum_of_entropies = (
                _threshold_diagnostics_unmasked_finite_numba(
                    np.ascontiguousarray(image_array),
                    np.ascontiguousarray(binary_array),
                    _deterministic_normal_noise(image_array.shape),
                )
            )
            return (float(weighted_variance), float(sum_of_entropies))
        resolved_mask = (
            np.ones(image_array.shape, dtype=np.bool_)
            if mask_array is None
            else mask_array
        )
        weighted_variance, sum_of_entropies = _threshold_diagnostics_numba(
            np.ascontiguousarray(image_array),
            np.ascontiguousarray(resolved_mask),
            np.ascontiguousarray(binary_array),
            _deterministic_normal_noise(image_array.shape),
        )
        return (float(weighted_variance), float(sum_of_entropies))

    def diagnostics_whole_image(
        self,
        request: ThresholdDiagnosticRequest,
    ) -> tuple[float, float]:
        """Evaluate an ND CellProfiler image as one flattened measurement domain."""
        image_array = request.image
        binary_array = request.binary_image
        matrix_shape = (math.prod(image_array.shape[:-1]), image_array.shape[-1])
        flat_image = np.ascontiguousarray(image_array.reshape(matrix_shape))
        flat_binary = np.ascontiguousarray(binary_array.reshape(matrix_shape))
        flat_mask = None
        flat_mask = request.for_request_diagnostics_whole_image(matrix_shape, flat_mask)
        noise = _deterministic_normal_noise(image_array.shape).reshape(matrix_shape)

        full_mask = flat_mask is None or bool(np.all(flat_mask))
        if full_mask and bool(np.all(np.isfinite(flat_image))):
            return request.unmasked_finite_diagnostics_numba(flat_image, flat_binary, noise)

        if flat_mask is None:
            flat_mask = np.ones(flat_image.shape, dtype=np.bool_)
        weighted_variance, sum_of_entropies = _threshold_diagnostics_numba(
            flat_image,
            flat_mask,
            flat_binary,
            noise,
        )
        return (float(weighted_variance), float(sum_of_entropies))

    def _validate_unmasked_inputs(
        self, image_array: np.ndarray, binary_array: np.ndarray
    ) -> None:
        if image_array.ndim != 2:
            raise NotImplementedError(
                f"CellProfiler threshold diagnostics currently support 2-D NumPy planes, got shape {image_array.shape!r}."
            )
        if binary_array.shape != image_array.shape:
            raise ValueError(
                f"Threshold diagnostics binary image must match the image shape; got binary {binary_array.shape!r} for image {image_array.shape!r}."
            )

    def _validate_inputs(
        self, image_array: np.ndarray, mask_array: np.ndarray, binary_array: np.ndarray
    ) -> None:
        if image_array.ndim != 2:
            raise NotImplementedError(
                f"CellProfiler threshold diagnostics currently support 2-D NumPy planes, got shape {image_array.shape!r}."
            )
        if mask_array.shape != image_array.shape:
            raise ValueError(
                f"Threshold diagnostics mask must match the image shape; got mask {mask_array.shape!r} for image {image_array.shape!r}."
            )
        if binary_array.shape != image_array.shape:
            raise ValueError(
                f"Threshold diagnostics binary image must match the image shape; got binary {binary_array.shape!r} for image {image_array.shape!r}."
            )
