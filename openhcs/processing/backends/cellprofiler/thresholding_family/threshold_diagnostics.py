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
from openhcs.processing.backends.cellprofiler.thresholding_family.thresholding_threshold_numba_diagnostics_quantized import (
    _threshold_diagnostics_rectangular_mask_quantized_numba,
    _threshold_diagnostics_unmasked_finite_quantized_numba,
    quantized_threshold_diagnostic_context,
)
from arraypipe.registry import KeyedAutoRegistry


class ThresholdDiagnosticsBackendStrategy(
    CellProfilerBackendStrategyMixin,
    metaclass=AutoRegisterMeta,
):
    """Memory-backend-specific threshold diagnostic measurements."""

    def diagnostics(
        self,
        image: np.ndarray,
        mask: np.ndarray | None,
        binary_image: np.ndarray,
        *,
        proven_unit_interval_scale: int | None = None,
    ) -> tuple[float, float]:
        """Return weighted variance and sum of entropies."""
        return (
            self.weighted_variance(image, mask, binary_image),
            self.sum_of_entropies(image, mask, binary_image),
        )

    @abstractmethod
    def weighted_variance(
        self, image: np.ndarray, mask: np.ndarray, binary_image: np.ndarray
    ) -> float:
        """Compute weighted foreground/background log variance."""

    @abstractmethod
    def sum_of_entropies(
        self, image: np.ndarray, mask: np.ndarray, binary_image: np.ndarray
    ) -> float:
        """Compute foreground plus background log-histogram entropy."""


class NumpyThresholdDiagnosticsBackendStrategy(NativeNumpyBackend, ThresholdDiagnosticsBackendStrategy):
    """Independent NumPy implementation of CellProfiler threshold diagnostics."""
    def weighted_variance(
        self, image: np.ndarray, mask: np.ndarray, binary_image: np.ndarray
    ) -> float:
        return _numpy_threshold_weighted_variance(image, mask, binary_image)

    def sum_of_entropies(
        self, image: np.ndarray, mask: np.ndarray, binary_image: np.ndarray
    ) -> float:
        return _numpy_threshold_sum_of_entropies(image, mask, binary_image)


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
                weighted_variance, sum_of_entropies = _threshold_diagnostics_unmasked_finite_quantized_numba(context)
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
                            _threshold_diagnostics_rectangular_mask_quantized_numba(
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
                    weighted_variance, sum_of_entropies = (
                        _threshold_diagnostics_unmasked_finite_quantized_numba(context)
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
        if mask_array is None:
            mask_array = np.ones(image_array.shape, dtype=np.bool_)
            weighted_variance, sum_of_entropies = _threshold_diagnostics_numba(
                np.ascontiguousarray(image_array),
                np.ascontiguousarray(mask_array),
                np.ascontiguousarray(binary_array),
                _deterministic_normal_noise(image_array.shape),
            )
            return (float(weighted_variance), float(sum_of_entropies))
        weighted_variance, sum_of_entropies = _threshold_diagnostics_numba(
            np.ascontiguousarray(image_array),
            np.ascontiguousarray(mask_array),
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

    def weighted_variance(
        self, image: np.ndarray, mask: np.ndarray, binary_image: np.ndarray
    ) -> float:
        image_array = np.asarray(image)
        mask_array = np.asarray(mask, dtype=np.bool_)
        binary_array = np.asarray(binary_image, dtype=np.bool_)
        self._validate_inputs(image_array, mask_array, binary_array)
        return _numpy_threshold_weighted_variance(image_array, mask_array, binary_array)

    def sum_of_entropies(
        self, image: np.ndarray, mask: np.ndarray, binary_image: np.ndarray
    ) -> float:
        image_array = np.asarray(image)
        mask_array = np.asarray(mask, dtype=np.bool_)
        binary_array = np.asarray(binary_image, dtype=np.bool_)
        self._validate_inputs(image_array, mask_array, binary_array)
        return _numpy_threshold_sum_of_entropies(image_array, mask_array, binary_array)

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
