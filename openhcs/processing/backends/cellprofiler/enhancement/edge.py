"""CellProfiler-compatible edge enhancement backend semantics."""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass
from enum import Enum
from typing import ClassVar
import warnings

import numpy as np
from arraypipe.callable.callable_preparation import PersistentNumbaKernelPreparation
from arraypipe.callable.processing_contracts import Pure2DContract
from arraypipe.memory.decorators import numpy as numpy_decorator
from arraypipe.payload.runtime_image_values import ImagePayload
from python_introspect import public_names_from_objects
from skimage import filters
from skimage.feature import canny

from openhcs.interop.cellprofiler.module_artifact_declarations import (
    StandardImageInputOutputSettingsMixin,
)
from openhcs.interop.cellprofiler.module_declarations import (
    CellProfilerModule,
)
from openhcs.interop.cellprofiler.settings_binder import SettingToKeywordBinding
from openhcs.processing.backends.cellprofiler.enhancement.edge_kernels import (
    _native_kirsch,
    _native_laplacian_of_gaussian,
    _native_roberts,
    _sobel_numba_kernel,
)
from openhcs.processing.backends.cellprofiler.image_processing.image_geometry import (
    CellProfilerPlaneGeometry,
)
from openhcs.processing.backends.cellprofiler.shared._backend import (
    BackendProvider,
    BackendProviderInput,
    CellProfilerBackendSelection,
    DEFAULT_CELLPROFILER_BACKEND_SELECTION,
    NativeBackendProvider,
    NumbaBackendProvider,
)
from openhcs.processing.backends.cellprofiler.shared.enum_attributes import (
    CellProfilerEnumAttributeMixin,
)
from openhcs.processing.backends.cellprofiler.shared.field_mixins import (
    ImageMaskFieldsMixin,
)
from openhcs.processing.backends.cellprofiler.thresholding_family.thresholding_threshold_numba_otsu_weighted import (
    sorted_three_class_otsu_thresholds,
)


def _unsupported_edge_backend(request: EdgeEnhancementRequest) -> NotImplementedError:
    return NotImplementedError(
        f"No CellProfiler edge enhancement backend is registered for provider "
        f"{request.backend_provider.selection_name!r}, method {request.method.value!r}, "
        f"direction {request.direction.value!r}."
    )


def _enhance_sobel_numba(request: EdgeEnhancementRequest) -> np.ndarray:
    return _sobel_numba_kernel(
        np.ascontiguousarray(request.image, dtype=np.float32),
        np.ascontiguousarray(request.mask, dtype=np.bool_),
        request.direction.includes_horizontal_response,
        request.direction.includes_vertical_response,
    )


def _enhance_sobel_native(request: EdgeEnhancementRequest) -> np.ndarray:
    return request.direction.compute_gradient_response(
        request.image,
        request.mask,
        filters.sobel_h,
        filters.sobel_v,
    )


_SOBEL_ENHANCERS: dict[
    type[BackendProvider], Callable[[EdgeEnhancementRequest], np.ndarray]
] = {
    NumbaBackendProvider: _enhance_sobel_numba,
    NativeBackendProvider: _enhance_sobel_native,
}


def _enhance_sobel(request: EdgeEnhancementRequest) -> np.ndarray:
    enhancer = _SOBEL_ENHANCERS.get(request.backend_provider)
    if enhancer is None:
        raise _unsupported_edge_backend(request)
    return enhancer(request)


def _enhance_prewitt(request: EdgeEnhancementRequest) -> np.ndarray:
    if request.backend_provider is not NativeBackendProvider:
        raise _unsupported_edge_backend(request)
    return request.direction.compute_gradient_response(
        request.image,
        request.mask,
        filters.prewitt_h,
        filters.prewitt_v,
    )


def _enhance_log(request: EdgeEnhancementRequest) -> np.ndarray:
    if request.backend_provider is not NativeBackendProvider:
        raise _unsupported_edge_backend(request)
    size = int(request.sigma * 4) + 1
    return _native_laplacian_of_gaussian(
        request.image, request.mask, size, request.sigma
    )


def _enhance_canny(request: EdgeEnhancementRequest) -> np.ndarray:
    if request.backend_provider is not NativeBackendProvider:
        raise _unsupported_edge_backend(request)
    low_threshold = request.low_threshold
    high_threshold = request.manual_threshold
    if request.automatic_threshold or request.automatic_low_threshold:
        sobel_image = EdgeDirection.ALL.compute_gradient_response(
            request.image,
            np.ones(request.image.shape, dtype=bool),
            filters.sobel_h,
            filters.sobel_v,
        )
        low, high = sorted_three_class_otsu_thresholds(sobel_image[request.mask])
        if request.automatic_threshold:
            high_threshold = high * request.threshold_adjustment_factor
        if request.automatic_low_threshold:
            low_threshold = low * request.threshold_adjustment_factor
    if high_threshold < low_threshold:
        high_threshold = low_threshold
    return canny(
        request.image,
        sigma=request.sigma,
        low_threshold=low_threshold,
        high_threshold=high_threshold,
        mask=request.mask,
        mode="constant",
        cval=0.0,
    )


def _enhance_roberts(request: EdgeEnhancementRequest) -> np.ndarray:
    if request.backend_provider is not NativeBackendProvider:
        raise _unsupported_edge_backend(request)
    return _native_roberts(request.image, request.mask)


def _enhance_kirsch(request: EdgeEnhancementRequest) -> np.ndarray:
    if request.backend_provider is not NativeBackendProvider:
        raise _unsupported_edge_backend(request)
    return _native_kirsch(request.image)


class EdgeMethod(CellProfilerEnumAttributeMixin, Enum):
    __cellprofiler_attribute_names__ = ("_enhance_fn",)
    _enhance_fn: Callable[[EdgeEnhancementRequest], np.ndarray]

    SOBEL = ("sobel", _enhance_sobel)
    LOG = ("log", _enhance_log)
    PREWITT = ("prewitt", _enhance_prewitt)
    CANNY = ("canny", _enhance_canny)
    ROBERTS = ("roberts", _enhance_roberts)
    KIRSCH = ("kirsch", _enhance_kirsch)

    @property
    def default_backend_provider(self) -> type[BackendProvider]:
        if self is EdgeMethod.SOBEL:
            return NumbaBackendProvider
        return NativeBackendProvider

    def enhance(self, request: EdgeEnhancementRequest) -> np.ndarray:
        """Return edge-enhanced pixels for this method."""
        return self._enhance_fn(request)


class EdgeDirection(CellProfilerEnumAttributeMixin, Enum):
    __cellprofiler_attribute_names__ = (
        "_includes_horizontal_response",
        "_includes_vertical_response",
    )

    ALL = ("all", True, True)
    HORIZONTAL = ("horizontal", True, False)
    VERTICAL = ("vertical", False, True)

    @property
    def includes_horizontal_response(self) -> bool:
        return self._includes_horizontal_response

    @property
    def includes_vertical_response(self) -> bool:
        return self._includes_vertical_response

    def compute_gradient_response(
        self,
        image: np.ndarray,
        mask: np.ndarray | None,
        horizontal_filter,
        vertical_filter,
    ) -> np.ndarray:
        if not self.includes_vertical_response:
            return np.abs(horizontal_filter(image, mask=mask))
        if not self.includes_horizontal_response:
            return np.abs(vertical_filter(image, mask=mask))
        horizontal = np.abs(horizontal_filter(image, mask=mask))
        vertical = np.abs(vertical_filter(image, mask=mask))
        return np.sqrt(horizontal**2 + vertical**2)


@dataclass(frozen=True, slots=True, kw_only=True)
class EdgeEnhancementRequest(ImageMaskFieldsMixin):
    backend_provider: type[BackendProvider]
    method: EdgeMethod
    direction: EdgeDirection
    automatic_threshold: bool
    automatic_low_threshold: bool
    sigma: float
    low_threshold: float
    manual_threshold: float
    threshold_adjustment_factor: float

    @classmethod
    def build(
        cls,
        *,
        image: np.ndarray,
        mask: np.ndarray,
        method: EdgeMethod,
        direction: EdgeDirection,
        backend_provider: BackendProviderInput = DEFAULT_CELLPROFILER_BACKEND_SELECTION,
        automatic_threshold: bool,
        automatic_low_threshold: bool,
        sigma: float,
        low_threshold: float,
        manual_threshold: float,
        threshold_adjustment_factor: float,
    ) -> EdgeEnhancementRequest:
        resolved_provider = CellProfilerBackendSelection.from_input(
            backend_provider
        ).provider_or(method.default_backend_provider)
        return cls(
            image=image,
            mask=mask,
            backend_provider=resolved_provider,
            method=method,
            direction=direction,
            automatic_threshold=automatic_threshold,
            automatic_low_threshold=automatic_low_threshold,
            sigma=sigma,
            low_threshold=low_threshold,
            manual_threshold=manual_threshold,
            threshold_adjustment_factor=threshold_adjustment_factor,
        )


class EnhanceEdgesModule(
    StandardImageInputOutputSettingsMixin,
    CellProfilerModule,
    PersistentNumbaKernelPreparation,
):
    module_name = "EnhanceEdges"
    function_name = "enhance_edges"
    setting_bindings: ClassVar[tuple[SettingToKeywordBinding, ...]] = (
        StandardImageInputOutputSettingsMixin.input_image_binding,
        StandardImageInputOutputSettingsMixin.output_image_binding,
        SettingToKeywordBinding(
            "Automatically calculate the threshold?", "automatic_threshold"
        ),
        SettingToKeywordBinding("Absolute threshold", "manual_threshold"),
        SettingToKeywordBinding(
            "Threshold adjustment factor", "threshold_adjustment_factor"
        ),
        SettingToKeywordBinding("Select an edge-finding method", "method"),
        SettingToKeywordBinding("Select edge direction to enhance", "direction"),
        SettingToKeywordBinding(
            "Calculate Gaussian's sigma automatically?", "automatic_gaussian"
        ),
        SettingToKeywordBinding("Gaussian's sigma value", "sigma"),
        SettingToKeywordBinding(
            "Calculate value for low threshold automatically?",
            "automatic_low_threshold",
        ),
        SettingToKeywordBinding("Low threshold value", "low_threshold"),
    )

    @classmethod
    def prepare_registered_family(cls) -> None:
        """Compile persistent Numba edge kernels for Sobel and automatic Canny."""
        image = np.zeros((8, 8), dtype=np.float32)
        mask = np.ones(image.shape, dtype=np.bool_)
        for direction in EdgeDirection:
            _sobel_numba_kernel(
                image,
                mask,
                direction.includes_horizontal_response,
                direction.includes_vertical_response,
            )
        sorted_three_class_otsu_thresholds(np.linspace(0.0, 1.0, 32, dtype=np.float32))


@numpy_decorator(contract=Pure2DContract)
def enhance_edges(
    image: ImagePayload,
    method: EdgeMethod = EdgeMethod.SOBEL,
    direction: EdgeDirection = EdgeDirection.ALL,
    edge_backend_provider: BackendProviderInput = DEFAULT_CELLPROFILER_BACKEND_SELECTION,
    automatic_threshold: bool = True,
    automatic_gaussian: bool = True,
    sigma: float = 10.0,
    manual_threshold: float = 0.2,
    threshold_adjustment_factor: float = 1.0,
    automatic_low_threshold: bool = True,
    low_threshold: float = 0.1,
) -> np.ndarray:
    """Enhance edges using CellProfiler-compatible edge detection semantics."""
    if not 0 <= low_threshold <= 1:
        warnings.warn(
            f"low_threshold value of {low_threshold} is outside of the [0-1] range.",
            stacklevel=2,
        )
    pixel_data = np.asarray(image.data, dtype=np.float32)
    payload_mask = image.mask
    operation_mask = (
        np.ones(pixel_data.shape[:2], dtype=bool)
        if payload_mask is None
        else CellProfilerPlaneGeometry.from_image_plane(image).binary_mask(
            np.asarray(payload_mask)
        )
    )
    request = EdgeEnhancementRequest.build(
        image=pixel_data,
        mask=operation_mask,
        method=method,
        direction=direction,
        backend_provider=edge_backend_provider,
        automatic_threshold=automatic_threshold,
        automatic_low_threshold=automatic_low_threshold,
        sigma=(
            sigma
            if not automatic_gaussian
            else 1.0 if method is EdgeMethod.CANNY else 2.0
        ),
        low_threshold=low_threshold,
        manual_threshold=manual_threshold,
        threshold_adjustment_factor=threshold_adjustment_factor,
    )
    output = request.method.enhance(request).astype(np.float32)
    return image.with_pixels(
        output,
        mask=operation_mask if payload_mask is not None else None,
        metadata=image.metadata.without_unit_interval_intensity_scale(),
    )


__all__ = public_names_from_objects(
    EdgeDirection,
    EdgeEnhancementRequest,
    EdgeMethod,
    enhance_edges,
)
