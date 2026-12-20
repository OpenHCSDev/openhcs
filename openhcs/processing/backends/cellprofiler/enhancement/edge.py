"""CellProfiler-compatible edge enhancement backend semantics."""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass
from enum import Enum
from typing import ClassVar
import warnings

import numpy as np
from arraypipe.payload.image_uint8_conversion import PersistentNumbaKernelPreparation
from arraypipe.array_callable.processing_contracts import Pure2DContract
from arraypipe.memory.decorators import processing_prepare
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
from scipy.ndimage import binary_erosion, convolve, generate_binary_structure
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
from arraypipe.payload.numba_runtime import njit


def _native_laplacian_of_gaussian(
    image: np.ndarray,
    mask: np.ndarray,
    size: int,
    sigma: float,
) -> np.ndarray:
    half_size = size // 2
    row, column = np.mgrid[
        -half_size : half_size + 1,
        -half_size : half_size + 1,
    ].astype(float) / float(sigma)
    distance = (row**2 + column**2) / 2
    gaussian = np.exp(-distance)
    gaussian /= np.sum(gaussian)
    kernel = (distance - 1) * gaussian
    kernel -= np.mean(kernel)
    masked_image = image.copy()
    masked_image[~mask] = 0
    output = convolve(masked_image, kernel, mode="constant", cval=0)
    correction = convolve((~mask).astype(float), kernel, mode="constant", cval=1)
    output += correction * image
    output[~mask] = image[~mask]
    return output

def _native_roberts(image: np.ndarray, mask: np.ndarray) -> np.ndarray:
    result = np.zeros(image.shape)
    valid = binary_erosion(mask, generate_binary_structure(2, 2), border_value=0)
    center = image[valid]
    lower_right = image[1:, 1:][valid[:-1, :-1]]
    upper_right = image[:-1, 1:][valid[1:, :-1]]
    diagonal = center - upper_right
    anti_diagonal = center - lower_right
    result[valid] = np.sqrt(diagonal**2 + anti_diagonal**2)
    return result

def _native_kirsch(image: np.ndarray) -> np.ndarray:
    compass = [5, -3, -3, -3, -3, -3, 5, 5]
    result = np.zeros(image.shape)
    kernel = np.zeros((3, 3), dtype=image.dtype)
    indexes = np.array([[0, 1, 2], [7, -1, 3], [6, 5, 4]])
    perimeter = indexes >= 0
    for _ in range(8):
        kernel[perimeter] = np.asarray(compass)[indexes[perimeter]]
        result = np.maximum(result, convolve(image, kernel))
        compass = compass[-1:] + compass[:-1]
    return result

@njit(cache=True)
def _sobel_numba_kernel(
    image: np.ndarray,
    mask: np.ndarray,
    include_horizontal: bool,
    include_vertical: bool,
) -> np.ndarray:
    height, width = image.shape
    output = np.zeros((height, width), dtype=np.float32)
    if height < 3 or width < 3:
        return output
    for row in range(1, height - 1):
        for col in range(1, width - 1):
            if not _full_sobel_neighborhood_is_valid(mask, row, col):
                continue
            horizontal = abs(
                (
                    image[row - 1, col - 1]
                    + 2.0 * image[row - 1, col]
                    + image[row - 1, col + 1]
                    - image[row + 1, col - 1]
                    - 2.0 * image[row + 1, col]
                    - image[row + 1, col + 1]
                )
                * 0.25
            )
            vertical = abs(
                (
                    image[row - 1, col - 1]
                    + 2.0 * image[row, col - 1]
                    + image[row + 1, col - 1]
                    - image[row - 1, col + 1]
                    - 2.0 * image[row, col + 1]
                    - image[row + 1, col + 1]
                )
                * 0.25
            )
            if include_horizontal and include_vertical:
                output[row, col] = np.sqrt(
                    horizontal * horizontal + vertical * vertical
                )
            elif include_horizontal:
                output[row, col] = horizontal
            elif include_vertical:
                output[row, col] = vertical
    return output

@njit(cache=True)
def _full_sobel_neighborhood_is_valid(mask: np.ndarray, row: int, col: int) -> bool:
    for mask_row in range(row - 1, row + 2):
        for mask_col in range(col - 1, col + 2):
            if not mask[mask_row, mask_col]:
                return False
    return True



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

    def _unsupported_backend(self) -> NotImplementedError:
        return NotImplementedError(
            f"No CellProfiler edge enhancement backend is registered for provider "
            f"{self.backend_provider.selection_name!r}, method {self.method.value!r}, "
            f"direction {self.direction.value!r}."
        )

    def enhance_sobel_numba(self) -> np.ndarray:
        return _sobel_numba_kernel(
            np.ascontiguousarray(self.image, dtype=np.float32),
            np.ascontiguousarray(self.mask, dtype=np.bool_),
            self.direction.includes_horizontal_response,
            self.direction.includes_vertical_response,
        )

    def enhance_sobel_native(self) -> np.ndarray:
        return self.direction.compute_gradient_response(
            self.image,
            self.mask,
            filters.sobel_h,
            filters.sobel_v,
        )

    def enhance_sobel(self) -> np.ndarray:
        enhancer = _SOBEL_ENHANCERS.get(self.backend_provider)
        if enhancer is None:
            raise self._unsupported_backend()
        return enhancer(self)

    def enhance_prewitt(self) -> np.ndarray:
        if self.backend_provider is not NativeBackendProvider:
            raise self._unsupported_backend()
        return self.direction.compute_gradient_response(
            self.image,
            self.mask,
            filters.prewitt_h,
            filters.prewitt_v,
        )

    def enhance_log(self) -> np.ndarray:
        if self.backend_provider is not NativeBackendProvider:
            raise self._unsupported_backend()
        size = int(self.sigma * 4) + 1
        return _native_laplacian_of_gaussian(
            self.image, self.mask, size, self.sigma
        )

    def enhance_canny(self) -> np.ndarray:
        if self.backend_provider is not NativeBackendProvider:
            raise self._unsupported_backend()
        low_threshold = self.low_threshold
        high_threshold = self.manual_threshold
        if self.automatic_threshold or self.automatic_low_threshold:
            sobel_image = EdgeDirection.ALL.compute_gradient_response(
                self.image,
                np.ones(self.image.shape, dtype=bool),
                filters.sobel_h,
                filters.sobel_v,
            )
            low, high = sorted_three_class_otsu_thresholds(sobel_image[self.mask])
            if self.automatic_threshold:
                high_threshold = high * self.threshold_adjustment_factor
            if self.automatic_low_threshold:
                low_threshold = low * self.threshold_adjustment_factor
        if high_threshold < low_threshold:
            high_threshold = low_threshold
        return canny(
            self.image,
            sigma=self.sigma,
            low_threshold=low_threshold,
            high_threshold=high_threshold,
            mask=self.mask,
            mode="constant",
            cval=0.0,
        )

    def enhance_roberts(self) -> np.ndarray:
        if self.backend_provider is not NativeBackendProvider:
            raise self._unsupported_backend()
        return _native_roberts(self.image, self.mask)

    def enhance_kirsch(self) -> np.ndarray:
        if self.backend_provider is not NativeBackendProvider:
            raise self._unsupported_backend()
        return _native_kirsch(self.image)


_SOBEL_ENHANCERS: dict[
    type[BackendProvider], Callable[[EdgeEnhancementRequest], np.ndarray]
] = {
    NumbaBackendProvider: EdgeEnhancementRequest.enhance_sobel_numba,
    NativeBackendProvider: EdgeEnhancementRequest.enhance_sobel_native,
}


class EdgeMethod(CellProfilerEnumAttributeMixin, Enum):
    __cellprofiler_attribute_names__ = ("_enhance_fn",)
    _enhance_fn: Callable[[EdgeEnhancementRequest], np.ndarray]

    SOBEL = ("sobel", EdgeEnhancementRequest.enhance_sobel)
    LOG = ("log", EdgeEnhancementRequest.enhance_log)
    PREWITT = ("prewitt", EdgeEnhancementRequest.enhance_prewitt)
    CANNY = ("canny", EdgeEnhancementRequest.enhance_canny)
    ROBERTS = ("roberts", EdgeEnhancementRequest.enhance_roberts)
    KIRSCH = ("kirsch", EdgeEnhancementRequest.enhance_kirsch)

    @property
    def default_backend_provider(self) -> type[BackendProvider]:
        if self is EdgeMethod.SOBEL:
            return NumbaBackendProvider
        return NativeBackendProvider

    def enhance(self, request: EdgeEnhancementRequest) -> np.ndarray:
        """Return edge-enhanced pixels for this method."""
        return self._enhance_fn(request)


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


@processing_prepare(enhance_edges)
def prepare_enhance_edges() -> None:
    """Warm Sobel and automatic Canny Numba kernels before timed execution."""
    EnhanceEdgesModule.prepare_registered_family()
