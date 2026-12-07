"""CellProfiler-compatible edge enhancement backend semantics."""

from __future__ import annotations
from openhcs.interop.cellprofiler.settings_binder import SettingToKeywordBinding
from openhcs.interop.cellprofiler.module_declarations import (
    CellProfilerModule,
)
from openhcs.core.artifacts.kinds import ImageArtifactType
from openhcs.interop.cellprofiler.module_declarations import ValidatedHighConfidenceModule


class EnhanceEdgesModule(ValidatedHighConfidenceModule, CellProfilerModule):
    module_name = "EnhanceEdges"
    function_name = "enhance_edges"
    input_image_setting = "Select the input image"
    output_image_setting = "Name the output image"
    setting_bindings: ClassVar[tuple[SettingToKeywordBinding, ...]] = (
        SettingToKeywordBinding.input(input_image_setting, ImageArtifactType),
        SettingToKeywordBinding.output(output_image_setting, ImageArtifactType),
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


from abc import abstractmethod
from openhcs.core.callable.processing_preparation import PersistentNumbaKernelPreparation
from dataclasses import dataclass, replace
from enum import Enum
from typing import ClassVar
import warnings
import numpy as np
from metaclass_registry import AutoRegisterMeta
from openhcs.utils.numba_runtime import njit
from openhcs.processing.backends.cellprofiler.thresholding_family.thresholding_threshold_numba_otsu_weighted import (
    running_variance_numba,
)
from openhcs.core.memory.decorators import numpy as numpy_decorator
from python_introspect import public_names_from_objects
from openhcs.core.payload.runtime_array_values import RuntimeArrayData
from openhcs.processing.backends.cellprofiler.shared._backend import (
    BackendProvider,
    BackendProviderInput,
    CellProfilerBackendSelection,
    DEFAULT_CELLPROFILER_BACKEND_SELECTION,
    NativeBackendProvider,
    NumbaBackendProvider,
)
from openhcs.processing.backends.cellprofiler.image_processing.image_geometry import (
    CellProfilerPlaneGeometry,
)
from openhcs.processing.backends.cellprofiler.shared.enum_attributes import CellProfilerEnumAttributeMixin
from openhcs.core.callable.processing_contracts import (
    Pure2DContract,
)
from openhcs.core.payload.runtime_image_values import ImagePayload


class EdgeMethod(Enum):
    SOBEL = "sobel"
    LOG = "log"
    PREWITT = "prewitt"
    CANNY = "canny"
    ROBERTS = "roberts"
    KIRSCH = "kirsch"

    @property
    def default_backend_provider(self) -> type[BackendProvider]:
        if self is EdgeMethod.SOBEL:
            return NumbaBackendProvider
        return NativeBackendProvider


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


@dataclass(frozen=True, slots=True)
class EdgeEnhancementStrategyKey:
    backend_provider: type[BackendProvider]
    method: EdgeMethod
    direction: EdgeDirection

    @property
    def label(self) -> str:
        return (
            f"{self.backend_provider.selection_name}:{self.method.value}:{self.direction.value}"
        )


@dataclass(frozen=True, slots=True)
class EdgeEnhancementRequest:
    image: np.ndarray
    mask: np.ndarray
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

    @property
    def strategy_key(self) -> EdgeEnhancementStrategyKey:
        return EdgeEnhancementStrategyKey(
            backend_provider=self.backend_provider, method=self.method, direction=self.direction
        )

    @property
    def fallback_strategy_key(self) -> EdgeEnhancementStrategyKey:
        return EdgeEnhancementStrategyKey(
            backend_provider=self.backend_provider, method=self.method, direction=EdgeDirection.ALL
        )


class RegistryKeySkipIfNoKeyMixin13:
    """Shared __registry_key__, __skip_if_no_key__, strategy_label declarations."""

    __registry_key__ = "strategy_label"
    __skip_if_no_key__ = True
    strategy_label: ClassVar[str | None] = None


class EdgeEnhancementStrategy(
    RegistryKeySkipIfNoKeyMixin13,
    PersistentNumbaKernelPreparation,
    metaclass=AutoRegisterMeta,
):
    """Nominal dispatch point for one backend/method/direction edge algorithm."""

    strategy_key: ClassVar[EdgeEnhancementStrategyKey | None] = None

    @classmethod
    def prepare_registered_family(cls) -> None:
        """Derive kernel preparation from registered edge implementations."""
        for strategy_type in cls.__registry__.values():
            strategy_type().prepare_backend()

    def prepare_backend(self) -> None:
        """Leave preparation empty for implementations without persistent kernels."""

    @classmethod
    def for_request(cls, request: EdgeEnhancementRequest) -> EdgeEnhancementStrategy:
        strategy_type = cls.__registry__.get(request.strategy_key.label)
        if strategy_type is None:
            strategy_type = cls.__registry__.get(request.fallback_strategy_key.label)
        if strategy_type is None:
            raise NotImplementedError(
                f"No CellProfiler edge enhancement backend is registered for provider {request.backend_provider.selection_name!r}, method {request.method.value!r}, direction {request.direction.value!r}."
            )
        return strategy_type()

    @abstractmethod
    def enhance(self, request: EdgeEnhancementRequest) -> np.ndarray:
        """Return edge-enhanced pixels for this strategy."""


class EdgeEnhancementStrategyLeaf(EdgeEnhancementStrategy):
    """Declarative base for concrete edge enhancement leaves."""

    backend_provider: ClassVar[type[BackendProvider] | None] = None
    method: ClassVar[EdgeMethod | None] = None
    direction: ClassVar[EdgeDirection | None] = None

    def __init_subclass__(cls, **kwargs: object) -> None:
        super().__init_subclass__(**kwargs)
        if cls.backend_provider is None or cls.method is None or cls.direction is None:
            return
        cls.strategy_key = EdgeEnhancementStrategyKey(
            backend_provider=cls.backend_provider, method=cls.method, direction=cls.direction
        )
        cls.strategy_label = cls.strategy_key.label


class NumbaSobelStrategy(EdgeEnhancementStrategyLeaf):
    """Shared Numba Sobel implementation for direction-specific leaves."""

    backend_provider = NumbaBackendProvider
    method = EdgeMethod.SOBEL

    def prepare_backend(self) -> None:
        """Compile the exact dtype and direction contract used by ``enhance``."""
        image = np.zeros((8, 8), dtype=np.float32)
        mask = np.ones(image.shape, dtype=np.bool_)
        _sobel_numba_kernel(
            image,
            mask,
            self.direction.includes_horizontal_response,
            self.direction.includes_vertical_response,
        )

    def enhance(self, request: EdgeEnhancementRequest) -> np.ndarray:
        return _sobel_numba_kernel(
            np.ascontiguousarray(request.image, dtype=np.float32),
            np.ascontiguousarray(request.mask, dtype=np.bool_),
            request.direction.includes_horizontal_response,
            request.direction.includes_vertical_response,
        )


class NumbaSobelAllStrategy(NumbaSobelStrategy):
    direction = EdgeDirection.ALL


class NumbaSobelHorizontalStrategy(NumbaSobelStrategy):
    direction = EdgeDirection.HORIZONTAL


class NumbaSobelVerticalStrategy(NumbaSobelStrategy):
    direction = EdgeDirection.VERTICAL


class NumpySobelAllStrategy(EdgeEnhancementStrategyLeaf):
    backend_provider = NativeBackendProvider
    method = EdgeMethod.SOBEL
    direction = EdgeDirection.ALL

    def enhance(self, request: EdgeEnhancementRequest) -> np.ndarray:
        return _native_directional_edge(request, operator="sobel")


class NumpySobelHorizontalStrategy(EdgeEnhancementStrategyLeaf):
    backend_provider = NativeBackendProvider
    method = EdgeMethod.SOBEL
    direction = EdgeDirection.HORIZONTAL

    def enhance(self, request: EdgeEnhancementRequest) -> np.ndarray:
        return _native_directional_edge(request, operator="sobel")


class NumpySobelVerticalStrategy(EdgeEnhancementStrategyLeaf):
    backend_provider = NativeBackendProvider
    method = EdgeMethod.SOBEL
    direction = EdgeDirection.VERTICAL

    def enhance(self, request: EdgeEnhancementRequest) -> np.ndarray:
        return _native_directional_edge(request, operator="sobel")


class NumpyPrewittAllStrategy(EdgeEnhancementStrategyLeaf):
    backend_provider = NativeBackendProvider
    method = EdgeMethod.PREWITT
    direction = EdgeDirection.ALL

    def enhance(self, request: EdgeEnhancementRequest) -> np.ndarray:
        return _native_directional_edge(request, operator="prewitt")


class NumpyPrewittHorizontalStrategy(EdgeEnhancementStrategyLeaf):
    backend_provider = NativeBackendProvider
    method = EdgeMethod.PREWITT
    direction = EdgeDirection.HORIZONTAL

    def enhance(self, request: EdgeEnhancementRequest) -> np.ndarray:
        return _native_directional_edge(request, operator="prewitt")


class NumpyPrewittVerticalStrategy(EdgeEnhancementStrategyLeaf):
    backend_provider = NativeBackendProvider
    method = EdgeMethod.PREWITT
    direction = EdgeDirection.VERTICAL

    def enhance(self, request: EdgeEnhancementRequest) -> np.ndarray:
        return _native_directional_edge(request, operator="prewitt")


class NumpyLaplacianOfGaussianStrategy(EdgeEnhancementStrategyLeaf):
    backend_provider = NativeBackendProvider
    method = EdgeMethod.LOG
    direction = EdgeDirection.ALL

    def enhance(self, request: EdgeEnhancementRequest) -> np.ndarray:
        size = int(request.sigma * 4) + 1
        return _native_laplacian_of_gaussian(
            request.image, request.mask, size, request.sigma
        )


class NumpyCannyStrategy(EdgeEnhancementStrategyLeaf):
    backend_provider = NativeBackendProvider
    method = EdgeMethod.CANNY
    direction = EdgeDirection.ALL

    def prepare_backend(self) -> None:
        """Warm the float32 prefix-variance kernel used by automatic Canny."""
        _native_otsu3(np.linspace(0.0, 1.0, 32, dtype=np.float32))

    def enhance(self, request: EdgeEnhancementRequest) -> np.ndarray:
        low_threshold = request.low_threshold
        high_threshold = request.manual_threshold
        if request.automatic_threshold or request.automatic_low_threshold:
            sobel_request = replace(
                request,
                mask=np.ones(request.image.shape, dtype=bool),
                method=EdgeMethod.SOBEL,
                direction=EdgeDirection.ALL,
            )
            sobel_image = _native_directional_edge(sobel_request, operator="sobel")
            low, high = _native_otsu3(sobel_image[request.mask])
            if request.automatic_threshold:
                high_threshold = high * request.threshold_adjustment_factor
            if request.automatic_low_threshold:
                low_threshold = low * request.threshold_adjustment_factor
        if high_threshold < low_threshold:
            high_threshold = low_threshold
        from skimage.feature import canny

        return canny(
            request.image,
            sigma=request.sigma,
            low_threshold=low_threshold,
            high_threshold=high_threshold,
            mask=request.mask,
            mode="constant",
            cval=0.0,
        )


class NumpyRobertsStrategy(EdgeEnhancementStrategyLeaf):
    backend_provider = NativeBackendProvider
    method = EdgeMethod.ROBERTS
    direction = EdgeDirection.ALL

    def enhance(self, request: EdgeEnhancementRequest) -> np.ndarray:
        return _native_roberts(request.image, request.mask)


class NumpyKirschStrategy(EdgeEnhancementStrategyLeaf):
    backend_provider = NativeBackendProvider
    method = EdgeMethod.KIRSCH
    direction = EdgeDirection.ALL

    def enhance(self, request: EdgeEnhancementRequest) -> np.ndarray:
        return _native_kirsch(request.image)


def _native_directional_edge(
    request: EdgeEnhancementRequest,
    *,
    operator: str,
) -> np.ndarray:
    from skimage import filters

    if operator == "sobel":
        horizontal_filter = filters.sobel_h
        vertical_filter = filters.sobel_v
    else:
        horizontal_filter = filters.prewitt_h
        vertical_filter = filters.prewitt_v
    return request.direction.compute_gradient_response(
        request.image,
        request.mask,
        horizontal_filter,
        vertical_filter,
    )


def _native_laplacian_of_gaussian(
    image: np.ndarray,
    mask: np.ndarray,
    size: int,
    sigma: float,
) -> np.ndarray:
    from scipy.ndimage import convolve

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


def _native_otsu3(values: np.ndarray, bins: int = 128) -> tuple[float, float]:
    data = np.asarray(values).ravel()
    data = np.sort(data[~np.isnan(data)])
    if data.size == 0:
        return 0.0, 0.0
    variance = running_variance_numba(data)
    reverse_variance = np.flipud(running_variance_numba(np.flipud(data)))
    bins = min(bins, len(data))
    bin_length = len(data) // bins
    thresholds = data[0 : len(data) : bin_length]
    indexes = np.arange(0, len(data), bin_length)
    low_score = variance[::bin_length] * indexes
    high_score = reverse_variance[::bin_length] * (len(data) - indexes)
    cumulative = data.cumsum()
    cumulative_squared = (data**2).cumsum()
    first, second = np.mgrid[0 : len(low_score), 0 : len(high_score)] * bin_length
    width = (second - first).astype(float)
    with np.errstate(divide="ignore", invalid="ignore"):
        mean = (cumulative[second] - cumulative[first]) / width
        mean_squared = (cumulative_squared[second] - cumulative_squared[first]) / width
    middle_score = width * (mean_squared - mean**2)
    middle_score[first >= second] = np.inf
    score = (
        low_score[first * bins // len(data)]
        + middle_score
        + high_score[second * bins // len(data)]
    )
    best = np.argwhere(score == np.min(score))[0]
    return float(thresholds[best[0]]), float(thresholds[best[1]])


def _native_roberts(image: np.ndarray, mask: np.ndarray) -> np.ndarray:
    from scipy.ndimage import binary_erosion, generate_binary_structure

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
    from scipy.ndimage import convolve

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
    output = (
        EdgeEnhancementStrategy.for_request(request).enhance(request).astype(np.float32)
    )
    return image.with_pixels(output,
        mask=operation_mask if payload_mask is not None else None,
        metadata=image.metadata.without_unit_interval_intensity_scale(),)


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


__all__ = public_names_from_objects(
    EdgeDirection,
    EdgeEnhancementRequest,
    EdgeEnhancementStrategy,
    EdgeEnhancementStrategyKey,
    EdgeMethod,
    enhance_edges,
)
