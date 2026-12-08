"""Shared CellProfiler mask-normalized smoothing primitives."""

from __future__ import annotations
from collections.abc import Callable, Mapping
from typing import Any
from openhcs.core.payload.aligned_image_payload import FullStackExecution
from openhcs.core.callable.callable_contract import runtime_image_execution_mode
from openhcs.core.payload.runtime_array_values import RuntimeArrayData
from openhcs.interop.cellprofiler.settings_binder import (
    SettingToKeywordBinding,
    parse_cellprofiler_float,
    parse_cellprofiler_int,
)
from openhcs.interop.cellprofiler.module_declarations import (
    CellProfilerModule,
)
from openhcs.core.artifacts.kinds import ImageArtifactType
from openhcs.interop.cellprofiler.module_declarations import ValidatedHighConfidenceModule
from openhcs.processing.backends.cellprofiler.enhancement.edge import RegistryKeySkipIfNoKeyMixin13


class ReducenoiseModule(ValidatedHighConfidenceModule, CellProfilerModule):
    module_name = "Reducenoise"
    aliases = ("ReduceNoise",)
    function_name = "reducenoise"
    input_image_setting = "Select the input image"
    output_image_setting = "Name the output image"
    setting_bindings = (
        SettingToKeywordBinding.input(input_image_setting, ImageArtifactType),
        SettingToKeywordBinding.output(output_image_setting, ImageArtifactType),
        SettingToKeywordBinding("Size", "patch_size", parse_cellprofiler_int),
        SettingToKeywordBinding("Distance", "patch_distance", parse_cellprofiler_int),
        SettingToKeywordBinding(
            "Cut-off distance", "cutoff_distance", parse_cellprofiler_float
        ),
    )


class SmoothModule(ValidatedHighConfidenceModule, CellProfilerModule):
    module_name = "Smooth"
    function_name = "smooth"
    input_image_setting = "Select the input image"
    output_image_setting = "Name the output image"
    setting_bindings = (
        SettingToKeywordBinding.input(input_image_setting, ImageArtifactType),
        SettingToKeywordBinding.output(output_image_setting, ImageArtifactType),
        SettingToKeywordBinding("Select smoothing method", "smoothing_method"),
        SettingToKeywordBinding(
            "Calculate artifact diameter automatically?", "auto_object_size"
        ),
        SettingToKeywordBinding("Typical artifact diameter", "object_size"),
        SettingToKeywordBinding(
            "Edge intensity difference", "edge_intensity_difference"
        ),
        SettingToKeywordBinding("Clip intensities to 0 and 1?", "clip_polynomial"),
    )


from abc import ABC, abstractmethod
from dataclasses import dataclass
from enum import Enum
from typing import ClassVar
import numpy as np
from metaclass_registry import AutoRegisterMeta
from openhcs.utils.numba_runtime import njit
from openhcs.core.callable.callable_contract import processing_prepare
from openhcs.core.memory.decorators import numpy as numpy_decorator
from openhcs.core.callable.runtime_batch_contracts import (
    RuntimePure2DSliceBatchRequest,
    pure_2d_batch_executor,
)
from python_introspect import public_names_from_objects
from metaclass_registry.strategies import EnumKeyedStrategyMixin
from openhcs.processing.backends.cellprofiler.shared._backend import (
    BackendProvider,
    BackendProviderInput,
    CellProfilerBackendSelection,
    DEFAULT_CELLPROFILER_BACKEND_SELECTION,
    NativeBackendProvider,
    NumbaBackendProvider,
    OpencvBackendProvider,
)
from openhcs.core.callable.processing_contracts import (
    FlexibleContract,
    Pure2DContract,
)
from openhcs.core.payload.runtime_image_values import ImagePayload, ImagePayloadMetadata
from openhcs.processing.backends.cellprofiler.shared._backend import MethodKeyedStrategy


class SmoothingMethod(Enum):
    """CellProfiler Smooth method names."""

    FIT_POLYNOMIAL = "fit_polynomial"
    GAUSSIAN_FILTER = "gaussian_filter"
    MEDIAN_FILTER = "median_filter"
    SMOOTH_KEEPING_EDGES = "smooth_keeping_edges"
    CIRCULAR_AVERAGE_FILTER = "circular_average_filter"
    SMOOTH_TO_AVERAGE = "smooth_to_average"


@dataclass(frozen=True, slots=True)
class SmoothingStrategyKey:
    """Provider/method key for CellProfiler Smooth strategy registration."""

    backend_provider: type[BackendProvider]
    method: SmoothingMethod

    @property
    def label(self) -> str:
        return f"{self.backend_provider.selection_name}:{self.method.value}"


@dataclass(frozen=True, slots=True)
class SmoothingRequest:
    """Resolved CellProfiler Smooth execution request."""

    pixel_data: np.ndarray
    mask: np.ndarray | None
    backend_provider: type[BackendProvider]
    method: SmoothingMethod
    object_size: float
    sigma: float
    edge_intensity_difference: float
    clip_polynomial: bool

    @property
    def strategy_key(self) -> SmoothingStrategyKey:
        return SmoothingStrategyKey(self.backend_provider, self.method)


@dataclass(frozen=True, slots=True)
class SmoothingBackendSelectionRequest:
    """CellProfiler Smooth settings needed to select an equivalent backend."""

    method: SmoothingMethod
    auto_object_size: bool
    object_size: float
    image_shape: tuple[int, int]

    @property
    def effective_object_size(self) -> float:
        if not self.auto_object_size:
            return self.object_size
        calculated_size = max(1.0, float(np.mean(self.image_shape)) / 40.0)
        return min(30.0, calculated_size)

    @property
    def sigma(self) -> float:
        return self.effective_object_size / 2.35


class SmoothingBackendProviderPolicy(
    MethodKeyedStrategy, EnumKeyedStrategyMixin[SmoothingMethod], ABC, metaclass=AutoRegisterMeta
):
    """Nominal SSOT for CellProfiler Smooth default backend semantics."""

    method: ClassVar[SmoothingMethod]

    @classmethod
    def resolve(
        cls,
        method: SmoothingMethod,
        backend_provider: BackendProviderInput,
        selection_request: SmoothingBackendSelectionRequest | None = None,
    ) -> type[BackendProvider]:
        selection = CellProfilerBackendSelection.from_input(backend_provider)
        return selection.provider_or(
            cls.for_enum_member(method).default_provider(selection_request)
        )

    @abstractmethod
    def default_provider(
        self, selection_request: SmoothingBackendSelectionRequest | None
    ) -> type[BackendProvider]:
        """Return CP-compatible default provider for this Smooth method."""


class NativeSmoothingBackendProviderPolicy(SmoothingBackendProviderPolicy):
    """Smooth methods whose CP reference implementation is the native Python path."""

    def default_provider(
        self, selection_request: SmoothingBackendSelectionRequest | None
    ) -> type[BackendProvider]:
        del selection_request
        return NativeBackendProvider


class GaussianSmoothingBackendProviderPolicy(SmoothingBackendProviderPolicy):
    """Gaussian Smooth backend selection by numerical equivalence class."""

    method = SmoothingMethod.GAUSSIAN_FILTER
    opencv_equivalent_min_sigma: ClassVar[float] = 4.0

    def default_provider(
        self, selection_request: SmoothingBackendSelectionRequest | None
    ) -> type[BackendProvider]:
        if (
            selection_request is not None
            and selection_request.sigma >= self.opencv_equivalent_min_sigma
        ):
            return OpencvBackendProvider
        return NativeBackendProvider


class MedianSmoothingBackendProviderPolicy(NativeSmoothingBackendProviderPolicy):
    method = SmoothingMethod.MEDIAN_FILTER


class EdgePreservingSmoothingBackendProviderPolicy(
    NativeSmoothingBackendProviderPolicy
):
    method = SmoothingMethod.SMOOTH_KEEPING_EDGES


class PolynomialSmoothingBackendProviderPolicy(NativeSmoothingBackendProviderPolicy):
    method = SmoothingMethod.FIT_POLYNOMIAL


class CircularAverageSmoothingBackendProviderPolicy(
    NativeSmoothingBackendProviderPolicy
):
    method = SmoothingMethod.CIRCULAR_AVERAGE_FILTER


class SmoothToAverageBackendProviderPolicy(NativeSmoothingBackendProviderPolicy):
    method = SmoothingMethod.SMOOTH_TO_AVERAGE


class SmoothingStrategy(RegistryKeySkipIfNoKeyMixin13, ABC, metaclass=AutoRegisterMeta):
    """Nominal dispatch for CellProfiler smoothing algorithms."""

    strategy_key: ClassVar[SmoothingStrategyKey | None] = None

    @classmethod
    def for_request(cls, request: SmoothingRequest) -> SmoothingStrategy:
        return cls.for_key(request.strategy_key)

    @classmethod
    def for_key(cls, strategy_key: SmoothingStrategyKey) -> SmoothingStrategy:
        strategy_type = cls.__registry__.get(strategy_key.label)
        if strategy_type is None:
            raise NotImplementedError(
                f"No CellProfiler smoothing backend is registered for provider {strategy_key.backend_provider.selection_name!r} and method {strategy_key.method.value!r}."
            )
        return strategy_type()

    @property
    def supports_stack_batch(self) -> bool:
        return False

    def smooth_stack(
        self, pixel_stack: np.ndarray, mask_stack: np.ndarray | None, sigma: float
    ) -> np.ndarray:
        raise NotImplementedError(
            f"{type(self).__name__} does not declare stack-batch smoothing support."
        )

    @abstractmethod
    def smooth(self, request: SmoothingRequest) -> np.ndarray:
        """Return smoothed pixels for this strategy."""

    def answer_supports_stack_batch(self, request: RuntimePure2DSliceBatchRequest, slices_2d, pixel_stack, selection_request) -> list[Any]:
        """Answer supports_stack_batch branch on openhcs.processing.backends.cellprofiler.image_processing.smoothing.SmoothingStrategy."""
        return request.execute_each()


class SmoothingStrategyLeaf(SmoothingStrategy):
    """Declarative base for concrete smoothing leaves."""

    backend_provider: ClassVar[type[BackendProvider] | None] = None
    method: ClassVar[SmoothingMethod | None] = None

    def __init_subclass__(cls, **kwargs: object) -> None:
        super().__init_subclass__(**kwargs)
        if cls.backend_provider is None or cls.method is None:
            return
        cls.strategy_key = SmoothingStrategyKey(cls.backend_provider, cls.method)
        cls.strategy_label = cls.strategy_key.label


@dataclass(frozen=True, slots=True)
class GaussianKernel1D:
    """One-dimensional constant-boundary Gaussian kernel authority."""

    sigma: float

    @property
    def array(self) -> np.ndarray:
        sigma = float(self.sigma)
        if sigma <= 0:
            return np.ones((1,), dtype=np.float64)
        radius = max(1, int(round(4.0 * sigma)))
        coordinates = np.arange(-radius, radius + 1, dtype=np.float64)
        kernel = np.exp(-0.5 * (coordinates / sigma) ** 2)
        kernel /= np.sum(kernel)
        return kernel.astype(np.float64, copy=False)


@dataclass(frozen=True, slots=True)
class MaskedFilterRequest(ABC):
    """Shared pixel/mask state for mask-normalized filtering."""

    pixels: np.ndarray
    mask: np.ndarray | None

    @property
    def resolved_mask(self) -> np.ndarray:
        if self.mask is None:
            return np.ones(self.pixels.shape, dtype=bool)
        return np.asarray(self.mask, dtype=bool)


@dataclass(frozen=True, slots=True)
class MaskedLinearFilterRequest(MaskedFilterRequest):
    """Mask-normalized linear filtering request."""

    operation: Callable[[np.ndarray], np.ndarray]

    def apply(self) -> np.ndarray:
        mask = self.resolved_mask
        masked_image = np.zeros(self.pixels.shape, dtype=self.pixels.dtype)
        masked_image[mask] = self.pixels[mask]
        weights = self.operation(mask.astype(float))
        filtered = self.operation(masked_image)
        return filtered / (weights + np.finfo(float).eps)


class MaskStackPresence(ABC):
    """Presence family for mask_stack in OpenCVMaskedGaussianFilterRequest.apply_stack."""

    def for_mask_stack_apply_stack(self, index):
        """Apply mask_stack presence in OpenCVMaskedGaussianFilterRequest.apply_stack."""
        pass

    @classmethod
    def from_optional(cls, value: np.ndarray | None) -> MaskStackPresence:
        return AbsentMaskStackPresence() if value is None else HeldMaskStackPresence(value)


@dataclass(frozen=True)
class AbsentMaskStackPresence(MaskStackPresence):
    """Absent `MaskStackPresence` carrying no value."""


@dataclass(frozen=True)
class HeldMaskStackPresence(MaskStackPresence):
    """Held `MaskStackPresence` carrying its present value."""

    value: np.ndarray

    def for_mask_stack_apply_stack(self, index):
        return self.value[index]


@dataclass(frozen=True, slots=True)
class OpenCVMaskedGaussianFilterRequest(MaskedFilterRequest):
    """OpenCV implementation of mask-normalized Gaussian smoothing."""

    sigma: float

    @property
    def image_array(self) -> np.ndarray:
        return np.ascontiguousarray(self.pixels, dtype=np.float32)

    @property
    def mask_array(self) -> np.ndarray:
        image_array = self.image_array
        if self.mask is None:
            return np.ones(image_array.shape, dtype=np.float32)
        mask_bool = np.asarray(self.mask, dtype=bool)
        if mask_bool.shape != image_array.shape:
            raise ValueError(
                f"Smoothing mask must match image shape; got {mask_bool.shape!r} for image {image_array.shape!r}."
            )
        return np.ascontiguousarray(mask_bool.astype(np.float32))

    def apply(self) -> np.ndarray:
        import cv2

        image_array = self.image_array
        mask_array = None if self.mask is None else self.mask_array
        kernel = GaussianKernel1D(self.sigma).array.astype(np.float32, copy=False)
        if mask_array is None:
            filtered = cv2.sepFilter2D(
                image_array, cv2.CV_32F, kernel, kernel, borderType=cv2.BORDER_CONSTANT
            )
            return self._normalize_full_support(filtered, kernel)
        masked_image = np.zeros(image_array.shape, dtype=np.float32)
        np.copyto(masked_image, image_array, where=mask_array.astype(bool, copy=False))
        filtered = cv2.sepFilter2D(
            masked_image, cv2.CV_32F, kernel, kernel, borderType=cv2.BORDER_CONSTANT
        )
        weights = cv2.sepFilter2D(
            mask_array, cv2.CV_32F, kernel, kernel, borderType=cv2.BORDER_CONSTANT
        )
        return filtered / (weights + np.finfo(np.float32).eps)

    def _normalize_full_support(
        self, filtered: np.ndarray, kernel: np.ndarray
    ) -> np.ndarray:
        import cv2

        width = filtered.shape[1]
        radius = kernel.size // 2
        # Full-support interior columns repeat. Filter only the two boundaries
        # and one interior column, retaining OpenCV's constant-border weights.
        shape = (filtered.shape[0], min(width, kernel.size), *filtered.shape[2:])
        weights = cv2.sepFilter2D(
            np.ones(shape, dtype=np.float32),
            cv2.CV_32F,
            kernel,
            kernel,
            borderType=cv2.BORDER_CONSTANT,
        )
        weights += np.finfo(np.float32).eps
        if width <= kernel.size:
            np.divide(filtered, weights, out=filtered)
        else:
            np.divide(filtered[:, :radius], weights[:, :radius], out=filtered[:, :radius])
            np.divide(
                filtered[:, radius : width - radius],
                weights[:, radius : radius + 1],
                out=filtered[:, radius : width - radius],
            )
            if radius:
                np.divide(
                    filtered[:, width - radius :],
                    weights[:, radius + 1 :],
                    out=filtered[:, width - radius :],
                )
        return filtered

    @classmethod
    def apply_stack(
        cls, pixel_stack: np.ndarray, mask_stack: MaskStackPresence, sigma: float
    ) -> np.ndarray:
        return np.stack(
            [
                cls(
                    pixel_stack[index],
                    mask_stack.for_mask_stack_apply_stack(index),
                    sigma,
                ).apply()
                for index in range(pixel_stack.shape[0])
            ],
            axis=0,
        )


class NumbaGaussianSmoothingStrategy(SmoothingStrategyLeaf):
    backend_provider = NumbaBackendProvider
    method = SmoothingMethod.GAUSSIAN_FILTER

    def smooth(self, request: SmoothingRequest) -> np.ndarray:
        return _gaussian_filter_numba(request.pixel_data, MaskPresence13.from_optional(request.mask), request.sigma)


class NumpyGaussianSmoothingStrategy(SmoothingStrategyLeaf):
    backend_provider = NativeBackendProvider
    method = SmoothingMethod.GAUSSIAN_FILTER

    @property
    def supports_stack_batch(self) -> bool:
        return True

    def smooth(self, request: SmoothingRequest) -> np.ndarray:
        from scipy.ndimage import gaussian_filter

        return MaskedLinearFilterRequest(
            pixels=request.pixel_data,
            mask=request.mask,
            operation=lambda image: gaussian_filter(
                image, request.sigma, mode="constant", cval=0
            ),
        ).apply()

    def smooth_stack(
        self, pixel_stack: np.ndarray, mask_stack: np.ndarray | None, sigma: float
    ) -> np.ndarray:
        from scipy.ndimage import gaussian_filter

        return MaskedLinearFilterRequest(
            pixels=pixel_stack,
            mask=mask_stack,
            operation=lambda image: gaussian_filter(
                image, (0.0, sigma, sigma), mode="constant", cval=0
            ),
        ).apply()

    def answer_supports_stack_batch(self, request: RuntimePure2DSliceBatchRequest, slices_2d, pixel_stack, selection_request) -> list[Any]:
        masks = tuple((slice_2d.mask for slice_2d in slices_2d))
        mask_stack = None
        if any((mask is not None for mask in masks)):
            mask_stack = np.stack([np.ones(pixel_stack.shape[1:], dtype=bool) if mask is None else np.asarray(mask, dtype=bool) for mask in masks], axis=0)
        output_stack = self.smooth_stack(pixel_stack, mask_stack, float(selection_request.sigma)).astype(np.float32, copy=False)
        return [slice_2d.metadata.without_unit_interval_intensity_scale().payload_with(output_stack[slice_index], masks[slice_index]) for slice_index, slice_2d in enumerate(slices_2d)]


class OpenCVGaussianSmoothingStrategy(SmoothingStrategyLeaf):
    backend_provider = OpencvBackendProvider
    method = SmoothingMethod.GAUSSIAN_FILTER

    @property
    def supports_stack_batch(self) -> bool:
        return True

    def smooth(self, request: SmoothingRequest) -> np.ndarray:
        return OpenCVMaskedGaussianFilterRequest(
            request.pixel_data, request.mask, request.sigma
        ).apply()

    def smooth_stack(
        self, pixel_stack: np.ndarray, mask_stack: np.ndarray | None, sigma: float
    ) -> np.ndarray:
        return OpenCVMaskedGaussianFilterRequest.apply_stack(
            pixel_stack, MaskStackPresence.from_optional(mask_stack), sigma
        )

    def answer_supports_stack_batch(self, request: RuntimePure2DSliceBatchRequest, slices_2d, pixel_stack, selection_request) -> list[Any]:
        masks = tuple((slice_2d.mask for slice_2d in slices_2d))
        mask_stack = None
        if any((mask is not None for mask in masks)):
            mask_stack = np.stack([np.ones(pixel_stack.shape[1:], dtype=bool) if mask is None else np.asarray(mask, dtype=bool) for mask in masks], axis=0)
        output_stack = self.smooth_stack(pixel_stack, mask_stack, float(selection_request.sigma)).astype(np.float32, copy=False)
        return [slice_2d.metadata.without_unit_interval_intensity_scale().payload_with(output_stack[slice_index], masks[slice_index]) for slice_index, slice_2d in enumerate(slices_2d)]


class MedianSmoothingStrategy(SmoothingStrategyLeaf):
    backend_provider = NativeBackendProvider
    method = SmoothingMethod.MEDIAN_FILTER

    def smooth(self, request: SmoothingRequest) -> np.ndarray:
        return _native_median_filter(
            request.pixel_data, MaskPresence11.from_optional(request.mask), request.object_size / 2 + 1
        )


class EdgePreservingSmoothingStrategy(SmoothingStrategyLeaf):
    backend_provider = NativeBackendProvider
    method = SmoothingMethod.SMOOTH_KEEPING_EDGES

    def smooth(self, request: SmoothingRequest) -> np.ndarray:
        from skimage.restoration import denoise_bilateral

        return denoise_bilateral(
            image=request.pixel_data.astype(float),
            channel_axis=None,
            sigma_color=request.edge_intensity_difference,
            sigma_spatial=request.sigma,
        )


class PolynomialSmoothingStrategy(SmoothingStrategyLeaf):
    backend_provider = NativeBackendProvider
    method = SmoothingMethod.FIT_POLYNOMIAL

    def smooth(self, request: SmoothingRequest) -> np.ndarray:
        return _fit_polynomial(
            request.pixel_data, request.mask, request.clip_polynomial
        )


class CircularAverageSmoothingStrategy(SmoothingStrategyLeaf):
    backend_provider = NativeBackendProvider
    method = SmoothingMethod.CIRCULAR_AVERAGE_FILTER

    def smooth(self, request: SmoothingRequest) -> np.ndarray:
        return _native_circular_average_filter(
            request.pixel_data, request.object_size / 2 + 1, MaskPresence12.from_optional(request.mask)
        )


class SmoothToAverageStrategy(SmoothingStrategyLeaf):
    backend_provider = NativeBackendProvider
    method = SmoothingMethod.SMOOTH_TO_AVERAGE

    def smooth(self, request: SmoothingRequest) -> np.ndarray:
        if request.mask is None:
            mean_value = np.mean(request.pixel_data)
        else:
            mean_value = np.mean(request.pixel_data[request.mask])
        return np.full(request.pixel_data.shape, mean_value, dtype=np.float32)


def _cellprofiler_octagon(radius: float) -> np.ndarray:
    effective_radius = int(radius)
    corner = max(1, int(effective_radius / 2.414213))
    if effective_radius <= corner:
        effective_radius = corner + 1
    row, column = np.mgrid[
        -effective_radius : effective_radius + 1,
        -effective_radius : effective_radius + 1,
    ]
    return (
        (np.abs(row) <= effective_radius)
        & (np.abs(column) <= effective_radius)
        & (np.abs(row + column) <= effective_radius + corner)
        & (np.abs(row - column) <= effective_radius + corner)
    )


def _rank_order_255(values: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    flat = np.asarray(values).ravel()
    order = flat.argsort().astype(np.uint32)
    sorted_values = flat[order]
    ranks = np.zeros_like(order)
    different = sorted_values[:-1] != sorted_values[1:]
    np.cumsum(different, out=ranks[1:])
    translation = np.zeros(int(ranks[-1]) + 1, dtype=flat.dtype)
    translation[0] = sorted_values[0]
    translation[1:] = sorted_values[1:][different]
    encoded = np.zeros_like(order)
    encoded[order] = ranks

    maximum_rank = int(np.max(encoded))
    while maximum_rank >= 255:
        histogram = np.bincount(encoded)
        sparse_order = np.argsort(histogram)
        candidates = sparse_order[: maximum_rank + 2 - 255]
        delete = np.zeros(maximum_rank + 2, dtype=bool)
        delete[candidates] = True
        delete_mask = delete[:-1] & (
            ((np.arange(maximum_rank + 1) & 2) == 0) | (~delete[1:])
        )
        delete_mask[0] = False
        remap = np.cumsum(~delete_mask) - 1
        encoded = remap[encoded]
        translation = translation[~delete_mask]
        maximum_rank = len(translation) - 1
    return encoded.reshape(values.shape), translation


class MaskPresence11(ABC):
    """Presence family for mask in _native_median_filter."""

    @abstractmethod
    def for_mask_native_median_filter(self, image: np.ndarray):
        """Apply mask presence in _native_median_filter."""
        ...

    @classmethod
    def from_optional(cls, value: object) -> MaskPresence11:
        return AbsentMaskPresence11() if value is None else HeldMaskPresence11(value)


@dataclass(frozen=True)
class AbsentMaskPresence11(MaskPresence11):
    """Absent `MaskPresence11` carrying no value."""

    def for_mask_native_median_filter(self, image: np.ndarray):
        return np.ones(image.shape, dtype=bool)


@dataclass(frozen=True)
class HeldMaskPresence11(MaskPresence11):
    """Held `MaskPresence11` carrying its present value."""

    value: np.ndarray

    def for_mask_native_median_filter(self, image: np.ndarray):
        return np.asarray(self.value, dtype=bool)


def _native_median_filter(
    image: np.ndarray,
    mask: MaskPresence11,
    radius: float,
) -> np.ndarray:
    from skimage.filters.rank import percentile

    mask_array = (
        mask.for_mask_native_median_filter(image)
    )
    if np.all(~mask_array):
        return image.copy()
    ranked_valid, translation = _rank_order_255(image[mask_array])
    ranked_image = np.zeros(image.shape, dtype=np.uint8)
    ranked_image[mask_array] = ranked_valid.astype(np.uint8, copy=False)
    filtered = percentile(
        ranked_image,
        footprint=_cellprofiler_octagon(radius),
        mask=mask_array,
        p0=np.nextafter(0.5, 0.0),
    )
    return translation[filtered]


def _circular_average_kernel(radius: float) -> np.ndarray:
    radius = float(radius)
    effective_radius = int(np.ceil(radius - 0.5))
    x, y = np.mgrid[
        -effective_radius : effective_radius + 1,
        -effective_radius : effective_radius + 1,
    ].astype(float)
    maximum = np.maximum(np.abs(x), np.abs(y))
    minimum = np.minimum(np.abs(x), np.abs(y))
    radius_squared = radius**2
    first = (radius_squared < (maximum + 0.5) ** 2 + (minimum - 0.5) ** 2) * (
        minimum - 0.5
    ) + (radius_squared >= (maximum + 0.5) ** 2 + (minimum - 0.5) ** 2) * np.real(
        np.sqrt(np.asarray(radius_squared - (maximum + 0.5) ** 2, dtype=complex))
    )
    second = (radius_squared > (maximum - 0.5) ** 2 + (minimum + 0.5) ** 2) * (
        minimum + 0.5
    ) + (radius_squared <= (maximum - 0.5) ** 2 + (minimum + 0.5) ** 2) * np.real(
        np.sqrt(np.asarray(radius_squared - (maximum - 0.5) ** 2, dtype=complex))
    )
    grid = (
        radius_squared
        * (
            0.5 * (np.arcsin(second / radius) - np.arcsin(first / radius))
            + 0.25
            * (
                np.sin(2 * np.arcsin(second / radius))
                - np.sin(2 * np.arcsin(first / radius))
            )
        )
        - (maximum - 0.5) * (second - first)
        + (first - minimum + 0.5)
    ) * (
        (
            (radius_squared < (maximum + 0.5) ** 2 + (minimum + 0.5) ** 2)
            & (radius_squared > (maximum - 0.5) ** 2 + (minimum - 0.5) ** 2)
        )
        | ((minimum == 0) & (maximum - 0.5 < radius) & (maximum + 0.5 >= radius))
    )
    grid += (maximum + 0.5) ** 2 + (minimum + 0.5) ** 2 < radius_squared
    center = effective_radius
    grid[center, center] = min(np.pi * radius_squared, np.pi / 2)
    if (
        effective_radius > 0
        and radius > effective_radius - 0.5
        and radius_squared < (effective_radius - 0.5) ** 2 + 0.25
    ):
        first = np.sqrt(radius_squared - (effective_radius - 0.5) ** 2)
        normalized = first / radius
        axial = 2 * (
            radius_squared
            * (0.5 * np.arcsin(normalized) + 0.25 * np.sin(2 * np.arcsin(normalized)))
            - first * (effective_radius - 0.5)
        )
        grid[2 * center, center] = axial
        grid[center, 2 * center] = axial
        grid[center, 0] = axial
        grid[0, center] = axial
        grid[2 * center - 1, center] -= axial
        grid[center, 2 * center - 1] -= axial
        grid[center, 1] -= axial
        grid[1, center] -= axial
    grid[center, center] = min(grid[center, center], 1)
    return grid / grid.sum()


class MaskPresence12(ABC):
    """Presence family for mask in _native_circular_average_filter."""

    @abstractmethod
    def for_mask_native_circular_average_filter(self, image: np.ndarray):
        """Apply mask presence in _native_circular_average_filter."""
        ...

    @classmethod
    def from_optional(cls, value: object) -> MaskPresence12:
        return AbsentMaskPresence12() if value is None else HeldMaskPresence12(value)


@dataclass(frozen=True)
class AbsentMaskPresence12(MaskPresence12):
    """Absent `MaskPresence12` carrying no value."""

    def for_mask_native_circular_average_filter(self, image: np.ndarray):
        return np.ones(image.shape, dtype=bool)


@dataclass(frozen=True)
class HeldMaskPresence12(MaskPresence12):
    """Held `MaskPresence12` carrying its present value."""

    value: np.ndarray

    def for_mask_native_circular_average_filter(self, image: np.ndarray):
        return np.asarray(self.value, dtype=bool)


def _native_circular_average_filter(
    image: np.ndarray,
    radius: float,
    mask: MaskPresence12,
) -> np.ndarray:
    from scipy.ndimage import convolve

    image_array = np.ascontiguousarray(image, dtype=np.float64)
    mask_array = (
        mask.for_mask_native_circular_average_filter(image)
    )
    kernel = _circular_average_kernel(radius)
    output = convolve(
        np.where(mask_array, image_array, 0.0),
        kernel,
        mode="constant",
        cval=0.0,
    )
    output[~mask_array] = image_array[~mask_array]
    return output


class MaskPresence13(ABC):
    """Presence family for mask in _gaussian_filter_numba."""

    @abstractmethod
    def for_mask_gaussian_filter_numba(self, contiguous_image, kernel, image_array) -> np.ndarray:
        """Apply mask presence in _gaussian_filter_numba."""
        ...

    @classmethod
    def from_optional(cls, value: object) -> MaskPresence13:
        return AbsentMaskPresence13() if value is None else HeldMaskPresence13(value)


@dataclass(frozen=True)
class AbsentMaskPresence13(MaskPresence13):
    """Absent `MaskPresence13` carrying no value."""

    def for_mask_gaussian_filter_numba(self, contiguous_image, kernel, image_array) -> np.ndarray:
        return _separable_gaussian_normalized_constant_2d_numba(contiguous_image, kernel)


@dataclass(frozen=True)
class HeldMaskPresence13(MaskPresence13):
    """Held `MaskPresence13` carrying its present value."""

    value: np.ndarray

    def for_mask_gaussian_filter_numba(self, contiguous_image, kernel, image_array) -> np.ndarray:
        mask_array = np.asarray(self.value, dtype=np.bool_)
        if mask_array.shape != image_array.shape:
            raise ValueError(f'Smoothing mask must match image shape; got {mask_array.shape!r} for image {image_array.shape!r}.')
        return _masked_separable_gaussian_constant_2d_numba(contiguous_image, np.ascontiguousarray(mask_array), kernel)


def _gaussian_filter_numba(
    image: np.ndarray, mask: MaskPresence13, sigma: float
) -> np.ndarray:
    image_array = np.asarray(image, dtype=np.float32)
    if image_array.ndim != 2:
        raise NotImplementedError(
            "Numba smoothing backend currently supports 2-D Gaussian planes."
        )
    kernel = GaussianKernel1D(sigma).array
    contiguous_image = np.ascontiguousarray(image_array)
    return mask.for_mask_gaussian_filter_numba(contiguous_image, kernel, image_array)


@njit(cache=True)
def _separable_gaussian_normalized_constant_2d_numba(
    image: np.ndarray, kernel: np.ndarray
) -> np.ndarray:
    height, width = image.shape
    radius = kernel.size // 2
    temp = np.zeros((height, width), dtype=np.float64)
    x_weights = np.zeros(width, dtype=np.float64)
    y_weights = np.zeros(height, dtype=np.float64)
    output = np.zeros((height, width), dtype=np.float32)
    for row in range(height):
        for col in range(width):
            value = 0.0
            weight = 0.0
            for offset in range(kernel.size):
                source_col = col + offset - radius
                if 0 <= source_col < width:
                    kernel_value = kernel[offset]
                    value += float(image[row, source_col]) * kernel_value
                    weight += kernel_value
            temp[row, col] = value
            if row == 0:
                x_weights[col] = weight
    for row in range(height):
        y_weight = 0.0
        for offset in range(kernel.size):
            source_row = row + offset - radius
            if 0 <= source_row < height:
                y_weight += kernel[offset]
        y_weights[row] = y_weight
        for col in range(width):
            value = 0.0
            for offset in range(kernel.size):
                source_row = row + offset - radius
                if 0 <= source_row < height:
                    value += temp[source_row, col] * kernel[offset]
            output[row, col] = value / (
                x_weights[col] * y_weights[row] + np.finfo(np.float64).eps
            )
    return output


@njit(cache=True)
def _masked_separable_gaussian_constant_2d_numba(
    image: np.ndarray, mask: np.ndarray, kernel: np.ndarray
) -> np.ndarray:
    height, width = image.shape
    radius = kernel.size // 2
    temp_values = np.zeros((height, width), dtype=np.float64)
    temp_weights = np.zeros((height, width), dtype=np.float64)
    output = np.zeros((height, width), dtype=np.float32)
    eps = np.finfo(np.float64).eps
    for row in range(height):
        for col in range(width):
            weighted_value = 0.0
            weight = 0.0
            for offset in range(kernel.size):
                source_col = col + offset - radius
                if 0 <= source_col < width and mask[row, source_col]:
                    kernel_value = kernel[offset]
                    weighted_value += float(image[row, source_col]) * kernel_value
                    weight += kernel_value
            temp_values[row, col] = weighted_value
            temp_weights[row, col] = weight
    for row in range(height):
        for col in range(width):
            weighted_value = 0.0
            weight = 0.0
            for offset in range(kernel.size):
                source_row = row + offset - radius
                if 0 <= source_row < height:
                    kernel_value = kernel[offset]
                    weighted_value += temp_values[source_row, col] * kernel_value
                    weight += temp_weights[source_row, col] * kernel_value
            output[row, col] = weighted_value / (weight + eps)
    return output


def _fit_polynomial(
    image: np.ndarray, mask: np.ndarray | None, clip: bool
) -> np.ndarray:
    if mask is None:
        mask = np.ones(image.shape, dtype=bool)
    valid = np.asarray(mask, dtype=bool) & (image > 0)
    if not np.any(valid):
        return image
    x, y = np.mgrid[0 : image.shape[0], 0 : image.shape[1]]
    terms = (x, y, x * x, y * y, x * y, np.ones(image.shape))
    design = np.column_stack([term[valid].ravel() for term in terms])
    coeffs, *_ = np.linalg.lstsq(design, image[valid].ravel(), rcond=None)
    output = np.sum([coeff * term for coeff, term in zip(coeffs, terms)], axis=0)
    if clip:
        output = np.clip(output, 0, 1)
    return output


def smooth_image(
    image: RuntimeArrayData,
    smoothing_method: SmoothingMethod = SmoothingMethod.GAUSSIAN_FILTER,
    auto_object_size: bool = True,
    object_size: float = 16.0,
    edge_intensity_difference: float = 0.1,
    clip_polynomial: bool = True,
    smoothing_backend_provider: BackendProviderInput = DEFAULT_CELLPROFILER_BACKEND_SELECTION,
) -> np.ndarray:
    """Smooth one image payload using CellProfiler-compatible semantics."""
    pixel_data = np.asarray(image.data, dtype=np.float32)
    backend_provider = SmoothingBackendProviderPolicy.resolve(
        smoothing_method,
        smoothing_backend_provider,
        SmoothingBackendSelectionRequest(
            method=smoothing_method,
            auto_object_size=auto_object_size,
            object_size=float(object_size),
            image_shape=tuple((int(axis) for axis in pixel_data.shape)),
        ),
    )
    mask = image.mask
    if mask is not None:
        mask = np.asarray(mask, dtype=bool)
    selection = SmoothingBackendSelectionRequest(
        method=smoothing_method,
        auto_object_size=auto_object_size,
        object_size=float(object_size),
        image_shape=tuple((int(axis) for axis in pixel_data.shape)),
    )
    request = SmoothingRequest(
        pixel_data=pixel_data,
        mask=mask,
        backend_provider=backend_provider,
        method=smoothing_method,
        object_size=float(selection.effective_object_size),
        sigma=float(selection.sigma),
        edge_intensity_difference=float(edge_intensity_difference),
        clip_polynomial=bool(clip_polynomial),
    )
    output = SmoothingStrategy.for_request(request).smooth(request)
    return (
        image.metadata
        .without_unit_interval_intensity_scale()
        .payload_with(np.asarray(output, dtype=np.float32), mask)
    )


@numpy_decorator(contract=Pure2DContract)
def smooth(
    image: ImagePayload,
    smoothing_method: SmoothingMethod = SmoothingMethod.GAUSSIAN_FILTER,
    auto_object_size: bool = True,
    object_size: float = 16.0,
    edge_intensity_difference: float = 0.1,
    clip_polynomial: bool = True,
    smoothing_backend_provider: BackendProviderInput = DEFAULT_CELLPROFILER_BACKEND_SELECTION,
) -> np.ndarray:
    """Smooth an image using CellProfiler-compatible filtering methods."""
    return smooth_image(
        image=image,
        smoothing_method=smoothing_method,
        auto_object_size=auto_object_size,
        object_size=object_size,
        edge_intensity_difference=edge_intensity_difference,
        clip_polynomial=clip_polynomial,
        smoothing_backend_provider=smoothing_backend_provider,
    )


@runtime_image_execution_mode(FullStackExecution)
@numpy_decorator(contract=FlexibleContract)
def reducenoise(
    image: ImagePayload,
    patch_size: int = 5,
    patch_distance: int = 6,
    cutoff_distance: float = 0.1,
) -> np.ndarray:
    """Reduce image noise using CellProfiler-compatible non-local means."""
    from skimage.restoration import denoise_nl_means

    image_data = image.data
    if image_data.dtype != np.float32 and image_data.dtype != np.float64:
        image_data = image_data.astype(np.float32)
    denoised = denoise_nl_means(
        image_data,
        h=cutoff_distance,
        patch_size=patch_size,
        patch_distance=patch_distance,
        fast_mode=True,
        channel_axis=None,
    )
    return image.with_pixels(denoised.astype(np.float32))


@dataclass(frozen=True)
class _SmoothBatchKwargs:
    smoothing_method: SmoothingMethod
    smoothing_backend_provider: BackendProviderInput
    auto_object_size: bool = True
    object_size: float = 16.0

    @classmethod
    def from_mapping(cls, kwargs: Mapping[str, Any]) -> _SmoothBatchKwargs:
        return cls(
            smoothing_method=kwargs.get(
                "smoothing_method", SmoothingMethod.GAUSSIAN_FILTER
            ),
            smoothing_backend_provider=kwargs.get(
                "smoothing_backend_provider", DEFAULT_CELLPROFILER_BACKEND_SELECTION
            ),
            auto_object_size=bool(kwargs.get("auto_object_size", True)),
            object_size=float(kwargs.get("object_size", 16.0)),
        )


def smooth_batch(request: RuntimePure2DSliceBatchRequest) -> list[Any]:
    slices_2d = request.slices_2d
    kwargs = request.kwargs
    _decoded_kwargs = _SmoothBatchKwargs.from_mapping(kwargs)
    smoothing_method = _decoded_kwargs.smoothing_method
    pixel_stack = np.ascontiguousarray(
        np.stack(
            [
                np.asarray(slice_2d.data, dtype=np.float32)
                for slice_2d in slices_2d
            ],
            axis=0,
        )
    )
    selection_request = SmoothingBackendSelectionRequest(
        method=smoothing_method,
        auto_object_size=bool(_decoded_kwargs.auto_object_size),
        object_size=float(_decoded_kwargs.object_size),
        image_shape=tuple((int(axis) for axis in pixel_stack.shape[1:])),
    )
    backend_provider = SmoothingBackendProviderPolicy.resolve(
        smoothing_method,
        _decoded_kwargs.smoothing_backend_provider,
        selection_request,
    )
    strategy = SmoothingStrategy.for_key(
        SmoothingStrategyKey(backend_provider, smoothing_method)
    )
    return strategy.answer_supports_stack_batch(request, slices_2d, pixel_stack, selection_request)


@processing_prepare(smooth)
def prepare_smooth() -> None:
    """Compile default Gaussian smoothing before timed execution."""
    image = np.linspace(0.0, 1.0, 64 * 64, dtype=np.float32).reshape((64, 64))
    smooth.__wrapped__(image)
    # The Numba provider keeps float32 planes and masks as they arrive, so the
    # read-only and writable forms are separate compiled signatures.
    numba_image = np.linspace(0.0, 1.0, 16 * 16, dtype=np.float32).reshape((16, 16))
    numba_mask = np.ones(numba_image.shape, dtype=np.bool_)
    numba_mask[0, 0] = False
    for image_writeable in (True, False):
        numba_image.flags.writeable = image_writeable
        smooth.__wrapped__(numba_image, smoothing_backend_provider=NumbaBackendProvider)
        for mask_writeable in (True, False):
            numba_mask.flags.writeable = mask_writeable
            smooth.__wrapped__(
                ImagePayloadMetadata().payload_with(numba_image, numba_mask),
                smoothing_backend_provider=NumbaBackendProvider,
            )


pure_2d_batch_executor(smooth_batch)(smooth)
__all__ = public_names_from_objects(
    CircularAverageSmoothingBackendProviderPolicy,
    EdgePreservingSmoothingBackendProviderPolicy,
    GaussianKernel1D,
    GaussianSmoothingBackendProviderPolicy,
    MaskedFilterRequest,
    MaskedLinearFilterRequest,
    MedianSmoothingBackendProviderPolicy,
    OpenCVMaskedGaussianFilterRequest,
    PolynomialSmoothingBackendProviderPolicy,
    SmoothToAverageBackendProviderPolicy,
    SmoothingBackendProviderPolicy,
    SmoothingBackendSelectionRequest,
    SmoothingMethod,
    SmoothingRequest,
    SmoothingStrategy,
    SmoothingStrategyKey,
    prepare_smooth,
    reducenoise,
    smooth,
    smooth_batch,
    smooth_image,
)
