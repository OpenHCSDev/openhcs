"""Shared CellProfiler mask-normalized smoothing primitives."""

from __future__ import annotations
from collections.abc import Sequence
from typing import Any

from arraypipe.callable.callable_decorators import runtime_image_execution_mode
from arraypipe.payload.aligned_image_execution_modes import FullStackExecution
from arraypipe.payload.runtime_array_values import RuntimeArrayData
from arraypipe.registry import KeyedAutoRegistry

from openhcs.interop.cellprofiler.settings_binder import (
    SettingToKeywordBinding,
    parse_cellprofiler_float,
    parse_cellprofiler_int,
)
from openhcs.interop.cellprofiler.module_artifact_declarations import (
    StandardImageInputOutputSettingsMixin,
)
from openhcs.interop.cellprofiler.module_declarations import (
    CellProfilerModule,
)
from openhcs.processing.backends.cellprofiler.shared.field_mixins import (
    RuntimeKwargsRecord,
)
from openhcs.processing.backends.cellprofiler.image_processing.smoothing_kernels import (
    gaussian_kernel_1d,
    masked_linear_filter,
    opencv_gaussian_filter,
    opencv_masked_gaussian_filter,
    opencv_masked_gaussian_filter_stack,
    unmasked_linear_filter,
    _fit_polynomial,
    _masked_separable_gaussian_constant_2d_numba,
    _native_circular_average_filter,
    _native_median_filter,
    _separable_gaussian_normalized_constant_2d_numba,
)


class ReducenoiseModule(StandardImageInputOutputSettingsMixin, CellProfilerModule):
    module_name = "Reducenoise"
    aliases = ("ReduceNoise",)
    function_name = "reducenoise"
    setting_bindings = (
        StandardImageInputOutputSettingsMixin.input_image_binding,
        StandardImageInputOutputSettingsMixin.output_image_binding,
        SettingToKeywordBinding("Size", "patch_size", parse_cellprofiler_int),
        SettingToKeywordBinding("Distance", "patch_distance", parse_cellprofiler_int),
        SettingToKeywordBinding(
            "Cut-off distance", "cutoff_distance", parse_cellprofiler_float
        ),
    )


class SmoothModule(StandardImageInputOutputSettingsMixin, CellProfilerModule):
    module_name = "Smooth"
    function_name = "smooth"
    setting_bindings = (
        StandardImageInputOutputSettingsMixin.input_image_binding,
        StandardImageInputOutputSettingsMixin.output_image_binding,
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
from arraypipe.callable.callable_request_decorators import processing_prepare
from arraypipe.memory.decorators import numpy as numpy_decorator
from arraypipe.callable.runtime_batch_executors import (
    RuntimePure2DSliceBatchRequest,
    pure_2d_batch_executor,
)
from python_introspect import public_names_from_objects
from openhcs.processing.backends.cellprofiler.shared._backend import (
    BackendProvider,
    BackendProviderInput,
    CellProfilerBackendSelection,
    DEFAULT_CELLPROFILER_BACKEND_SELECTION,
    NativeBackendProvider,
    NumbaBackendProvider,
    OpencvBackendProvider,
)
from arraypipe.callable.processing_contracts import (
    FlexibleContract,
    Pure2DContract,
)
from arraypipe.payload.runtime_image_values import ImagePayload, ImagePayloadMetadata
from openhcs.processing.backends.cellprofiler.shared._backend import MethodKeyedStrategy
from skimage.restoration import denoise_nl_means
from scipy.ndimage import gaussian_filter
from skimage.restoration import denoise_bilateral


class SmoothingMethod(Enum):
    """CellProfiler Smooth method names."""

    FIT_POLYNOMIAL = "fit_polynomial"
    GAUSSIAN_FILTER = "gaussian_filter"
    MEDIAN_FILTER = "median_filter"
    SMOOTH_KEEPING_EDGES = "smooth_keeping_edges"
    CIRCULAR_AVERAGE_FILTER = "circular_average_filter"
    SMOOTH_TO_AVERAGE = "smooth_to_average"


@dataclass(frozen=True, kw_only=True)
class SmoothingMethodFields:
    """Shared CellProfiler smoothing method field."""

    __slots__ = ()

    method: SmoothingMethod


@dataclass(frozen=True, kw_only=True)
class SmoothingObjectSizeFields(SmoothingMethodFields):
    """Shared smoothing method and object-size fields."""

    __slots__ = ()

    object_size: float


@dataclass(frozen=True, kw_only=True)
class SmoothingStrategyKeyFields(SmoothingMethodFields):
    """Shared backend-provider and smoothing-method fields."""

    __slots__ = ()

    backend_provider: type[BackendProvider]


@dataclass(frozen=True, slots=True)
class SmoothingStrategyKey(SmoothingStrategyKeyFields):
    """Provider/method key for CellProfiler Smooth strategy registration."""

    @property
    def label(self) -> str:
        return f"{self.backend_provider.selection_name}:{self.method.value}"


@dataclass(frozen=True, slots=True)
class SmoothingRequest(SmoothingObjectSizeFields, SmoothingStrategyKeyFields):
    """Resolved CellProfiler Smooth execution request."""

    pixel_data: np.ndarray
    mask: np.ndarray | None
    sigma: float
    edge_intensity_difference: float
    clip_polynomial: bool

    @property
    def strategy_key(self) -> SmoothingStrategyKey:
        return SmoothingStrategyKey(
            backend_provider=self.backend_provider,
            method=self.method,
        )

    def mean_pixel_value(self) -> Any:
        """Return the mean pixel intensity over the declared mask (or full image)."""
        if self.mask is None:
            return np.mean(self.pixel_data)
        return np.mean(self.pixel_data[self.mask])

    def boolean_mask(self) -> np.ndarray:
        """Return a boolean mask array covering the image (all-True when unmasked)."""
        if self.mask is None:
            return np.ones(self.pixel_data.shape, dtype=bool)
        return np.asarray(self.mask, dtype=bool)

    def apply_gaussian_numba(self) -> np.ndarray:
        """Run the Numba 2-D constant-boundary Gaussian filter on this request."""
        image_array = np.asarray(self.pixel_data, dtype=np.float32)
        if image_array.ndim != 2:
            raise NotImplementedError(
                "Numba smoothing backend currently supports 2-D Gaussian planes."
            )
        kernel = gaussian_kernel_1d(self.sigma)
        contiguous_image = np.ascontiguousarray(image_array)
        if self.mask is None:
            return _separable_gaussian_normalized_constant_2d_numba(
                contiguous_image, kernel
            )
        mask_array = np.asarray(self.mask, dtype=np.bool_)
        if mask_array.shape != image_array.shape:
            raise ValueError(
                f"Smoothing mask must match image shape; got {mask_array.shape!r} "
                f"for image {image_array.shape!r}."
            )
        return _masked_separable_gaussian_constant_2d_numba(
            contiguous_image, np.ascontiguousarray(mask_array), kernel
        )

    def apply_gaussian_opencv(self) -> np.ndarray:
        """Run the OpenCV 2-D constant-boundary Gaussian filter on this request."""
        if self.mask is None:
            return opencv_gaussian_filter(self.pixel_data, self.sigma)
        return opencv_masked_gaussian_filter(self.pixel_data, self.mask, self.sigma)


@dataclass(frozen=True, slots=True)
class SmoothingBackendSelectionRequest(SmoothingObjectSizeFields):
    """CellProfiler Smooth settings needed to select an equivalent backend."""

    auto_object_size: bool
    image_shape: tuple[int, int]

    @classmethod
    def from_image_shape(
        cls,
        *,
        method: SmoothingMethod,
        auto_object_size: bool,
        object_size: float,
        shape: tuple[int, ...],
    ) -> SmoothingBackendSelectionRequest:
        return cls(
            method=method,
            auto_object_size=bool(auto_object_size),
            object_size=float(object_size),
            image_shape=tuple((int(axis) for axis in shape)),
        )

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
    MethodKeyedStrategy[SmoothingMethod], ABC, metaclass=AutoRegisterMeta
):
    """Nominal SSOT for CellProfiler Smooth default backend semantics."""

    method: ClassVar[SmoothingMethod]

    @classmethod
    def resolve(
        cls,
        method: SmoothingMethod,
        backend_provider: BackendProviderInput,
        selection_request: SmoothingBackendSelectionRequest,
    ) -> type[BackendProvider]:
        selection = CellProfilerBackendSelection.from_input(backend_provider)
        return selection.provider_or(
            cls.for_enum_member(method).default_provider(selection_request)
        )

    @abstractmethod
    def default_provider(
        self, selection_request: SmoothingBackendSelectionRequest
    ) -> type[BackendProvider]:
        """Return CP-compatible default provider for this Smooth method."""


class NativeSmoothingBackendProviderPolicy(SmoothingBackendProviderPolicy):
    """Smooth methods whose CP reference implementation is the native Python path."""

    def default_provider(
        self, selection_request: SmoothingBackendSelectionRequest
    ) -> type[BackendProvider]:
        del selection_request
        return NativeBackendProvider


class GaussianSmoothingBackendProviderPolicy(SmoothingBackendProviderPolicy):
    """Gaussian Smooth backend selection by numerical equivalence class."""

    method = SmoothingMethod.GAUSSIAN_FILTER
    opencv_equivalent_min_sigma: ClassVar[float] = 4.0

    def default_provider(
        self, selection_request: SmoothingBackendSelectionRequest
    ) -> type[BackendProvider]:
        if selection_request.sigma >= self.opencv_equivalent_min_sigma:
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


class SmoothingStrategy(KeyedAutoRegistry, registry_key="strategy_label"):
    """Nominal dispatch for CellProfiler smoothing algorithms."""

    strategy_key: ClassVar[SmoothingStrategyKey | None] = None
    supports_stack_batch: ClassVar[bool] = False

    def __init__(self, request: SmoothingRequest) -> None:
        self.request = request

    @classmethod
    def for_request(cls, request: SmoothingRequest) -> SmoothingStrategy:
        return cls.for_key(request.strategy_key)(request)

    @classmethod
    def for_key(cls, strategy_key: SmoothingStrategyKey) -> type[SmoothingStrategy]:
        strategy_type = cls.__registry__.get(strategy_key.label)
        if strategy_type is None:
            raise NotImplementedError(
                f"No CellProfiler smoothing backend is registered for provider {strategy_key.backend_provider.selection_name!r} and method {strategy_key.method.value!r}."
            )
        return strategy_type

    @classmethod
    def smooth_stack(
        cls, pixel_stack: np.ndarray, mask_stack: np.ndarray | None, sigma: float
    ) -> np.ndarray:
        raise NotImplementedError(
            f"{cls.__name__} does not declare stack-batch smoothing support."
        )

    @abstractmethod
    def smooth(self) -> np.ndarray:
        """Return smoothed pixels for this strategy."""

    @classmethod
    def answer_supports_stack_batch(cls, request: RuntimePure2DSliceBatchRequest, slices_2d, pixel_stack, selection_request) -> list[Any]:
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
        cls.strategy_key = SmoothingStrategyKey(
            backend_provider=cls.backend_provider,
            method=cls.method,
        )
        cls.strategy_label = cls.strategy_key.label


class NumbaGaussianSmoothingStrategy(SmoothingStrategyLeaf):
    backend_provider = NumbaBackendProvider
    method = SmoothingMethod.GAUSSIAN_FILTER

    def smooth(self) -> np.ndarray:
        return self.request.apply_gaussian_numba()


class StackBatchedGaussianSmoothingStrategy(SmoothingStrategyLeaf):
    """Gaussian smoothing strategies supporting batched 3D stack execution."""

    method = SmoothingMethod.GAUSSIAN_FILTER
    supports_stack_batch: ClassVar[bool] = True

    @classmethod
    def answer_supports_stack_batch(cls, request: RuntimePure2DSliceBatchRequest, slices_2d, pixel_stack, selection_request) -> list[Any]:
        masks = tuple((slice_2d.mask for slice_2d in slices_2d))
        output_stack = cls.smooth_stack(pixel_stack, masks, float(selection_request.sigma)).astype(np.float32, copy=False)
        return [slice_2d.metadata.without_unit_interval_intensity_scale().payload_with(output_stack[slice_index], masks[slice_index]) for slice_index, slice_2d in enumerate(slices_2d)]


class NumpyGaussianSmoothingStrategy(StackBatchedGaussianSmoothingStrategy):
    backend_provider = NativeBackendProvider

    def smooth(self) -> np.ndarray:
        request = self.request
        return masked_linear_filter(
            request.pixel_data,
            request.boolean_mask(),
            lambda image: gaussian_filter(
                image, request.sigma, mode="constant", cval=0
            ),
        )

    @classmethod
    def smooth_stack(
        cls,
        pixel_stack: np.ndarray,
        masks: Sequence[np.ndarray | None],
        sigma: float,
    ) -> np.ndarray:

        operation = lambda image: gaussian_filter(
            image, (0.0, sigma, sigma), mode="constant", cval=0
        )
        if not any(mask is not None for mask in masks):
            return unmasked_linear_filter(pixel_stack, operation)
        mask_stack = np.stack(
            [
                np.ones(pixel_stack.shape[1:], dtype=bool)
                if mask is None
                else np.asarray(mask, dtype=bool)
                for mask in masks
            ],
            axis=0,
        )
        return masked_linear_filter(pixel_stack, mask_stack, operation)


class OpenCVGaussianSmoothingStrategy(StackBatchedGaussianSmoothingStrategy):
    backend_provider = OpencvBackendProvider

    def smooth(self) -> np.ndarray:
        return self.request.apply_gaussian_opencv()

    @classmethod
    def smooth_stack(
        cls,
        pixel_stack: np.ndarray,
        masks: Sequence[np.ndarray | None],
        sigma: float,
    ) -> np.ndarray:
        return opencv_masked_gaussian_filter_stack(pixel_stack, masks, sigma)


class MedianSmoothingStrategy(SmoothingStrategyLeaf):
    backend_provider = NativeBackendProvider
    method = SmoothingMethod.MEDIAN_FILTER

    def smooth(self) -> np.ndarray:
        request = self.request
        return _native_median_filter(
            request.pixel_data, request.boolean_mask(), request.object_size / 2 + 1
        )


class EdgePreservingSmoothingStrategy(SmoothingStrategyLeaf):
    backend_provider = NativeBackendProvider
    method = SmoothingMethod.SMOOTH_KEEPING_EDGES

    def smooth(self) -> np.ndarray:
        request = self.request
        return denoise_bilateral(
            image=request.pixel_data.astype(float),
            channel_axis=None,
            sigma_color=request.edge_intensity_difference,
            sigma_spatial=request.sigma,
        )


class PolynomialSmoothingStrategy(SmoothingStrategyLeaf):
    backend_provider = NativeBackendProvider
    method = SmoothingMethod.FIT_POLYNOMIAL

    def smooth(self) -> np.ndarray:
        request = self.request
        return _fit_polynomial(
            request.pixel_data, request.boolean_mask(), request.clip_polynomial
        )


class CircularAverageSmoothingStrategy(SmoothingStrategyLeaf):
    backend_provider = NativeBackendProvider
    method = SmoothingMethod.CIRCULAR_AVERAGE_FILTER

    def smooth(self) -> np.ndarray:
        request = self.request
        return _native_circular_average_filter(
            request.pixel_data, request.object_size / 2 + 1, request.boolean_mask()
        )


class SmoothToAverageStrategy(SmoothingStrategyLeaf):
    backend_provider = NativeBackendProvider
    method = SmoothingMethod.SMOOTH_TO_AVERAGE

    def smooth(self) -> np.ndarray:
        request = self.request
        mean_value = request.mean_pixel_value()
        return np.full(request.pixel_data.shape, mean_value, dtype=np.float32)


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
    selection = SmoothingBackendSelectionRequest.from_image_shape(
        method=smoothing_method,
        auto_object_size=auto_object_size,
        object_size=object_size,
        shape=pixel_data.shape,
    )
    backend_provider = SmoothingBackendProviderPolicy.resolve(
        smoothing_method,
        smoothing_backend_provider,
        selection,
    )
    mask = image.mask
    if mask is not None:
        mask = np.asarray(mask, dtype=bool)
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
    output = SmoothingStrategy.for_request(request).smooth()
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
class _SmoothBatchKwargs(RuntimeKwargsRecord):
    smoothing_method: SmoothingMethod = SmoothingMethod.GAUSSIAN_FILTER
    smoothing_backend_provider: BackendProviderInput = (
        DEFAULT_CELLPROFILER_BACKEND_SELECTION
    )
    auto_object_size: bool = True
    object_size: float = 16.0

    def __post_init__(self) -> None:
        object.__setattr__(self, "auto_object_size", bool(self.auto_object_size))
        object.__setattr__(self, "object_size", float(self.object_size))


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
    selection_request = SmoothingBackendSelectionRequest.from_image_shape(
        method=smoothing_method,
        auto_object_size=_decoded_kwargs.auto_object_size,
        object_size=_decoded_kwargs.object_size,
        shape=pixel_stack.shape[1:],
    )
    backend_provider = SmoothingBackendProviderPolicy.resolve(
        smoothing_method,
        _decoded_kwargs.smoothing_backend_provider,
        selection_request,
    )
    strategy = SmoothingStrategy.for_key(
        SmoothingStrategyKey(
            backend_provider=backend_provider,
            method=smoothing_method,
        )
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
    GaussianSmoothingBackendProviderPolicy,
    MedianSmoothingBackendProviderPolicy,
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
