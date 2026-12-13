"""CellProfiler-compatible edge enhancement backend semantics."""

from __future__ import annotations

from arraypipe.artifacts.payload_kinds import ImageArtifactType

from openhcs.interop.cellprofiler.settings_binder import SettingToKeywordBinding
from openhcs.interop.cellprofiler.module_declarations import (
    CellProfilerModule,
)
from openhcs.processing.backends.cellprofiler.enhancement.edge_kernels import (
    _native_kirsch,
    _native_laplacian_of_gaussian,
    _native_roberts,
    _sobel_numba_kernel,
)
from openhcs.processing.backends.cellprofiler.thresholding_family.thresholding_threshold_numba_otsu_weighted import (
    sorted_three_class_otsu_thresholds,
)
from openhcs.processing.backends.cellprofiler.enhancement.edge_request import (
    EdgeDirection,
    EdgeEnhancementRequest,
    EdgeEnhancementStrategyKey,
    EdgeMethod,
)


class EnhanceEdgesModule(CellProfilerModule):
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
from arraypipe.callable.callable_preparation import PersistentNumbaKernelPreparation
from dataclasses import replace
from typing import ClassVar
import warnings
import numpy as np
from arraypipe.memory.decorators import numpy as numpy_decorator
from python_introspect import public_names_from_objects
from openhcs.processing.backends.cellprofiler.shared._backend import (
    BackendProvider,
    BackendProviderInput,
    DEFAULT_CELLPROFILER_BACKEND_SELECTION,
    NativeBackendProvider,
    NumbaBackendProvider,
)
from openhcs.processing.backends.cellprofiler.image_processing.image_geometry import (
    CellProfilerPlaneGeometry,
)
from arraypipe.callable.processing_contracts import Pure2DContract
from arraypipe.payload.runtime_image_values import ImagePayload


from arraypipe.registry import KeyedAutoRegistry


class EdgeEnhancementStrategy(
    KeyedAutoRegistry,
    PersistentNumbaKernelPreparation,
    registry_key="strategy_label",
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
        cls.strategy_key = EdgeEnhancementStrategyKey.from_owner(cls)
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


class NumpySobelEdgeStrategy(EdgeEnhancementStrategyLeaf):
    """Native NumPy Sobel edge-enhancement strategies sharing directional evaluation."""

    backend_provider = NativeBackendProvider
    method = EdgeMethod.SOBEL

    def enhance(self, request: EdgeEnhancementRequest) -> np.ndarray:
        return _native_directional_edge(request, operator="sobel")


class NumpySobelAllStrategy(NumpySobelEdgeStrategy):
    direction = EdgeDirection.ALL


class NumpySobelHorizontalStrategy(NumpySobelEdgeStrategy):
    direction = EdgeDirection.HORIZONTAL


class NumpySobelVerticalStrategy(NumpySobelEdgeStrategy):
    direction = EdgeDirection.VERTICAL


class NumpyPrewittEdgeStrategy(EdgeEnhancementStrategyLeaf):
    """Native NumPy Prewitt edge-enhancement strategies sharing directional evaluation."""

    backend_provider = NativeBackendProvider
    method = EdgeMethod.PREWITT

    def enhance(self, request: EdgeEnhancementRequest) -> np.ndarray:
        return _native_directional_edge(request, operator="prewitt")


class NumpyPrewittAllStrategy(NumpyPrewittEdgeStrategy):
    direction = EdgeDirection.ALL


class NumpyPrewittHorizontalStrategy(NumpyPrewittEdgeStrategy):
    direction = EdgeDirection.HORIZONTAL


class NumpyPrewittVerticalStrategy(NumpyPrewittEdgeStrategy):
    direction = EdgeDirection.VERTICAL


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
        sorted_three_class_otsu_thresholds(np.linspace(0.0, 1.0, 32, dtype=np.float32))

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
            low, high = sorted_three_class_otsu_thresholds(sobel_image[request.mask])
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


__all__ = public_names_from_objects(
    EdgeEnhancementStrategy,
    enhance_edges,
)
