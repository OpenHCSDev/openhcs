"""Median-filter backends for CellProfiler-compatible processing."""

from __future__ import annotations

from arraypipe.artifacts.payload_kinds import ImageArtifactType
from arraypipe.callable.callable_decorators import runtime_image_execution_mode
from arraypipe.callable.processing_contracts import FlexibleContract
from arraypipe.callable.runtime_batch_executors import (
    RuntimePure2DSliceBatchRequest,
    pure_2d_batch_executor,
)
from arraypipe.memory.decorators import numpy
from arraypipe.payload.aligned_image_execution_modes import FullStackExecution
from arraypipe.payload.runtime_image_values import ImagePayload


from abc import abstractmethod
from dataclasses import dataclass
from typing import ClassVar

from metaclass_registry import AutoRegisterMeta
import numpy as np

from arraybridge.types import MemoryType
from python_introspect import public_names_from_objects
from openhcs.interop.cellprofiler.module_declarations import CellProfilerModule
from openhcs.interop.cellprofiler.settings_binder import (
    SettingToKeywordBinding,
    parse_cellprofiler_int,
)
from openhcs.processing.backends.cellprofiler import _median_native
from openhcs.processing.backends.cellprofiler.shared._backend import (
    DEFAULT_CELLPROFILER_BACKEND_SELECTION,
    BackendProviderInput,
    CellProfilerBackendStrategyMixin,
    NativeNumpyBackend,
)
from openhcs.processing.backends.cellprofiler.shared.perf_fixtures import capture_array_fixture
from openhcs.processing.backends.processors.method_axes import ScipyBoundaryMode
from numpy.lib.stride_tricks import sliding_window_view
from scipy.ndimage import median_filter as scipy_median_filter


class MedianFilterModule(CellProfilerModule):
    module_name = "MedianFilter"
    function_name = "medianfilter"
    setting_bindings = (
        SettingToKeywordBinding.input("Select the input image", ImageArtifactType),
        SettingToKeywordBinding.output("Name the output image", ImageArtifactType),
        SettingToKeywordBinding("Window", "window_size", parse_cellprofiler_int),
    )


@dataclass(frozen=True, slots=True)
class VectorizedMedianFilterPlan:
    """Execution plan for exact vectorized 3-D constant-mode median filtering."""

    image_shape: tuple[int, int, int]
    window_shape: tuple[int, int, int]
    window_volume: int
    median_rank: int
    chunk_plane_capacity: int


class MedianFilterBackendStrategy(
    CellProfilerBackendStrategyMixin,
    metaclass=AutoRegisterMeta,
):
    """Median filtering operations keyed by OpenHCS memory type/provider."""

    @abstractmethod
    def filter(
        self,
        image: np.ndarray,
        *,
        window_size: int,
        mode: ScipyBoundaryMode,
    ) -> np.ndarray:
        """Return a CellProfiler-compatible median-filtered image."""

    @abstractmethod
    def filter_batch(self, request: RuntimePure2DSliceBatchRequest) -> list[np.ndarray]:
        """Return median-filtered 2-D slices for a runtime batch."""

    @staticmethod
    def normalized_window_size(window_size: int) -> int:
        """Return CellProfiler's odd positive median-filter window size."""
        normalized = int(window_size)
        if normalized % 2 == 0:
            normalized += 1
        return normalized


class NumpyMedianFilterBackendStrategy(NativeNumpyBackend, MedianFilterBackendStrategy):
    """NumPy/SciPy median filtering with exact accelerated rank paths."""

    max_vectorized_window_bytes: ClassVar[int] = 1024**3
    max_vectorized_chunk_bytes: ClassVar[int] = 16 * 1024**2

    is_default_backend = True

    def prepare_backend(self) -> None:
        """Warm this backend's exact vectorized 3-D median path."""
        image = np.linspace(0.0, 1.0, 8 * 16 * 16, dtype=np.float32).reshape(
            (8, 16, 16)
        )
        windows = _median_native.supported_windows()
        for window in windows or (5,):
            self.filter(image, window_size=window, mode=ScipyBoundaryMode.CONSTANT)

    def _vectorized_plan(
        self, image: np.ndarray, *, window_size: int, mode: ScipyBoundaryMode
    ) -> VectorizedMedianFilterPlan | None:
        if image.ndim != 3 or not mode.is_constant:
            return None
        if not np.issubdtype(image.dtype, np.number):
            return None
        if np.issubdtype(image.dtype, np.floating) and not np.all(np.isfinite(image)):
            return None
        image_shape = (int(image.shape[0]), int(image.shape[1]), int(image.shape[2]))
        if min(image_shape) < 1:
            raise ValueError(
                f"Vectorized median filtering requires non-empty axes, got {image_shape!r}."
            )
        window_shape = (int(window_size), int(window_size), int(window_size))
        window_volume = int(window_size) ** 3
        if int(image.size) * window_volume * image.dtype.itemsize > self.max_vectorized_window_bytes:
            return None
        plane_window_bytes = (
            image_shape[1] * image_shape[2] * window_volume * image.dtype.itemsize
        )
        return VectorizedMedianFilterPlan(
            image_shape=image_shape,
            window_shape=window_shape,
            window_volume=window_volume,
            median_rank=window_volume // 2,
            chunk_plane_capacity=max(
                1, int(self.max_vectorized_chunk_bytes // plane_window_bytes)
            ),
        )

    @staticmethod
    def _selection_network_filter(
        image: np.ndarray, window_size: int, mode: ScipyBoundaryMode
    ) -> np.ndarray | None:
        if image.ndim != 3 or image.dtype != np.dtype(np.float32):
            return None
        if not mode.is_constant or window_size not in _median_native.supported_windows():
            return None
        if min(image.shape) < 1:
            return None
        if not np.all(np.isfinite(image)) or np.any((image == 0) & np.signbit(image)):
            return None
        radius = int(window_size) // 2
        padded = np.pad(
            image,
            ((radius, radius), (radius, radius), (radius, radius + 7)),
            mode="constant",
            constant_values=0,
        )
        depth, height, width = image.shape
        output = np.empty((depth, height, ((width + 7) // 8) * 8), dtype=np.float32)
        _median_native.filter(padded, output, int(window_size))
        return output[..., :width]

    def _vectorized_window_filter(
        self, image: np.ndarray, window_size: int, mode: ScipyBoundaryMode
    ) -> np.ndarray | None:
        accelerated = self._selection_network_filter(image, window_size, mode)
        if accelerated is not None:
            return accelerated
        plan = self._vectorized_plan(image, window_size=window_size, mode=mode)
        if plan is None:
            return None
        pad_width = int(window_size) // 2
        padded = np.pad(
            image,
            pad_width,
            mode=ScipyBoundaryMode.CONSTANT.value,
            constant_values=0,
        )
        if plan.image_shape[0] <= plan.chunk_plane_capacity:
            windows = sliding_window_view(padded, plan.window_shape).reshape(
                plan.image_shape + (plan.window_volume,)
            )
            return np.partition(windows, plan.median_rank, axis=-1)[
                ..., plan.median_rank
            ].astype(image.dtype, copy=False)
        filtered = np.empty_like(image)
        for z_start in range(0, plan.image_shape[0], plan.chunk_plane_capacity):
            z_stop = min(z_start + plan.chunk_plane_capacity, plan.image_shape[0])
            windows = sliding_window_view(
                padded[z_start : z_stop + window_size - 1], plan.window_shape
            ).reshape(
                (z_stop - z_start, plan.image_shape[1], plan.image_shape[2], plan.window_volume)
            )
            filtered[z_start:z_stop] = np.partition(
                windows, plan.median_rank, axis=-1
            )[..., plan.median_rank]
        return filtered.astype(image.dtype, copy=False)

    @staticmethod
    def _opencv_filter_2d(
        image: np.ndarray, window_size: int, mode: ScipyBoundaryMode
    ) -> np.ndarray | None:
        if not mode.supports_opencv_median or image.dtype not in (
            np.uint8,
            np.uint16,
            np.float32,
            np.float64,
        ):
            return None
        try:
            import cv2
        except ImportError:
            return None
        cv2_input = np.ascontiguousarray(
            image,
            dtype=np.float32 if image.dtype == np.float64 else image.dtype,
        )
        return mode.opencv_median_2d(cv2, np, cv2_input, int(window_size)).astype(
            image.dtype, copy=False
        )

    @staticmethod
    def _rank_order_filter(
        image: np.ndarray, window_size: int, mode: ScipyBoundaryMode
    ) -> np.ndarray | None:
        if image.ndim != 3 or not mode.is_constant:
            return None
        if not (
            np.issubdtype(image.dtype, np.integer)
            or np.issubdtype(image.dtype, np.floating)
        ):
            return None
        if np.issubdtype(image.dtype, np.floating) and not np.all(np.isfinite(image)):
            return None
        try:
            from skimage.filters import rank
        except ImportError:
            return None
        levels = np.unique(
            np.concatenate((np.array([0], dtype=image.dtype), image.reshape(-1)))
        )
        if levels.size > np.iinfo(np.uint16).max + 1:
            return None
        codes = np.searchsorted(levels, image).astype(np.uint16)
        pad_width = int(window_size) // 2
        padded_codes = np.pad(
            codes,
            pad_width,
            mode=ScipyBoundaryMode.CONSTANT.value,
            constant_values=0,
        )
        filtered_codes = rank.median(
            padded_codes,
            footprint=np.ones((window_size, window_size, window_size), dtype=bool),
        )
        cropped_codes = filtered_codes[
            pad_width:-pad_width, pad_width:-pad_width, pad_width:-pad_width
        ]
        return levels[cropped_codes].astype(image.dtype, copy=False)

    def filter(
        self,
        image: np.ndarray,
        *,
        window_size: int,
        mode: ScipyBoundaryMode,
    ) -> np.ndarray:
        data = np.asarray(image)
        normalized_window = self.normalized_window_size(window_size)
        capture_array_fixture(
            "medianfilter_input",
            image=data,
            window_size=np.asarray(normalized_window, dtype=np.int64),
            mode=np.asarray(mode.value),
        )
        if normalized_window <= 1:
            return data
        candidates = (
            (self._vectorized_window_filter, self._rank_order_filter)
            if np.issubdtype(data.dtype, np.floating)
            else (self._rank_order_filter, self._vectorized_window_filter)
        )
        for runner in candidates:
            accelerated = runner(data, normalized_window, mode)
            if accelerated is not None:
                return accelerated
        if data.ndim == 2:
            accelerated_2d = self._opencv_filter_2d(data, normalized_window, mode)
            if accelerated_2d is not None:
                return accelerated_2d
        return scipy_median_filter(
            data, size=int(normalized_window), mode=mode.value
        ).astype(data.dtype, copy=False)

    def filter_batch(self, request: RuntimePure2DSliceBatchRequest) -> list[np.ndarray]:
        slices_2d = request.slices_2d
        kwargs = request.kwargs
        normalized_window = self.normalized_window_size(
            int(kwargs.get("window_size", 3))
        )
        if normalized_window <= 1:
            return list(slices_2d)
        mode = kwargs.get("mode", ScipyBoundaryMode.CONSTANT)
        if not isinstance(mode, ScipyBoundaryMode):
            raise TypeError("MedianFilter runtime mode must be a ScipyBoundaryMode.")
        return [
            self.filter(np.asarray(slice_2d), window_size=normalized_window, mode=mode)
            for slice_2d in slices_2d
        ]


def median_filter_backend(
    *, backend_provider: BackendProviderInput = DEFAULT_CELLPROFILER_BACKEND_SELECTION
) -> MedianFilterBackendStrategy:
    """Return the selected median-filter backend."""
    return MedianFilterBackendStrategy.for_memory_type(
        MemoryType.NUMPY, backend_provider=backend_provider
    )


@runtime_image_execution_mode(FullStackExecution)
@numpy(contract=FlexibleContract)
def medianfilter(
    image: ImagePayload,
    window_size: int = 3,
    mode: ScipyBoundaryMode = ScipyBoundaryMode.CONSTANT,
) -> np.ndarray:
    """Apply CellProfiler-compatible median filtering.

    Args:
        mode: Boundary-padding mode used where the median window crosses an image
            edge.
    """
    pixel_data = image.data
    filtered = median_filter_backend().filter(
        np.asarray(pixel_data),
        window_size=int(window_size),
        mode=mode,
    )
    return image.with_pixels(filtered)


def prepare_medianfilter() -> None:
    """Warm the median-filter module path before timed execution."""
    MedianFilterBackendStrategy.prepare_registered_family()


pure_2d_batch_executor(median_filter_backend().filter_batch)(medianfilter)
medianfilter.__arraypipe_prepare__ = prepare_medianfilter
__all__ = public_names_from_objects(
    MedianFilterBackendStrategy,
    NumpyMedianFilterBackendStrategy,
    median_filter_backend,
    medianfilter,
)
