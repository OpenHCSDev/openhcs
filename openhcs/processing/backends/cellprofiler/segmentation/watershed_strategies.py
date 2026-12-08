from __future__ import annotations

from abc import ABC, abstractmethod
from dataclasses import dataclass

import numpy as np
from metaclass_registry import AutoRegisterMeta
from metaclass_registry.strategies import EnumKeyedStrategyMixin

from openhcs.processing.backends.cellprofiler.segmentation.watershed_types import (
    WatershedComputationImages,
    WatershedDeclumpMethod,
    WatershedInputs,
    WatershedMethod,
    WatershedParameters,
    WatershedSeedMethod,
)
from openhcs.utils.numba_runtime import njit


@dataclass(frozen=True, slots=True)
class WatershedSegmentationSurface:
    watershed_input_image: np.ndarray
    seed_image: np.ndarray | None
    distance_image: np.ndarray | None
    markers: np.ndarray

    def labels(
        self,
        mask: np.ndarray,
        *,
        connectivity: int | np.ndarray = 1,
        compactness: float = 0.0,
        watershed_line: bool = False,
    ) -> np.ndarray:
        """Flood this surface, preserving the native ordering of equal costs."""
        from skimage.segmentation import watershed
        from skimage.morphology._util import (
            _offsets_to_raveled_neighbors,
            _validate_connectivity,
        )

        image = np.asarray(self.watershed_input_image)
        markers = np.asarray(self.markers)
        mask_array = np.asarray(mask, dtype=bool)
        eligible = (
            compactness == 0.0
            and not watershed_line
            and image.ndim > 0
            and image.dtype.kind in "biuf"
            and np.can_cast(image.dtype, np.float64, casting="safe")
            and markers.dtype.kind in "iu"
            and markers.dtype.isnative
            and image.shape == markers.shape == mask_array.shape
        )
        if eligible:
            values = image[mask_array]
            eligible = not values.size or (
                np.isfinite(values).all() and np.all(values == values[0])
            )
        if eligible:
            masked_markers = markers * mask_array
            if not np.can_cast(markers.dtype, np.int32, casting="safe"):
                label_range = np.iinfo(np.int32)
                eligible = (
                    masked_markers.min(initial=0) >= label_range.min
                    and masked_markers.max(initial=0) <= label_range.max
                )
        if eligible:
            mask_count = int(np.count_nonzero(mask_array))
            seed_count = int(np.count_nonzero(masked_markers))
            eligible = mask_count - seed_count + 1 <= np.iinfo(np.int32).max
        if not eligible:
            return watershed(
                self.watershed_input_image,
                self.markers,
                mask=mask,
                connectivity=connectivity,
                compactness=compactness,
                watershed_line=watershed_line,
            )
        structure, center = _validate_connectivity(image.ndim, connectivity, None)
        pad_width = [(int(p), int(p)) for p in center]
        output = np.pad(masked_markers.astype(np.int32, copy=False), pad_width)
        padded_mask = np.pad(mask_array, pad_width).ravel()
        offsets = _offsets_to_raveled_neighbors(output.shape, structure, center=center)
        seeds = np.flatnonzero(output)
        _constant_surface_watershed_numba(
            output.ravel(), padded_mask, offsets, seeds, mask_count
        )
        crop = tuple(slice(int(p), int(p) + n) for p, n in zip(center, image.shape))
        return output[crop].astype(markers.dtype, order="C", copy=True)


class WatershedSeedStrategy(
    EnumKeyedStrategyMixin[WatershedSeedMethod], ABC, metaclass=AutoRegisterMeta
):
    """Build seed labels for non-marker Watershed modes."""


    @abstractmethod
    def markers(
        self,
        seed_image: np.ndarray,
        inputs: WatershedInputs,
        parameters: WatershedParameters,
    ) -> np.ndarray:
        """Return marker labels for the supplied seed image."""


class LocalWatershedSeedStrategy(WatershedSeedStrategy):
    strategy_key = WatershedSeedMethod.LOCAL

    def markers(
        self,
        seed_image: np.ndarray,
        inputs: WatershedInputs,
        parameters: WatershedParameters,
    ) -> np.ndarray:
        from skimage.feature import peak_local_max
        from scipy.ndimage import label as ndi_label
        from skimage.morphology import binary_dilation

        coords = peak_local_max(
            seed_image,
            min_distance=parameters.min_distance,
            footprint=np.ones((parameters.footprint,) * inputs.image.ndim),
            threshold_rel=parameters.min_intensity,
            num_peaks=parameters.max_seeds if parameters.max_seeds != -1 else np.inf,
            exclude_border=False,
        )
        seeds = np.zeros(seed_image.shape, dtype=bool)
        seeds[tuple(coords.T)] = True
        seeds = binary_dilation(seeds, parameters.structuring_element)
        markers, _count = ndi_label(seeds)
        return markers.astype(np.int32, copy=False)


class RegionalWatershedSeedStrategy(WatershedSeedStrategy):
    strategy_key = WatershedSeedMethod.REGIONAL

    def markers(
        self,
        seed_image: np.ndarray,
        inputs: WatershedInputs,
        parameters: WatershedParameters,
    ) -> np.ndarray:
        del inputs
        import mahotas
        from scipy.ndimage import label as ndi_label
        from skimage.morphology import binary_dilation

        maxima_footprint = np.ones((parameters.footprint,) * seed_image.ndim)
        seeds = mahotas.regmax(seed_image, maxima_footprint)
        seeds = binary_dilation(seeds, parameters.structuring_element)
        markers, _count = ndi_label(seeds)
        return markers.astype(np.int32, copy=False)


class ConnectedComponentsWatershedSeedStrategy(WatershedSeedStrategy):
    strategy_key = WatershedSeedMethod.CONNECTED_COMPONENTS

    def markers(
        self,
        seed_image: np.ndarray,
        inputs: WatershedInputs,
        parameters: WatershedParameters,
    ) -> np.ndarray:
        del seed_image, parameters
        from scipy.ndimage import label as ndi_label

        markers, _count = ndi_label(inputs.mask)
        return markers.astype(np.int32, copy=False)


class WatershedDeclumpStrategy(
    EnumKeyedStrategyMixin[WatershedDeclumpMethod], ABC, metaclass=AutoRegisterMeta
):
    """Build the watershed priority surface for one declumping family."""


    @abstractmethod
    def priority_image(
        self, inputs: WatershedInputs, computation: WatershedComputationImages
    ) -> np.ndarray:
        """Return the skimage watershed input image."""


class ShapeWatershedDeclumpStrategy(WatershedDeclumpStrategy):
    strategy_key = WatershedDeclumpMethod.SHAPE

    def priority_image(
        self, inputs: WatershedInputs, computation: WatershedComputationImages
    ) -> np.ndarray:
        del inputs
        return computation.for_computation_priority_image()


class IntensityWatershedDeclumpStrategy(WatershedDeclumpStrategy):
    strategy_key = WatershedDeclumpMethod.INTENSITY

    def priority_image(
        self, inputs: WatershedInputs, computation: WatershedComputationImages
    ) -> np.ndarray:
        del computation
        return 1.0 - inputs.required_intensity_image()


class NoneWatershedDeclumpStrategy(WatershedDeclumpStrategy):
    strategy_key = WatershedDeclumpMethod.NONE

    def priority_image(
        self, inputs: WatershedInputs, computation: WatershedComputationImages
    ) -> np.ndarray:
        del inputs, computation
        raise ValueError("No-declump watershed should label the binary input directly.")


class WatershedMethodStrategy(
    EnumKeyedStrategyMixin[WatershedMethod], ABC, metaclass=AutoRegisterMeta
):
    """Build seed labels for one CellProfiler watershed seed source."""


    @abstractmethod
    def seed_image(
        self, inputs: WatershedInputs, computation: WatershedComputationImages
    ) -> np.ndarray | None:
        """Return the image used to derive watershed seeds."""

    def markers(
        self,
        inputs: WatershedInputs,
        computation: WatershedComputationImages,
        seed_strategy: WatershedSeedStrategy,
        parameters: WatershedParameters,
    ) -> np.ndarray:
        seed_image = self.seed_image(inputs, computation)
        if seed_image is None:
            raise ValueError(f"{type(self).__name__} did not provide a seed image.")
        return seed_strategy.markers(seed_image, inputs, parameters)


class DistanceWatershedMethodStrategy(WatershedMethodStrategy):
    strategy_key = WatershedMethod.DISTANCE

    def seed_image(
        self, inputs: WatershedInputs, computation: WatershedComputationImages
    ) -> np.ndarray:
        del inputs
        return computation.for_computation_seed_image()


class IntensityWatershedMethodStrategy(WatershedMethodStrategy):
    strategy_key = WatershedMethod.INTENSITY

    def seed_image(
        self, inputs: WatershedInputs, computation: WatershedComputationImages
    ) -> np.ndarray:
        del computation
        return inputs.required_intensity_image()


class MarkerWatershedMethodStrategy(WatershedMethodStrategy):
    strategy_key = WatershedMethod.MARKERS

    def seed_image(
        self, inputs: WatershedInputs, computation: WatershedComputationImages
    ) -> np.ndarray | None:
        del inputs, computation
        return None

    def markers(
        self,
        inputs: WatershedInputs,
        computation: WatershedComputationImages,
        seed_strategy: WatershedSeedStrategy,
        parameters: WatershedParameters,
    ) -> np.ndarray:
        del computation, seed_strategy
        return inputs.for_inputs_markers(parameters)


@njit(cache=True, nogil=True)
def _constant_surface_watershed_numba(
    output: np.ndarray,
    mask: np.ndarray,
    offsets: np.ndarray,
    seeds: np.ndarray,
    capacity: int,
) -> None:
    """Keep native seed ties, then flood the unique positive ages in FIFO order."""
    nodes = np.empty(capacity, np.intp)
    ages = np.empty(capacity, np.int64)
    queue = np.empty(capacity - seeds.size, np.intp)
    size = seeds.size
    for index in range(size):
        nodes[index] = seeds[index]
        ages[index] = 0
    tail = 0
    # Nonseed admissions must remain in the heap until every age-zero seed
    # has popped: they affect last-slot root replacement and equal-seed ties.
    for seed_number in range(seeds.size):
        node = nodes[0]
        size -= 1
        if size:
            nodes[0] = nodes[size]
            ages[0] = ages[size]
            parent = 0
            while True:
                left = parent * 2 + 1
                if left >= size:
                    break
                smallest = parent
                if ages[left] < ages[parent]:
                    smallest = left
                right = left + 1
                if right < size and ages[right] < ages[smallest]:
                    smallest = right
                if smallest == parent:
                    break
                nodes[parent], nodes[smallest] = nodes[smallest], nodes[parent]
                ages[parent], ages[smallest] = ages[smallest], ages[parent]
                parent = smallest
        for offset in offsets:
            neighbor = node + offset
            if not mask[neighbor] or output[neighbor] != 0:
                continue
            output[neighbor] = output[node]
            queue[tail] = neighbor
            age = tail + 2
            tail += 1
            child = size
            nodes[child] = neighbor
            ages[child] = age
            size += 1
            while child > 0:
                parent = (child + 1) // 2 - 1
                if ages[child] >= ages[parent]:
                    break
                nodes[parent], nodes[child] = nodes[child], nodes[parent]
                ages[parent], ages[child] = ages[child], ages[parent]
                child = parent
    # Native positive ages are unique and increase at admission. Its remaining
    # heap therefore pops in the same order as this queue, including new nodes.
    head = 0
    while head < tail:
        node = queue[head]
        head += 1
        for offset in offsets:
            neighbor = node + offset
            if not mask[neighbor] or output[neighbor] != 0:
                continue
            output[neighbor] = output[node]
            queue[tail] = neighbor
            tail += 1
