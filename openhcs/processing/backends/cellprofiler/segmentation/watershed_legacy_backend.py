from __future__ import annotations

from dataclasses import dataclass
from typing import ClassVar

import numpy as np
from arraypipe.util.numba_runtime import njit
from metaclass_registry import AutoRegisterMeta

from openhcs.processing.backends.cellprofiler.shared._backend import (
    CellProfilerBackendStrategyMixin,
    CentrosomeNumpyBackend,
    NativeNumpyBackend,
    NumbaNumpyDefaultBackend,
)
from openhcs.processing.backends.cellprofiler.shared.field_mixins import ImageMaskFieldsMixin
from skimage.morphology._util import _offsets_to_raveled_neighbors
from skimage.morphology._util import _validate_connectivity
from skimage.util import crop

NDIMAGE_CONSTANT_MODE = "constant"


class LegacyWatershedBackendStrategy(
    CellProfilerBackendStrategyMixin,
    metaclass=AutoRegisterMeta,
):
    """Legacy watershed operations keyed by OpenHCS memory type."""

    prefer_fast: ClassVar[bool]

    def validated_request(
        self,
        image: np.ndarray,
        *,
        markers: np.ndarray,
        mask: np.ndarray,
        connectivity: int | np.ndarray = 1,
    ) -> LegacyWatershedRequest:
        """Build a validated legacy watershed request for this backend family."""
        return LegacyWatershedRequest.from_inputs(
            image,
            markers=markers,
            mask=mask,
            connectivity=connectivity,
            prefer_fast=self.prefer_fast,
        )


class NumpyLegacyWatershedBackendStrategy(NativeNumpyBackend, LegacyWatershedBackendStrategy):
    """NumPy-memory reference legacy watershed backend."""

    prefer_fast = False


class CentrosomeNumpyLegacyWatershedBackendStrategy(CentrosomeNumpyBackend, NumpyLegacyWatershedBackendStrategy):
    """Centrosome provider using the absorbed CellProfiler reference semantics."""


class NumbaNumpyLegacyWatershedBackendStrategy(NumbaNumpyDefaultBackend, LegacyWatershedBackendStrategy):
    """NumPy-memory legacy watershed backend with required Numba acceleration."""

    prefer_fast = True

    def prepare_backend(self) -> None:
        image = np.arange(9, dtype=np.float64).reshape((3, 3))
        markers = np.array([[1, 0, 0], [0, 0, 2], [0, 0, 0]], dtype=np.int32)
        mask = np.ones(markers.shape, dtype=np.bool_)
        self.validated_request(
            image, markers=markers, mask=mask, connectivity=1
        ).execute()


@dataclass(frozen=True, slots=True)
class LegacyWatershedRequest(ImageMaskFieldsMixin):
    """Validated legacy watershed inputs shared across whole-volume and plane paths."""

    markers: np.ndarray
    connectivity: int | np.ndarray
    prefer_fast: bool

    @classmethod
    def from_inputs(
        cls,
        image: np.ndarray,
        *,
        markers: np.ndarray,
        mask: np.ndarray,
        connectivity: int | np.ndarray,
        prefer_fast: bool,
    ) -> LegacyWatershedRequest:
        image_array = np.asarray(image, dtype=np.float64)
        mask_array = np.asarray(mask, dtype=bool)
        marker_array = np.asarray(markers) * mask_array
        if marker_array.shape != image_array.shape:
            raise ValueError("markers must have the same shape as image")
        if mask_array.shape != image_array.shape:
            raise ValueError("mask must have the same shape as image")
        return cls(
            image=image_array,
            markers=marker_array,
            mask=mask_array,
            connectivity=connectivity,
            prefer_fast=prefer_fast,
        )

    def plane(self, plane_index: int) -> LegacyWatershedRequest:
        image_planes = self.image.reshape((-1, *self.image.shape[-2:]))
        marker_planes = self.markers.reshape((-1, *self.markers.shape[-2:]))
        mask_planes = self.mask.reshape((-1, *self.mask.shape[-2:]))
        return type(self)(
            image=image_planes[plane_index],
            markers=marker_planes[plane_index],
            mask=mask_planes[plane_index],
            connectivity=self.connectivity,
            prefer_fast=self.prefer_fast,
        )

    def execute(self) -> np.ndarray:
        """Execute the validated legacy watershed request."""

        if self.is_planewise:
            return self.execute_planewise()
        connectivity_array, offset = _validate_connectivity(
            self.image.ndim, self.connectivity, None
        )
        pad_width = [(int(width), int(width)) for width in offset]
        padded_image = np.pad(self.image, pad_width, mode=NDIMAGE_CONSTANT_MODE)
        padded_mask = np.pad(
            self.mask.astype(np.bool_, copy=False),
            pad_width,
            mode=NDIMAGE_CONSTANT_MODE,
        ).ravel()
        output = np.pad(
            self.markers.astype(np.int32, copy=False),
            pad_width,
            mode=NDIMAGE_CONSTANT_MODE,
        )
        raveled_runner = (
            _legacy_watershed_raveled_numba
            if self.prefer_fast
            else _legacy_watershed_raveled_python
        )
        raveled_runner(
            padded_image.ravel(),
            padded_mask,
            output.ravel(),
            _offsets_to_raveled_neighbors(
                padded_image.shape, connectivity_array, center=offset
            ).astype(np.int64, copy=False),
            np.flatnonzero(output).astype(np.int64, copy=False),
        )
        return crop(output, pad_width, copy=True)

    @property
    def is_planewise(self) -> bool:
        if self.image.ndim <= 2:
            return False
        if np.isscalar(self.connectivity):
            return False
        return np.asarray(self.connectivity).ndim == 2

    def execute_planewise(self) -> np.ndarray:
        output = np.empty(self.markers.shape, dtype=np.int32)
        output_planes = output.reshape((-1, *output.shape[-2:]))
        for plane_index in range(output_planes.shape[0]):
            output_planes[plane_index] = self.plane(plane_index).execute()
        return output


def _legacy_watershed_raveled_python(
    image_flat: np.ndarray,
    mask_flat: np.ndarray,
    output_flat: np.ndarray,
    neighbor_offsets: np.ndarray,
    marker_locations: np.ndarray,
) -> None:
    """Pure-Python reference legacy watershed matching _legacy_watershed_raveled_numba."""
    values: list[float] = []
    ages: list[int] = []
    indexes: list[int] = []

    def _less(left: int, right: int) -> bool:
        if values[left] != values[right]:
            return values[left] < values[right]
        return ages[left] < ages[right]

    def _swap(left: int, right: int) -> None:
        values[left], values[right] = values[right], values[left]
        ages[left], ages[right] = ages[right], ages[left]
        indexes[left], indexes[right] = indexes[right], indexes[left]

    def _push(value: float, entry_age: int, index: int) -> None:
        values.append(value)
        ages.append(entry_age)
        indexes.append(index)
        position = len(values) - 1
        while position > 0:
            parent = (position - 1) // 2
            if not _less(position, parent):
                break
            _swap(position, parent)
            position = parent

    def _pop() -> int:
        index = indexes[0]
        if len(values) == 1:
            values.pop()
            ages.pop()
            indexes.pop()
            return index
        values[0] = values.pop()
        ages[0] = ages.pop()
        indexes[0] = indexes.pop()
        size = len(values)
        position = 0
        while True:
            left = position * 2 + 1
            if left >= size:
                break
            right = left + 1
            smallest = right if right < size and _less(right, left) else left
            if not _less(smallest, position):
                break
            _swap(position, smallest)
            position = smallest
        return index

    for marker_location in marker_locations:
        location = int(marker_location)
        _push(float(image_flat[location]), 0, location)
    age = 1
    while values:
        index = _pop()
        label = int(output_flat[index])
        if label == 0:
            raise RuntimeError("Legacy watershed heap entry lost its label.")
        for offset_value in neighbor_offsets:
            neighbor_index = int(index + offset_value)
            if not mask_flat[neighbor_index] or output_flat[neighbor_index] != 0:
                continue
            output_flat[neighbor_index] = label
            age += 1
            _push(float(image_flat[neighbor_index]), age, neighbor_index)


@njit(cache=True)
def _heap_item_less(
    left_value: float, left_age: int, right_value: float, right_age: int
) -> bool:
    if left_value != right_value:
        return left_value < right_value
    return left_age < right_age


@njit(cache=True)
def _heap_swap(
    heap_arrays: tuple[np.ndarray, np.ndarray, np.ndarray], left: int, right: int
) -> None:
    values, ages, indexes = heap_arrays
    value = values[left]
    age = ages[left]
    index = indexes[left]
    values[left] = values[right]
    ages[left] = ages[right]
    indexes[left] = indexes[right]
    values[right] = value
    ages[right] = age
    indexes[right] = index


@njit(cache=True)
def _heap_push(
    heap_arrays: tuple[np.ndarray, np.ndarray, np.ndarray],
    size: int,
    value: float,
    age: int,
    index: int,
) -> int:
    values, ages, indexes = heap_arrays
    values[size] = value
    ages[size] = age
    indexes[size] = index
    size += 1
    position = size - 1
    while position > 0:
        parent = (position - 1) // 2
        if not _heap_item_less(
            values[position], ages[position], values[parent], ages[parent]
        ):
            break
        _heap_swap(heap_arrays, position, parent)
        position = parent
    return size


@njit(cache=True)
def _heap_pop(
    heap_arrays: tuple[np.ndarray, np.ndarray, np.ndarray], size: int
) -> tuple[int, float, int, int]:
    values, ages, indexes = heap_arrays
    value = values[0]
    age = ages[0]
    index = indexes[0]
    size -= 1
    if size > 0:
        values[0] = values[size]
        ages[0] = ages[size]
        indexes[0] = indexes[size]
        position = 0
        while True:
            left = position * 2 + 1
            right = left + 1
            if left >= size:
                break
            smallest = left
            if right < size and _heap_item_less(
                values[right], ages[right], values[left], ages[left]
            ):
                smallest = right
            if not _heap_item_less(
                values[smallest], ages[smallest], values[position], ages[position]
            ):
                break
            _heap_swap(heap_arrays, position, smallest)
            position = smallest
    return (size, value, age, index)


@njit(cache=True)
def _legacy_watershed_raveled_numba(
    image_flat: np.ndarray,
    mask_flat: np.ndarray,
    output_flat: np.ndarray,
    neighbor_offsets: np.ndarray,
    marker_locations: np.ndarray,
) -> None:
    capacity = output_flat.size
    heap_values = np.empty(capacity, dtype=np.float64)
    heap_ages = np.empty(capacity, dtype=np.int64)
    heap_indexes = np.empty(capacity, dtype=np.int64)
    heap_arrays = (heap_values, heap_ages, heap_indexes)
    heap_size = 0
    for marker_location in marker_locations:
        location = int(marker_location)
        heap_size = _heap_push(
            heap_arrays, heap_size, float(image_flat[location]), 0, location
        )
    age = 1
    while heap_size > 0:
        heap_size, _value, _entry_age, index = _heap_pop(heap_arrays, heap_size)
        label = int(output_flat[index])
        if label == 0:
            raise RuntimeError("Legacy watershed heap entry lost its label.")
        for offset_value in neighbor_offsets:
            neighbor_index = int(index + offset_value)
            if not mask_flat[neighbor_index] or output_flat[neighbor_index] != 0:
                continue
            output_flat[neighbor_index] = label
            age += 1
            heap_size = _heap_push(
                heap_arrays,
                heap_size,
                float(image_flat[neighbor_index]),
                age,
                neighbor_index,
            )
