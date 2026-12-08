from __future__ import annotations

from dataclasses import dataclass

import numpy as np
from arraybridge.types import MemoryType
from metaclass_registry import AutoRegisterMeta

from openhcs._presence import OptionalPresence
from openhcs.processing.backends.cellprofiler.morphology_family.morphology_types import MorphologyBackendStrategy
from openhcs.processing.backends.cellprofiler.shared._backend import (
    CellProfilerBackendStrategyMixin,
    LegacyFastNumpyBackend,
    NativeBackendProvider,
    NumbaNumpyBackend,
)
from openhcs.processing.backends.cellprofiler.shared.label_geometry import (
    CellProfilerLabelHull,
    _cellprofiler_column_envelope_vertices_numba,
)
from openhcs.processing.backends.cellprofiler.shared.worm_geometry import (
    _cellprofiler_line_points,
    _fill_cellprofiler_line_points_numba,
)
from openhcs.utils.numba_runtime import njit


class ConvexHullSmoothingBackendStrategy(
    CellProfilerBackendStrategyMixin,
    metaclass=AutoRegisterMeta,
):
    """Convex-hull illumination smoothing keyed by OpenHCS memory/provider."""

    def smooth_background_plane(
        self,
        pixel_data: np.ndarray,
        *,
        mask: np.ndarray | None,
        filter_size: float,
        morphology: MorphologyBackendStrategy,
    ) -> np.ndarray:
        """Return a smoothed illumination background plane."""
        del filter_size
        return _native_exact_level_set_convex_hull_smoothing(
            np.asarray(pixel_data, dtype=np.float32),
            mask,
            morphology,
        )


class LegacyFastNumpyConvexHullSmoothingBackendStrategy(
    LegacyFastNumpyBackend,
    ConvexHullSmoothingBackendStrategy,
):
    """Fast CP3-compatible convex-hull smoothing for NumPy planes."""

    def smooth_background_plane(
        self,
        pixel_data: np.ndarray,
        *,
        mask: np.ndarray | None,
        filter_size: float,
        morphology: MorphologyBackendStrategy,
    ) -> np.ndarray:
        del morphology
        from scipy.ndimage import grey_dilation, grey_erosion, maximum_filter

        image = np.asarray(pixel_data, dtype=np.float32)
        if image.ndim != 2:
            raise NotImplementedError(
                f"Legacy-fast convex-hull smoothing currently supports 2-D NumPy planes, got shape {image.shape!r}."
            )
        result = grey_dilation(
            maximum_filter(grey_erosion(image, size=3), size=max(1, int(filter_size))),
            size=3,
        )
        for present_mask in OptionalPresence.from_optional(mask):
            result = np.asarray(result, dtype=np.float32)
            result[~np.asarray(present_mask, dtype=bool)] = 0
        return result.astype(np.float32, copy=False)


class ExactLevelSetNumpyConvexHullSmoothingBackendStrategy(
    NumbaNumpyBackend,
    ConvexHullSmoothingBackendStrategy,
):
    """Numba-accelerated level-set convex-hull reconstruction."""

    def prepare_backend(self) -> None:
        """Compile exact convex-hull smoothing kernels during compiler preparation."""
        image = np.linspace(0.0, 1.0, 32 * 32, dtype=np.float32).reshape((32, 32))
        mask = np.ones(image.shape, dtype=np.bool_)
        morphology = MorphologyBackendStrategy.for_memory_type()
        self.smooth_background_plane(
            image, mask=mask, filter_size=3, morphology=morphology
        )
        _cellprofiler_convex_hull_transform(np.asfortranarray(image), mask)
        endpoints = np.array([0, 3], dtype=int)
        _cellprofiler_line_points(endpoints, endpoints, endpoints[::-1], endpoints)
        CellProfilerLabelHull.from_labels(
            (image > 0.5).astype(np.int32), np.array([1], dtype=np.int32)
        ).vertices()


class NativeExactLevelSetNumpyConvexHullSmoothingBackendStrategy(
    ConvexHullSmoothingBackendStrategy
):
    """Reference exact level-set convex-hull reconstruction for NumPy planes."""

    memory_type = MemoryType.NUMPY
    backend_provider = NativeBackendProvider
    is_default_backend = True


def _native_exact_level_set_convex_hull_smoothing(
    image: np.ndarray, mask: np.ndarray | None, morphology: MorphologyBackendStrategy
) -> np.ndarray:
    if image.ndim != 2:
        raise NotImplementedError(
            f"Native exact convex-hull smoothing currently supports 2-D NumPy planes, got shape {image.shape!r}."
        )
    for present_mask in OptionalPresence.from_optional(mask):
        valid_mask = np.asarray(present_mask, dtype=bool)
        break
    else:
        valid_mask = np.ones(image.shape, dtype=bool)
    if valid_mask.shape != image.shape:
        raise ValueError(
            f"Convex-hull smoothing requires a mask matching the 2-D image plane, got mask {valid_mask.shape!r} for image {image.shape!r}."
        )
    if not np.any(valid_mask):
        return np.zeros(image.shape, dtype=np.float32)
    grey_morphology = CellProfilerMaskedGreyMorphology.for_convex_hull(morphology)
    eroded = grey_morphology.erode(image, valid_mask)
    output = _cellprofiler_convex_hull_transform(eroded, valid_mask)
    return grey_morphology.dilate(output, valid_mask).astype(image.dtype, copy=False)


def _cellprofiler_convex_hull_transform(
    image: np.ndarray,
    mask: np.ndarray | None = None,
    *,
    levels: int = 256,
) -> np.ndarray:
    """Apply Centrosome's quantized pixel-center convex-hull transform."""
    image_array = np.asarray(image)
    valid_mask = (
        np.ones(image_array.shape, dtype=bool)
        if mask is None
        else np.asarray(mask, dtype=bool)
    )
    valid_values = image_array[valid_mask]
    if valid_values.size == 0:
        return np.zeros(image_array.shape, dtype=image_array.dtype)
    minimum = np.min(valid_values)
    maximum = np.max(valid_values)
    if minimum == maximum:
        return image_array.copy()

    scale = minimum + np.arange(levels, dtype=image_array.dtype) * (
        maximum - minimum
    ) / float(levels - 1)
    scaled = (image_array - minimum) * (levels - 1) / (maximum - minimum)
    scaled[~valid_mask] = 0
    if levels > 16:
        rough = _cellprofiler_convex_hull_transform(
            np.floor(scaled),
            levels=int(np.sqrt(levels)),
        )
        scaled = np.maximum(scaled, rough)
    scaled = scaled.astype(np.int32)
    output_levels = _incremental_quantized_hulls_numba(scaled)
    return scale[output_levels]


@njit(cache=True, inline="always")
def _next_unpainted_column_row_numba(
    successor: np.ndarray, row: int, column: int
) -> int:
    """Find the next unpainted row, compressing already-painted column runs."""
    while successor[row, column] != row:
        following = successor[row, column]
        successor[row, column] = successor[following, column]
        row = following
    return row


@njit(cache=True)
def _paint_column_envelope_level_numba(
    vertices: np.ndarray,
    vertex_count: int,
    output: np.ndarray,
    successor: np.ndarray,
    level: int,
    line_rows: np.ndarray,
    line_columns: np.ndarray,
) -> None:
    """Fill each column enclosed by the canonical CP rasterized hull edges."""
    width = output.shape[1]
    low = np.full(width, np.iinfo(np.int64).max, np.int64)
    high = np.full(width, np.iinfo(np.int64).min, np.int64)
    for segment in range(vertex_count):
        following = (segment + 1) % vertex_count
        count = _fill_cellprofiler_line_points_numba(
            vertices[segment, 0],
            vertices[segment, 1],
            vertices[following, 0],
            vertices[following, 1],
            line_rows,
            line_columns,
            0,
        )
        for position in range(count):
            column = line_columns[position]
            row = line_rows[position]
            low[column] = min(low[column], row)
            high[column] = max(high[column], row)
    for column in range(width):
        if low[column] == np.iinfo(np.int64).max:
            continue
        row = _next_unpainted_column_row_numba(successor, low[column], column)
        while row <= high[column]:
            output[row, column] = level
            successor[row, column] = _next_unpainted_column_row_numba(
                successor, row + 1, column
            )
            row = successor[row, column]


@njit(cache=True)
def _incremental_quantized_hulls_numba(scaled: np.ndarray) -> np.ndarray:
    """Reuse cumulative column extrema for descending quantized level sets."""
    height, width = scaled.shape
    flat = scaled.ravel()
    minimum_code = np.int64(np.min(flat))
    span = np.int64(np.max(flat)) - minimum_code + 1
    # Bound dense indexing by the pixel domain; arbitrary sparse int32 codes
    # retain the observed-code calculation without allocating across their range.
    dense = span <= flat.size
    if dense:
        histogram = np.zeros(span, np.int64)
        observed_count = 0
        for value in flat:
            histogram[np.int64(value) - minimum_code] += 1
        for count in histogram:
            if count:
                observed_count += 1
        levels = np.empty(observed_count, np.int32)
        counts = np.empty(observed_count, np.int64)
        lookup = np.empty(span, np.int64)
        index = 0
        for code in range(span):
            if histogram[code]:
                levels[index] = minimum_code + code
                counts[index] = histogram[code]
                lookup[code] = index
                index += 1
    else:
        levels = np.unique(flat)
        counts = np.zeros(levels.size, np.int64)
        lookup = np.empty(0, np.int64)
        for value in flat:
            counts[np.searchsorted(levels, value)] += 1
    offsets = np.zeros(levels.size + 1, np.int64)
    for index in range(levels.size):
        offsets[index + 1] = offsets[index] + counts[index]
    cursors = offsets.copy()
    positions = np.empty(flat.size, np.int64)
    for position in range(flat.size):
        index = (
            lookup[np.int64(flat[position]) - minimum_code]
            if dense
            else np.searchsorted(levels, flat[position])
        )
        positions[cursors[index]] = position
        cursors[index] += 1
    row_minimum = np.full(width, np.iinfo(np.int64).max, np.int64)
    row_maximum = np.full(width, np.iinfo(np.int64).min, np.int64)
    vertices = np.empty((width * 2, 2), np.int64)
    line_rows = np.empty(max(height, width), np.int64)
    line_columns = np.empty(line_rows.size, np.int64)
    output = np.full((height, width), levels[0], np.int32)
    successor = np.empty((height + 1, width), np.int64)
    for row in range(height + 1):
        for column in range(width):
            successor[row, column] = row
    for level_index in range(levels.size - 1, 0, -1):
        changed = False
        for cursor in range(offsets[level_index], offsets[level_index + 1]):
            position = positions[cursor]
            row, column = position // width, position % width
            if row < row_minimum[column]:
                row_minimum[column] = row
                changed = True
            if row > row_maximum[column]:
                row_maximum[column] = row
                changed = True
        if changed:
            vertex_count = _cellprofiler_column_envelope_vertices_numba(
                row_minimum, row_maximum, 0, vertices
            )
            _paint_column_envelope_level_numba(
                vertices,
                vertex_count,
                output,
                successor,
                levels[level_index],
                line_rows,
                line_columns,
            )
    return output


@dataclass(frozen=True, slots=True)
class CellProfilerMaskedGreyMorphology:
    """CellProfiler masked grey morphology semantics for convex-hull smoothing."""

    footprint: np.ndarray

    @classmethod
    def for_convex_hull(
        cls, morphology: MorphologyBackendStrategy
    ) -> CellProfilerMaskedGreyMorphology:
        """Build CP's radius-2 disk morphology for convex-hull smoothing."""
        return cls(np.asarray(morphology.disk_footprint(2), dtype=bool))

    def erode(self, image: np.ndarray, mask: np.ndarray) -> np.ndarray:
        """Match centrosome.cpmorphology.grey_erosion masking semantics."""
        from scipy import ndimage as ndi

        radius = self._padding_radius()
        padded = np.ones(np.asarray(image.shape) + radius * 2, dtype=image.dtype)
        core = self._core_slice(image, radius)
        padded[core] = image
        padded_core = padded[core]
        padded_core[~mask] = 1
        eroded = ndi.grey_erosion(padded, footprint=self.footprint)[core]
        return self._restore_masked_pixels(eroded, image, mask)

    def dilate(self, image: np.ndarray, mask: np.ndarray) -> np.ndarray:
        """Match centrosome.cpmorphology.grey_dilation masking semantics."""
        from scipy import ndimage as ndi

        radius = self._padding_radius()
        padded = np.zeros(np.asarray(image.shape) + radius * 2, dtype=image.dtype)
        core = self._core_slice(image, radius)
        padded[core] = image
        padded_core = padded[core]
        padded_core[~mask] = 0
        dilated = ndi.grey_dilation(padded, footprint=self.footprint)[core]
        return self._restore_masked_pixels(dilated, image, mask)

    def _padding_radius(self) -> int:
        return max(1, int(np.ceil(np.max(np.asarray(self.footprint.shape)) / 2 - 0.5)))

    @staticmethod
    def _core_slice(image: np.ndarray, radius: int) -> tuple[slice, ...]:
        return tuple((slice(radius, -radius) for _axis in image.shape))

    @staticmethod
    def _restore_masked_pixels(
        morphed: np.ndarray, image: np.ndarray, mask: np.ndarray
    ) -> np.ndarray:
        result = np.asarray(morphed, dtype=np.float64)
        result[~mask] = image[~mask]
        return result
