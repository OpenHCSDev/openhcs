from __future__ import annotations

from abc import abstractmethod

import numpy as np
from metaclass_registry import AutoRegisterMeta

from openhcs.core.util.numba_runtime import njit
from openhcs.processing.backends.cellprofiler.shared._backend import (
    CellProfilerBackendStrategyMixin,
    NativeNumpyBackend,
    NumbaNumpyDefaultBackend,
)

ObjectIntensityCrops = tuple[np.ndarray, tuple[np.ndarray, ...]]


class ObjectTextureCropBackendStrategy(
    CellProfilerBackendStrategyMixin,
    metaclass=AutoRegisterMeta,
):
    """Extract masked object intensity crops for texture measurement."""


    @abstractmethod
    def object_intensity_crops(
        self, image: np.ndarray, labels: np.ndarray
    ) -> ObjectIntensityCrops:
        """Return positive object labels and CP-style masked intensity crops."""


class HaralickTextureBackendStrategy(
    CellProfilerBackendStrategyMixin,
    metaclass=AutoRegisterMeta,
):
    """Compute CP-compatible 2-D Haralick feature matrices."""


    @abstractmethod
    def haralick_features(
        self, pixel_data: np.ndarray, *, scale: int, ignore_zeros: bool
    ) -> np.ndarray:
        """Return one Haralick feature row per 2-D direction."""


class NumbaNumpyObjectTextureCropBackendStrategy(NumbaNumpyDefaultBackend, ObjectTextureCropBackendStrategy):
    """Numba-accelerated NumPy backend for object texture crop extraction."""
    def prepare_backend(self) -> None:
        image = np.arange(9, dtype=np.float64).reshape((3, 3))
        labels = np.array([[0, 1, 1], [0, 1, 0], [2, 2, 0]], dtype=np.int64)
        self.object_intensity_crops(image, labels)

    def object_intensity_crops(
        self, image: np.ndarray, labels: np.ndarray
    ) -> ObjectIntensityCrops:
        image_array = np.asarray(image)
        labels_array = np.asarray(labels)
        if image_array.ndim != 2 or labels_array.ndim != 2:
            raise NotImplementedError(
                "Numba texture crop backend currently supports 2-D NumPy planes."
            )
        if image_array.shape != labels_array.shape:
            raise ValueError(
                f"Texture image and labels must have identical shapes; got {image_array.shape!r} and {labels_array.shape!r}."
            )
        object_labels, boxes = _object_bounding_boxes_numba(
            np.ascontiguousarray(labels_array, dtype=np.int64)
        )
        crops: list[np.ndarray] = []
        for index, object_label in enumerate(object_labels):
            y0, y1, x0, x1 = boxes[index]
            label_crop = labels_array[y0:y1, x0:x1]
            intensity_crop = np.asarray(image_array[y0:y1, x0:x1]).copy()
            intensity_crop[label_crop != object_label] = 0
            crops.append(intensity_crop)
        return (object_labels.astype(np.int64, copy=False), tuple(crops))


class NumbaNumpyHaralickTextureBackendStrategy(NumbaNumpyDefaultBackend, HaralickTextureBackendStrategy):
    """Numba implementation of mahotas' default 2-D Haralick semantics."""
    def prepare_backend(self) -> None:
        image = np.arange(25, dtype=np.int64).reshape((5, 5))
        self.haralick_features(image, scale=1, ignore_zeros=False)

    def haralick_features(
        self, pixel_data: np.ndarray, *, scale: int, ignore_zeros: bool
    ) -> np.ndarray:
        pixel_array = np.ascontiguousarray(pixel_data)
        if pixel_array.ndim != 2:
            raise ValueError("Haralick texture backend expects a 2-D image plane.")
        if scale < 1:
            raise ValueError(f"Haralick texture scale must be positive, got {scale}.")
        if pixel_array.shape[0] <= scale or pixel_array.shape[1] <= scale:
            return np.zeros((4, 13), dtype=np.float64)
        cooccurrence_matrices = _haralick_2d_cooccurrence_matrices_numba(
            pixel_array.astype(np.int64, copy=False), int(scale)
        )
        return _haralick_features_numba(cooccurrence_matrices, ignore_zeros)


class NativeNumpyHaralickTextureBackendStrategy(NativeNumpyBackend, HaralickTextureBackendStrategy):
    """Explicit mahotas backend used as the native reference implementation."""
    def haralick_features(
        self, pixel_data: np.ndarray, *, scale: int, ignore_zeros: bool
    ) -> np.ndarray:
        import mahotas.features as mahotas_features

        return np.asarray(
            mahotas_features.haralick(
                np.asarray(pixel_data), distance=scale, ignore_zeros=ignore_zeros
            ),
            dtype=np.float64,
        )


@njit(cache=True)
def _max_value_2d_numba(values: np.ndarray) -> int:
    height, width = values.shape
    max_value = 0
    for y in range(height):
        for x in range(width):
            value = values[y, x]
            if value > max_value:
                max_value = value
    return max_value


@njit(cache=True)
def _object_bounding_boxes_numba(labels: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    height, width = labels.shape
    max_label = _max_value_2d_numba(labels)
    min_y = np.full(max_label + 1, height, dtype=np.int64)
    min_x = np.full(max_label + 1, width, dtype=np.int64)
    max_y = np.full(max_label + 1, -1, dtype=np.int64)
    max_x = np.full(max_label + 1, -1, dtype=np.int64)
    for y in range(height):
        for x in range(width):
            label = labels[y, x]
            if label <= 0:
                continue
            if y < min_y[label]:
                min_y[label] = y
            if x < min_x[label]:
                min_x[label] = x
            if y > max_y[label]:
                max_y[label] = y
            if x > max_x[label]:
                max_x[label] = x
    object_count = 0
    for label in range(1, max_label + 1):
        if max_y[label] >= 0:
            object_count += 1
    object_labels = np.empty(object_count, dtype=np.int64)
    boxes = np.empty((object_count, 4), dtype=np.int64)
    index = 0
    for label in range(1, max_label + 1):
        if max_y[label] < 0:
            continue
        object_labels[index] = label
        boxes[index, 0] = min_y[label]
        boxes[index, 1] = max_y[label] + 1
        boxes[index, 2] = min_x[label]
        boxes[index, 3] = max_x[label] + 1
        index += 1
    return (object_labels, boxes)


@njit(cache=True)
def _haralick_2d_cooccurrence_matrices_numba(
    image: np.ndarray, distance: int
) -> np.ndarray:
    height, width = image.shape
    max_value = _max_value_2d_numba(image)
    gray_count = max_value + 1
    matrices = np.zeros((4, gray_count, gray_count), dtype=np.int32)
    deltas_y = np.array((0, 1, 1, 1), dtype=np.int64)
    deltas_x = np.array((1, 1, 0, -1), dtype=np.int64)
    for direction in range(4):
        cmat = matrices[direction]
        dy = deltas_y[direction] * distance
        dx = deltas_x[direction] * distance
        for y in range(height):
            yy = y + dy
            if yy < 0 or yy >= height:
                continue
            for x in range(width):
                xx = x + dx
                if xx < 0 or xx >= width:
                    continue
                a = image[y, x]
                b = image[yy, xx]
                cmat[a, b] += 1
                cmat[b, a] += 1
    return matrices


@njit(cache=True)
def _haralick_entropy_numba(values: np.ndarray) -> float:
    """Compute base-two entropy with zero-probability terms excluded."""
    result = 0.0
    for p in values.flat:
        if p > 0:
            result -= p * np.log2(p)
    return result


@njit(cache=True)
def _haralick_features_numba(cmats: np.ndarray, ignore_zeros: bool) -> np.ndarray:
    """Compute the thirteen default mahotas features without Python array setup.

    No fastmath: preserve the formulas and compare within the CP numerical policy.
    Difference variance is VAR[P(|x-y|)], as in mahotas defaults.
    """
    directions, n, _ = cmats.shape
    result = np.zeros((directions, 13), np.float64)
    for d in range(directions):
        total = 0
        for i in range(n):
            for j in range(n):
                if not ignore_zeros or (i and j):
                    total += cmats[d, i, j]
        if total == 0:
            raise ValueError(
                "mahotas.haralick_features: the input is empty. Cannot compute features!\nThis can happen if you are using `ignore_zeros`"
            )
        p = np.zeros((n, n), np.float64)
        px = np.zeros(n, np.float64)
        py = np.zeros(n, np.float64)
        plus = np.zeros(2 * n, np.float64)
        minus = np.zeros(n, np.float64)
        asm = 0.0
        ij = 0.0
        inverse = 0.0
        for i in range(n):
            for j in range(n):
                if ignore_zeros and (i == 0 or j == 0):
                    continue
                value = cmats[d, i, j] / float(total)
                p[i, j] = value
                px[j] += value
                py[i] += value
                plus[i + j] += value
                minus[abs(i - j)] += value
                asm += value * value
                ij += i * j * value
                inverse += value / (1.0 + (i - j) * (i - j))
        ux = 0.0
        uy = 0.0
        xx = 0.0
        yy = 0.0
        contrast = 0.0
        sum_average = 0.0
        sum_square = 0.0
        for i in range(n):
            ux += px[i] * i
            uy += py[i] * i
            xx += px[i] * i * i
            yy += py[i] * i * i
            contrast += minus[i] * i * i
        for i in range(2 * n):
            sum_average += plus[i] * i
            sum_square += plus[i] * i * i
        vx = xx - ux * ux
        vy = yy - uy * uy
        sx = np.sqrt(vx)
        sy = np.sqrt(vy)
        result[d, 0] = asm
        result[d, 1] = contrast
        result[d, 2] = (
            1.0 if sx == 0.0 or sy == 0.0 else (1.0 / sx / sy) * (ij - ux * uy)
        )
        result[d, 3] = vx
        result[d, 4] = inverse
        result[d, 5] = sum_average
        result[d, 6] = sum_square - sum_average * sum_average
        result[d, 7] = _haralick_entropy_numba(plus)
        result[d, 8] = _haralick_entropy_numba(p)
        result[d, 9] = np.var(minus)
        result[d, 10] = _haralick_entropy_numba(minus)
        hx = _haralick_entropy_numba(px)
        hy = _haralick_entropy_numba(py)
        hxy1 = 0.0
        hxy2 = 0.0
        for i in range(n):
            for j in range(n):
                cross = px[i] * py[j]
                if cross > 0:
                    logarithm = np.log2(cross)
                    hxy1 -= p[i, j] * logarithm
                    hxy2 -= cross * logarithm
        divisor = max(hx, hy)
        result[d, 11] = (
            (result[d, 8] - hxy1) if divisor == 0.0 else (result[d, 8] - hxy1) / divisor
        )
        result[d, 12] = np.sqrt(max(0.0, 1.0 - np.exp(-2.0 * (hxy2 - result[d, 8]))))
    return result
