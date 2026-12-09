from __future__ import annotations

from abc import ABC
from collections.abc import Callable, Sequence
from dataclasses import dataclass

import numpy as np

from openhcs.core.util.numba_runtime import njit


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
        cls,
        pixel_stack: np.ndarray,
        slice_masks: Sequence[np.ndarray | None],
        sigma: float,
    ) -> np.ndarray:
        return np.stack(
            [
                cls(pixel_stack[index], slice_masks[index], sigma).apply()
                for index in range(pixel_stack.shape[0])
            ],
            axis=0,
        )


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


def _native_median_filter(
    image: np.ndarray,
    mask_array: np.ndarray,
    radius: float,
) -> np.ndarray:
    from skimage.filters.rank import percentile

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


def _native_circular_average_filter(
    image: np.ndarray,
    radius: float,
    mask_array: np.ndarray,
) -> np.ndarray:
    from scipy.ndimage import convolve

    image_array = np.ascontiguousarray(image, dtype=np.float64)
    kernel = _circular_average_kernel(radius)
    output = convolve(
        np.where(mask_array, image_array, 0.0),
        kernel,
        mode="constant",
        cval=0.0,
    )
    output[~mask_array] = image_array[~mask_array]
    return output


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
    image: np.ndarray, mask: np.ndarray, clip: bool
) -> np.ndarray:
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
