from __future__ import annotations

from functools import lru_cache

import numpy as np

from openhcs.core.util.numba_runtime import njit


def _prepare_polynomial_image(pixel_data: np.ndarray) -> np.ndarray:
    image = np.ascontiguousarray(pixel_data, dtype=np.float64)
    if image.ndim != 2:
        raise NotImplementedError(
            f"Fit-polynomial illumination smoothing currently supports 2-D NumPy planes, got shape {image.shape!r}."
        )
    return image


def _solve_and_evaluate_polynomial_surface(
    image: np.ndarray, gram: np.ndarray, rhs: np.ndarray
) -> np.ndarray:
    coeffs = np.linalg.lstsq(gram, rhs, rcond=None)[0]
    return _evaluate_polynomial_surface_numba(
        image.shape[0], image.shape[1], np.ascontiguousarray(coeffs, dtype=np.float64)
    )


def fit_polynomial_surface_unmasked(pixel_data: np.ndarray) -> np.ndarray:
    """Fit CP's quadratic illumination surface across all pixels."""
    image = _prepare_polynomial_image(pixel_data)
    gram = fit_polynomial_unmasked_gram(image.shape[0], image.shape[1])
    rhs = _fit_polynomial_unmasked_rhs_numba(image)
    return _solve_and_evaluate_polynomial_surface(image, gram, rhs)


def fit_polynomial_surface_masked(
    pixel_data: np.ndarray, mask: np.ndarray
) -> np.ndarray:
    """Fit CP's quadratic illumination surface over a boolean mask."""
    image = _prepare_polynomial_image(pixel_data)
    mask_array = np.ascontiguousarray(mask, dtype=np.bool_)
    if mask_array.shape != image.shape:
        raise ValueError(
            f"Fit-polynomial illumination mask must match the image shape; got mask {mask_array.shape!r} for image {image.shape!r}."
        )
    gram, rhs = _fit_polynomial_normal_equations_numba(image, mask_array, True)
    return _solve_and_evaluate_polynomial_surface(image, gram, rhs)


@lru_cache(maxsize=16)
def fit_polynomial_unmasked_gram(height: int, width: int) -> np.ndarray:
    return _fit_polynomial_unmasked_gram_numba(int(height), int(width))


@njit(cache=True)
def _fit_polynomial_unmasked_gram_numba(height: int, width: int) -> np.ndarray:
    gram = np.zeros((6, 6), dtype=np.float64)
    features = np.empty(6, dtype=np.float64)
    for row in range(height):
        y_value = row / height - 0.5
        y2 = y_value * y_value
        for col in range(width):
            x_value = col / width - 0.5
            features[0] = x_value * x_value
            features[1] = y2
            features[2] = x_value * y_value
            features[3] = x_value
            features[4] = y_value
            features[5] = 1.0
            for i in range(6):
                for j in range(6):
                    gram[i, j] += features[i] * features[j]
    return gram


@njit(cache=True)
def _fit_polynomial_unmasked_rhs_numba(pixel_data: np.ndarray) -> np.ndarray:
    height, width = pixel_data.shape
    rhs = np.zeros(6, dtype=np.float64)
    for row in range(height):
        y_value = row / height - 0.5
        y2 = y_value * y_value
        for col in range(width):
            x_value = col / width - 0.5
            value = pixel_data[row, col]
            rhs[0] += x_value * x_value * value
            rhs[1] += y2 * value
            rhs[2] += x_value * y_value * value
            rhs[3] += x_value * value
            rhs[4] += y_value * value
            rhs[5] += value
    return rhs


@njit(cache=True)
def _fit_polynomial_normal_equations_numba(
    pixel_data: np.ndarray, mask: np.ndarray, has_mask: bool
) -> tuple[np.ndarray, np.ndarray]:
    height, width = pixel_data.shape
    gram = np.zeros((6, 6), dtype=np.float64)
    rhs = np.zeros(6, dtype=np.float64)
    features = np.empty(6, dtype=np.float64)
    for row in range(height):
        y_value = row / height - 0.5
        y2 = y_value * y_value
        for col in range(width):
            if has_mask and (not mask[row, col]):
                continue
            x_value = col / width - 0.5
            features[0] = x_value * x_value
            features[1] = y2
            features[2] = x_value * y_value
            features[3] = x_value
            features[4] = y_value
            features[5] = 1.0
            value = pixel_data[row, col]
            for i in range(6):
                rhs[i] += features[i] * value
                for j in range(6):
                    gram[i, j] += features[i] * features[j]
    return (gram, rhs)


@njit(cache=True)
def _evaluate_polynomial_surface_numba(
    height: int, width: int, coeffs: np.ndarray
) -> np.ndarray:
    output = np.empty((height, width), dtype=np.float64)
    for row in range(height):
        y_value = row / height - 0.5
        y2 = y_value * y_value
        for col in range(width):
            x_value = col / width - 0.5
            output[row, col] = (
                coeffs[0] * x_value * x_value
                + coeffs[1] * y2
                + coeffs[2] * x_value * y_value
                + coeffs[3] * x_value
                + coeffs[4] * y_value
                + coeffs[5]
            )
    return output
