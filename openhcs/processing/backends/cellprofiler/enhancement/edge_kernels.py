from __future__ import annotations

import numpy as np

from openhcs.core.util.numba_runtime import njit
from openhcs.processing.backends.cellprofiler.thresholding_family.thresholding_threshold_numba_otsu_weighted import running_variance_numba


def _native_laplacian_of_gaussian(
    image: np.ndarray,
    mask: np.ndarray,
    size: int,
    sigma: float,
) -> np.ndarray:
    from scipy.ndimage import convolve

    half_size = size // 2
    row, column = np.mgrid[
        -half_size : half_size + 1,
        -half_size : half_size + 1,
    ].astype(float) / float(sigma)
    distance = (row**2 + column**2) / 2
    gaussian = np.exp(-distance)
    gaussian /= np.sum(gaussian)
    kernel = (distance - 1) * gaussian
    kernel -= np.mean(kernel)
    masked_image = image.copy()
    masked_image[~mask] = 0
    output = convolve(masked_image, kernel, mode="constant", cval=0)
    correction = convolve((~mask).astype(float), kernel, mode="constant", cval=1)
    output += correction * image
    output[~mask] = image[~mask]
    return output


def _native_otsu3(values: np.ndarray, bins: int = 128) -> tuple[float, float]:
    data = np.asarray(values).ravel()
    data = np.sort(data[~np.isnan(data)])
    if data.size == 0:
        return 0.0, 0.0
    variance = running_variance_numba(data)
    reverse_variance = np.flipud(running_variance_numba(np.flipud(data)))
    bins = min(bins, len(data))
    bin_length = len(data) // bins
    thresholds = data[0 : len(data) : bin_length]
    indexes = np.arange(0, len(data), bin_length)
    low_score = variance[::bin_length] * indexes
    high_score = reverse_variance[::bin_length] * (len(data) - indexes)
    cumulative = data.cumsum()
    cumulative_squared = (data**2).cumsum()
    first, second = np.mgrid[0 : len(low_score), 0 : len(high_score)] * bin_length
    width = (second - first).astype(float)
    with np.errstate(divide="ignore", invalid="ignore"):
        mean = (cumulative[second] - cumulative[first]) / width
        mean_squared = (cumulative_squared[second] - cumulative_squared[first]) / width
    middle_score = width * (mean_squared - mean**2)
    middle_score[first >= second] = np.inf
    score = (
        low_score[first * bins // len(data)]
        + middle_score
        + high_score[second * bins // len(data)]
    )
    best = np.argwhere(score == np.min(score))[0]
    return float(thresholds[best[0]]), float(thresholds[best[1]])


def _native_roberts(image: np.ndarray, mask: np.ndarray) -> np.ndarray:
    from scipy.ndimage import binary_erosion, generate_binary_structure

    result = np.zeros(image.shape)
    valid = binary_erosion(mask, generate_binary_structure(2, 2), border_value=0)
    center = image[valid]
    lower_right = image[1:, 1:][valid[:-1, :-1]]
    upper_right = image[:-1, 1:][valid[1:, :-1]]
    diagonal = center - upper_right
    anti_diagonal = center - lower_right
    result[valid] = np.sqrt(diagonal**2 + anti_diagonal**2)
    return result


def _native_kirsch(image: np.ndarray) -> np.ndarray:
    from scipy.ndimage import convolve

    compass = [5, -3, -3, -3, -3, -3, 5, 5]
    result = np.zeros(image.shape)
    kernel = np.zeros((3, 3), dtype=image.dtype)
    indexes = np.array([[0, 1, 2], [7, -1, 3], [6, 5, 4]])
    perimeter = indexes >= 0
    for _ in range(8):
        kernel[perimeter] = np.asarray(compass)[indexes[perimeter]]
        result = np.maximum(result, convolve(image, kernel))
        compass = compass[-1:] + compass[:-1]
    return result


@njit(cache=True)
def _sobel_numba_kernel(
    image: np.ndarray,
    mask: np.ndarray,
    include_horizontal: bool,
    include_vertical: bool,
) -> np.ndarray:
    height, width = image.shape
    output = np.zeros((height, width), dtype=np.float32)
    if height < 3 or width < 3:
        return output
    for row in range(1, height - 1):
        for col in range(1, width - 1):
            if not _full_sobel_neighborhood_is_valid(mask, row, col):
                continue
            horizontal = abs(
                (
                    image[row - 1, col - 1]
                    + 2.0 * image[row - 1, col]
                    + image[row - 1, col + 1]
                    - image[row + 1, col - 1]
                    - 2.0 * image[row + 1, col]
                    - image[row + 1, col + 1]
                )
                * 0.25
            )
            vertical = abs(
                (
                    image[row - 1, col - 1]
                    + 2.0 * image[row, col - 1]
                    + image[row + 1, col - 1]
                    - image[row - 1, col + 1]
                    - 2.0 * image[row, col + 1]
                    - image[row + 1, col + 1]
                )
                * 0.25
            )
            if include_horizontal and include_vertical:
                output[row, col] = np.sqrt(
                    horizontal * horizontal + vertical * vertical
                )
            elif include_horizontal:
                output[row, col] = horizontal
            elif include_vertical:
                output[row, col] = vertical
    return output


@njit(cache=True)
def _full_sobel_neighborhood_is_valid(mask: np.ndarray, row: int, col: int) -> bool:
    for mask_row in range(row - 1, row + 2):
        for mask_col in range(col - 1, col + 2):
            if not mask[mask_row, mask_col]:
                return False
    return True
