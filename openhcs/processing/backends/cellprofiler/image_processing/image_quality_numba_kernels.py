from __future__ import annotations

import numpy as np

from openhcs.core.util.numba_runtime import njit


@njit(cache=True)
def _radial_real_spectrum_bins_numba(
    spectrum: np.ndarray, width: int, maximum_radius: int
) -> tuple[np.ndarray, np.ndarray]:
    """Reduce real Fourier data directly over the declared radial bins.

    Negative frequencies are conjugate reflections of the stored half-spectrum.
    Preserve the original row-major bin accumulation and its pixel geometry,
    including the native radius measured from the last row and column.
    """
    height = spectrum.shape[0]
    magnitude = np.zeros(maximum_radius + 1, dtype=np.float64)
    power = np.zeros(maximum_radius + 1, dtype=np.float64)
    # Only these corner pixels can belong to the requested low-radius bins.
    for row_position in range(2 * maximum_radius):
        row = (
            row_position
            if row_position < maximum_radius
            else height - 2 * maximum_radius + row_position
        )
        row_distance = min(row, height - 1 - row)
        for column_position in range(2 * maximum_radius):
            column = (
                column_position
                if column_position < maximum_radius
                else width - 2 * maximum_radius + column_position
            )
            column_distance = min(column, width - 1 - column)
            radius = int(np.sqrt(row_distance**2 + column_distance**2)) + 1
            if radius < 2 or radius > maximum_radius:
                continue
            if column <= width // 2:
                value = abs(spectrum[row, column])
            else:
                value = abs(spectrum[(height - row) % height, width - column])
            magnitude[radius] += value
            power[radius] += value * value
    return magnitude, power


@njit(cache=True)
def _focus_score_numba(pixel_data: np.ndarray) -> float:
    flat = pixel_data.ravel()
    count = flat.size
    if count == 0:
        return 0.0
    total = 0.0
    for index in range(count):
        total += flat[index]
    mean_value = total / float(count)
    if mean_value <= 0.0:
        return 0.0
    squared_sum = 0.0
    for index in range(count):
        diff = flat[index] - mean_value
        squared_sum += diff * diff
    return squared_sum / (float(count) * mean_value)


@njit(cache=True)
def _local_focus_score_numba(pixel_data: np.ndarray, scale: int) -> float:
    height, width = pixel_data.shape
    if height == 0 or width == 0 or scale <= 0:
        return 0.0
    grid_rows = (height + scale - 1) // scale
    grid_cols = (width + scale - 1) // scale
    grid_count = grid_rows * grid_cols
    sums = np.zeros(grid_count, dtype=np.float64)
    counts = np.zeros(grid_count, dtype=np.int64)
    for row in range(height):
        grid_row = int(row * float(grid_rows) / float(height))
        if grid_row >= grid_rows:
            grid_row = grid_rows - 1
        for col in range(width):
            grid_col = int(col * float(grid_cols) / float(width))
            if grid_col >= grid_cols:
                grid_col = grid_cols - 1
            grid_index = grid_row * grid_cols + grid_col
            sums[grid_index] += pixel_data[row, col]
            counts[grid_index] += 1
    means = np.zeros(grid_count, dtype=np.float64)
    valid_count = 0
    for grid_index in range(grid_count):
        count = counts[grid_index]
        if count <= 0:
            continue
        mean_value = sums[grid_index] / count
        if mean_value != 0.0 and np.isfinite(mean_value):
            means[grid_index] = mean_value
            valid_count += 1
    if valid_count == 0:
        return 0.0
    squared_sums = np.zeros(grid_count, dtype=np.float64)
    for row in range(height):
        grid_row = int(row * float(grid_rows) / float(height))
        if grid_row >= grid_rows:
            grid_row = grid_rows - 1
        for col in range(width):
            grid_col = int(col * float(grid_cols) / float(width))
            if grid_col >= grid_cols:
                grid_col = grid_cols - 1
            grid_index = grid_row * grid_cols + grid_col
            mean_value = means[grid_index]
            diff = pixel_data[row, col] - mean_value
            squared_sums[grid_index] += diff * diff
    local_norm_var = np.empty(valid_count, dtype=np.float64)
    output_index = 0
    for grid_index in range(grid_count):
        mean_value = means[grid_index]
        if mean_value == 0.0 or not np.isfinite(mean_value):
            continue
        value = squared_sums[grid_index] / (counts[grid_index] * mean_value)
        if np.isfinite(value):
            local_norm_var[output_index] = value
            output_index += 1
    if output_index == 0:
        return 0.0
    values = local_norm_var[:output_index]
    median_value = np.median(values)
    if not np.isfinite(median_value) or median_value <= 0.0:
        return 0.0
    mean_value = 0.0
    for index in range(output_index):
        mean_value += values[index]
    mean_value /= output_index
    variance = 0.0
    for index in range(output_index):
        diff = values[index] - mean_value
        variance += diff * diff
    variance /= output_index
    return variance / median_value


@njit(cache=True)
def _least_squares_log_log_slope_numba(radii: np.ndarray, power: np.ndarray) -> float:
    count = 0
    sum_x = 0.0
    sum_y = 0.0
    sum_xx = 0.0
    sum_xy = 0.0
    for index in range(radii.size):
        radius = radii[index]
        power_value = power[index]
        if radius <= 0.0 or power_value <= 0.0:
            continue
        x_value = np.log(radius)
        y_value = np.log(power_value)
        if not (np.isfinite(x_value) and np.isfinite(y_value)):
            continue
        count += 1
        sum_x += x_value
        sum_y += y_value
        sum_xx += x_value * x_value
        sum_xy += x_value * y_value
    if count <= 1:
        return 0.0
    denominator = float(count) * sum_xx - sum_x * sum_x
    if denominator == 0.0:
        return 0.0
    return (float(count) * sum_xy - sum_x * sum_y) / denominator


@njit(cache=True)
def _has_multiple_unique_values_numba(pixel_data: np.ndarray) -> bool:
    flat_size = pixel_data.size
    if flat_size <= 1:
        return False
    flat = pixel_data.ravel()
    first = flat[0]
    first_is_nan = np.isnan(first)
    for index in range(1, flat_size):
        value = flat[index]
        value_is_nan = np.isnan(value)
        if first_is_nan:
            if not value_is_nan:
                return True
        elif value_is_nan or value != first:
            return True
    return False


@njit(cache=True)
def _haralick_h3_numba(image: np.ndarray, scale: int) -> float:
    height, width = image.shape
    if height == 0 or width == 0 or scale < 1 or (width <= scale):
        return 0.0
    minimum = image[0, 0]
    maximum = image[0, 0]
    for y in range(height):
        for x in range(width):
            value = image[y, x]
            if value < minimum:
                minimum = value
            if value > maximum:
                maximum = value
    divisor = maximum - minimum
    if divisor <= 0.0:
        divisor = 1.0
    level_count = 1
    for y in range(height):
        for x in range(width):
            level = int((image[y, x] - minimum) / divisor * 8.0)
            if level < 0:
                level = 0
            elif level > 7:
                level = 7
            if level + 1 > level_count:
                level_count = level + 1
    matrix = np.zeros((level_count, level_count), dtype=np.float64)
    pair_count = 0
    for y in range(height):
        for x in range(width - scale):
            left = int((image[y, x] - minimum) / divisor * 8.0)
            if left < 0:
                left = 0
            elif left > 7:
                left = 7
            right = int((image[y, x + scale] - minimum) / divisor * 8.0)
            if right < 0:
                right = 0
            elif right > 7:
                right = 7
            matrix[left, right] += 1.0
            pair_count += 1
    if pair_count == 0:
        return 0.0
    for y in range(level_count):
        for x in range(level_count):
            matrix[y, x] /= pair_count
    px = np.zeros(level_count, dtype=np.float64)
    py = np.zeros(level_count, dtype=np.float64)
    for y in range(level_count):
        for x in range(level_count):
            px[y] += matrix[y, x]
            py[x] += matrix[y, x]
    px_total = 0.0
    py_total = 0.0
    for index in range(level_count):
        px_total += px[index]
        py_total += py[index]
    if px_total <= 0.0 or py_total <= 0.0:
        return 0.0
    for index in range(level_count):
        px[index] /= px_total
        py[index] /= py_total
    mux = 0.0
    muy = 0.0
    for index in range(level_count):
        level_value = index + 1.0
        mux += level_value * px[index]
        muy += level_value * py[index]
    sigmax2 = 0.0
    sigmay2 = 0.0
    for index in range(level_count):
        level_value = index + 1.0
        dx = level_value - mux
        dy = level_value - muy
        sigmax2 += dx * dx * px[index]
        sigmay2 += dy * dy * py[index]
    if sigmax2 <= 0.0 or sigmay2 <= 0.0:
        return 0.0
    sigmax = np.sqrt(sigmax2)
    sigmay = np.sqrt(sigmay2)
    summed = 0.0
    for y in range(level_count):
        for x in range(level_count):
            summed += (y + 1.0) * (x + 1.0) * matrix[y, x]
    value = (summed - mux * muy) / (sigmax * sigmay)
    if np.isfinite(value):
        return value
    return 0.0
