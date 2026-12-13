from __future__ import annotations

from functools import lru_cache

import numpy as np
from arraypipe.util.numba_runtime import njit

from openhcs.processing.backends.cellprofiler.morphology_family.morphology_footprints import BinaryShrinkPatternAlgebra


@njit(cache=True)
def _blockwise_minimum_numba(
    image: np.ndarray, mask: np.ndarray, has_mask: bool, block_size: int
) -> np.ndarray:
    height = image.shape[0]
    width = image.shape[1]
    row_blocks = max(1, int(np.floor(float(height) / float(block_size))))
    column_blocks = max(1, int(np.floor(float(width) / float(block_size))))
    label_count = row_blocks * column_blocks
    output = np.zeros(image.shape, dtype=image.dtype)
    if image.ndim == 2:
        minima = np.empty(label_count, dtype=image.dtype)
        has_value = np.zeros(label_count, dtype=np.bool_)
        for row in range(row_blocks):
            y_start = int(np.ceil(float(row * height) / float(row_blocks)))
            y_stop = int(np.ceil(float((row + 1) * height) / float(row_blocks)))
            for column in range(column_blocks):
                x_start = int(np.ceil(float(column * width) / float(column_blocks)))
                x_stop = int(
                    np.ceil(float((column + 1) * width) / float(column_blocks))
                )
                label = row * column_blocks + column
                for y in range(y_start, y_stop):
                    for x in range(x_start, x_stop):
                        if has_mask and (not mask[y, x]):
                            continue
                        value = image[y, x]
                        if not has_value[label] or value < minima[label]:
                            minima[label] = value
                            has_value[label] = True
                if has_value[label]:
                    value = minima[label]
                    for y in range(y_start, y_stop):
                        for x in range(x_start, x_stop):
                            if not has_mask or mask[y, x]:
                                output[y, x] = value
        return output
    channel_count = image.shape[2]
    minima = np.empty((label_count, channel_count), dtype=image.dtype)
    has_value = np.zeros(label_count, dtype=np.bool_)
    for row in range(row_blocks):
        y_start = int(np.ceil(float(row * height) / float(row_blocks)))
        y_stop = int(np.ceil(float((row + 1) * height) / float(row_blocks)))
        for column in range(column_blocks):
            x_start = int(np.ceil(float(column * width) / float(column_blocks)))
            x_stop = int(np.ceil(float((column + 1) * width) / float(column_blocks)))
            label = row * column_blocks + column
            for y in range(y_start, y_stop):
                for x in range(x_start, x_stop):
                    if has_mask and (not mask[y, x]):
                        continue
                    if not has_value[label]:
                        for channel in range(channel_count):
                            minima[label, channel] = image[y, x, channel]
                        has_value[label] = True
                    else:
                        for channel in range(channel_count):
                            value = image[y, x, channel]
                            if value < minima[label, channel]:
                                minima[label, channel] = value
            if has_value[label]:
                for y in range(y_start, y_stop):
                    for x in range(x_start, x_stop):
                        if not has_mask or mask[y, x]:
                            for channel in range(channel_count):
                                output[y, x, channel] = minima[label, channel]
    return output


@njit(cache=True)
def _erode_labeled_objects_numba(labels: np.ndarray, offsets: np.ndarray) -> np.ndarray:
    output = np.zeros(labels.shape, dtype=labels.dtype)
    if labels.ndim == 2:
        height, width = labels.shape
        for y in range(height):
            for x in range(width):
                label = labels[y, x]
                if label == 0:
                    continue
                keep = True
                for offset_index in range(offsets.shape[0]):
                    yy = y + offsets[offset_index, 0]
                    xx = x + offsets[offset_index, 1]
                    if yy < 0 or xx < 0 or yy >= height or (xx >= width):
                        continue
                    if labels[yy, xx] != label:
                        keep = False
                        break
                if keep:
                    output[y, x] = label
        return output
    z_size, y_size, x_size = labels.shape
    for z in range(z_size):
        for y in range(y_size):
            for x in range(x_size):
                label = labels[z, y, x]
                if label == 0:
                    continue
                keep = True
                for offset_index in range(offsets.shape[0]):
                    zz = z + offsets[offset_index, 0]
                    yy = y + offsets[offset_index, 1]
                    xx = x + offsets[offset_index, 2]
                    if (
                        zz < 0
                        or yy < 0
                        or xx < 0
                        or (zz >= z_size)
                        or (yy >= y_size)
                        or (xx >= x_size)
                    ):
                        continue
                    if labels[zz, yy, xx] != label:
                        keep = False
                        break
                if keep:
                    output[z, y, x] = label
    return output


@lru_cache(maxsize=1)
def _binary_shrink_table_stack() -> np.ndarray:
    binary_shrink = BinaryShrinkPatternAlgebra
    erode_table = np.array(
        [
            binary_shrink.pattern_center(index)
            and binary_shrink.component_count(index & ~16) != 1
            for index in range(512)
        ],
        dtype=np.bool_,
    )
    erode_table[binary_shrink.index_of(np.ones((3, 3), dtype=bool))] = True
    tables = (
        erode_table
        | binary_shrink.make_table(
            False,
            np.array([[0, 0, 0], [1, 1, 0], [0, 0, 0]], dtype=bool),
            np.array([[0, 0, 0], [1, 1, 1], [0, 0, 0]], dtype=bool),
        )
        & binary_shrink.make_table(
            False,
            np.array([[1, 0, 0], [0, 1, 0], [0, 0, 0]], dtype=bool),
            np.array([[1, 0, 0], [0, 1, 1], [0, 1, 1]], dtype=bool),
        ),
        erode_table
        | binary_shrink.make_table(
            False,
            np.array([[0, 1, 0], [0, 1, 0], [0, 0, 0]], dtype=bool),
            np.array([[0, 1, 0], [0, 1, 0], [0, 1, 0]], dtype=bool),
        )
        & binary_shrink.make_table(
            False,
            np.array([[0, 0, 1], [0, 1, 0], [0, 0, 0]], dtype=bool),
            np.array([[0, 0, 1], [1, 1, 0], [1, 1, 0]], dtype=bool),
        ),
        erode_table
        | binary_shrink.make_table(
            False,
            np.array([[0, 0, 0], [0, 1, 1], [0, 0, 0]], dtype=bool),
            np.array([[0, 0, 0], [1, 1, 1], [0, 0, 0]], dtype=bool),
        )
        & binary_shrink.make_table(
            False,
            np.array([[0, 0, 0], [0, 1, 0], [0, 0, 1]], dtype=bool),
            np.array([[1, 1, 0], [1, 1, 0], [0, 0, 1]], dtype=bool),
        ),
        erode_table
        | binary_shrink.make_table(
            False,
            np.array([[0, 0, 0], [0, 1, 0], [0, 1, 0]], dtype=bool),
            np.array([[0, 1, 0], [0, 1, 0], [0, 1, 0]], dtype=bool),
        )
        & binary_shrink.make_table(
            False,
            np.array([[0, 0, 0], [0, 1, 0], [1, 0, 0]], dtype=bool),
            np.array([[0, 1, 1], [0, 1, 1], [1, 0, 0]], dtype=bool),
        ),
    )
    return np.ascontiguousarray(np.stack(tables), dtype=np.bool_)


@njit(cache=True)
def _grayscale_morphology_2d_numba(
    image: np.ndarray,
    offset_rows: np.ndarray,
    offset_cols: np.ndarray,
    first_pass_is_dilation: bool,
) -> np.ndarray:
    height, width = image.shape
    intermediate = np.empty_like(image)
    output = np.empty_like(image)
    footprint_size = offset_rows.size
    for row in range(height):
        for col in range(width):
            best = image[
                _reflect_index_1d(row + int(offset_rows[0]), height),
                _reflect_index_1d(col + int(offset_cols[0]), width),
            ]
            for offset_index in range(1, footprint_size):
                value = image[
                    _reflect_index_1d(row + int(offset_rows[offset_index]), height),
                    _reflect_index_1d(col + int(offset_cols[offset_index]), width),
                ]
                if (
                    first_pass_is_dilation
                    and value > best
                    or (not first_pass_is_dilation and value < best)
                ):
                    best = value
            intermediate[row, col] = best
    for row in range(height):
        for col in range(width):
            best = intermediate[
                _reflect_index_1d(row + int(offset_rows[0]), height),
                _reflect_index_1d(col + int(offset_cols[0]), width),
            ]
            for offset_index in range(1, footprint_size):
                value = intermediate[
                    _reflect_index_1d(row + int(offset_rows[offset_index]), height),
                    _reflect_index_1d(col + int(offset_cols[offset_index]), width),
                ]
                if (
                    first_pass_is_dilation
                    and value < best
                    or (not first_pass_is_dilation and value > best)
                ):
                    best = value
            output[row, col] = best
    return output


@njit(cache=True)
def _reflect_index_1d(index: int, size: int) -> int:
    if size <= 1:
        return 0
    reflected = index
    while reflected < 0 or reflected >= size:
        if reflected < 0:
            reflected = -reflected - 1
        else:
            reflected = 2 * size - reflected - 1
    return reflected


@njit(cache=True)
def _local_maxima_by_label_numba(
    image: np.ndarray, labels: np.ndarray, offset_y: np.ndarray, offset_x: np.ndarray
) -> np.ndarray:
    height, width = image.shape
    maxima = np.zeros((height, width), dtype=np.bool_)
    for y in range(height):
        for x in range(width):
            label = labels[y, x]
            if label <= 0:
                continue
            current = image[y, x]
            max_value = -np.inf
            for offset_index in range(offset_y.size):
                neighbor_y = y + offset_y[offset_index]
                neighbor_x = x + offset_x[offset_index]
                if (
                    neighbor_y < 0
                    or neighbor_y >= height
                    or neighbor_x < 0
                    or (neighbor_x >= width)
                ):
                    continue
                if labels[neighbor_y, neighbor_x] != label:
                    continue
                value = image[neighbor_y, neighbor_x]
                if value > current:
                    max_value = value
                    break
                if value > max_value:
                    max_value = value
            maxima[y, x] = current == max_value
    return maxima


@njit(cache=True)
def _smooth_image_for_declumping_numba(
    image: np.ndarray, mask: np.ndarray, kernel: np.ndarray
) -> np.ndarray:
    height, width = image.shape
    radius = kernel.size // 2
    edge_vertical = np.empty((height, width), dtype=np.float64)
    # scipy.ndimage.convolve1d preserves the input dtype after each axis.
    # Rounding only the final quotient can change one-pixel maxima and hence
    # CellProfiler declumping topology even when the arrays are allclose.
    image_vertical = np.empty_like(image)
    edge_array = np.empty((height, width), dtype=np.float64)
    smoothed_image = np.empty_like(image)
    for y in range(height):
        for x in range(width):
            edge_sum = 0.0
            image_sum = 0.0
            for kernel_index in range(kernel.size):
                iy = y + kernel_index - radius
                if iy < 0 or iy >= height:
                    continue
                kernel_value = kernel[kernel_index]
                if mask[iy, x]:
                    edge_sum += kernel_value
                    image_sum += float(image[iy, x]) * kernel_value
            edge_vertical[y, x] = edge_sum
            image_vertical[y, x] = image_sum
    for y in range(height):
        for x in range(width):
            edge_sum = 0.0
            image_sum = 0.0
            for kernel_index in range(kernel.size):
                ix = x + kernel_index - radius
                if ix < 0 or ix >= width:
                    continue
                kernel_value = kernel[kernel_index]
                edge_sum += edge_vertical[y, ix] * kernel_value
                image_sum += image_vertical[y, ix] * kernel_value
            edge_array[y, x] = edge_sum
            smoothed_image[y, x] = image_sum
    output = np.empty_like(image)
    for y in range(height):
        for x in range(width):
            if mask[y, x]:
                edge_value = edge_array[y, x]
                if edge_value != 0.0:
                    output[y, x] = smoothed_image[y, x] / edge_value
                else:
                    output[y, x] = image[y, x]
            else:
                output[y, x] = 0
    return output


@njit(cache=True, fastmath=True)
def _smooth_image_for_declumping_full_mask_numba(
    image: np.ndarray, kernel: np.ndarray
) -> np.ndarray:
    height, width = image.shape
    radius = kernel.size // 2
    kernel_size = kernel.size
    edge_y = np.empty(height, dtype=np.float64)
    edge_x = np.empty(width, dtype=np.float64)
    image_vertical = np.empty_like(image)
    for y in range(height):
        edge_sum = 0.0
        for kernel_index in range(kernel.size):
            iy = y + kernel_index - radius
            if iy >= 0 and iy < height:
                edge_sum += kernel[kernel_index]
        edge_y[y] = edge_sum
    for x in range(width):
        edge_sum = 0.0
        for kernel_index in range(kernel.size):
            ix = x + kernel_index - radius
            if ix >= 0 and ix < width:
                edge_sum += kernel[kernel_index]
        edge_x[x] = edge_sum
    full_y_start = radius
    full_y_stop = height - radius
    full_x_start = radius
    full_x_stop = width - radius
    for y in range(height):
        if y >= full_y_start and y < full_y_stop:
            y0 = y - radius
            for x in range(width):
                image_sum = 0.0
                for kernel_index in range(kernel_size):
                    image_sum += (
                        float(image[y0 + kernel_index, x]) * kernel[kernel_index]
                    )
                image_vertical[y, x] = image_sum
        else:
            for x in range(width):
                image_sum = 0.0
                for kernel_index in range(kernel_size):
                    iy = y + kernel_index - radius
                    if iy < 0 or iy >= height:
                        continue
                    image_sum += float(image[iy, x]) * kernel[kernel_index]
                image_vertical[y, x] = image_sum
    smoothed_image = np.empty_like(image)
    for y in range(height):
        for x in range(full_x_start):
            image_sum = 0.0
            for kernel_index in range(kernel_size):
                ix = x + kernel_index - radius
                if ix < 0 or ix >= width:
                    continue
                image_sum += image_vertical[y, ix] * kernel[kernel_index]
            smoothed_image[y, x] = image_sum
        for x in range(full_x_start, full_x_stop):
            x0 = x - radius
            image_sum = 0.0
            for kernel_index in range(kernel_size):
                image_sum += image_vertical[y, x0 + kernel_index] * kernel[kernel_index]
            smoothed_image[y, x] = image_sum
        for x in range(full_x_stop, width):
            image_sum = 0.0
            for kernel_index in range(kernel_size):
                ix = x + kernel_index - radius
                if ix < 0 or ix >= width:
                    continue
                image_sum += image_vertical[y, ix] * kernel[kernel_index]
            smoothed_image[y, x] = image_sum
    output = np.empty_like(image)
    for y in range(height):
        for x in range(width):
            edge_value = edge_y[y] * edge_x[x]
            if edge_value != 0.0:
                output[y, x] = smoothed_image[y, x] / edge_value
            else:
                output[y, x] = image[y, x]
    return output


@njit(cache=True)
def _foreground_components_2d_numba(mask: np.ndarray) -> tuple[np.ndarray, int]:
    height, width = mask.shape
    capacity = height * width
    labels = np.zeros((height, width), dtype=np.int32)
    queue_y = np.empty(capacity, dtype=np.int64)
    queue_x = np.empty(capacity, dtype=np.int64)
    component_count = 0
    for start_y in range(height):
        for start_x in range(width):
            if not mask[start_y, start_x] or labels[start_y, start_x] != 0:
                continue
            component_count += 1
            head = 0
            tail = 1
            queue_y[0] = start_y
            queue_x[0] = start_x
            labels[start_y, start_x] = component_count
            while head < tail:
                y = queue_y[head]
                x = queue_x[head]
                head += 1
                for dy in range(-1, 2):
                    ny = y + dy
                    if ny < 0 or ny >= height:
                        continue
                    for dx in range(-1, 2):
                        if dy == 0 and dx == 0:
                            continue
                        nx = x + dx
                        if nx < 0 or nx >= width:
                            continue
                        if not mask[ny, nx] or labels[ny, nx] != 0:
                            continue
                        labels[ny, nx] = component_count
                        queue_y[tail] = ny
                        queue_x[tail] = nx
                        tail += 1
    return (labels, component_count)


@njit(cache=True)
def _background_components_2d_numba(
    labels: np.ndarray,
) -> tuple[np.ndarray, np.ndarray, np.ndarray, int]:
    height, width = labels.shape
    capacity = height * width
    components = np.zeros((height, width), dtype=np.int32)
    sizes = np.zeros(capacity + 1, dtype=np.int64)
    touches_border = np.zeros(capacity + 1, dtype=np.bool_)
    queue_y = np.empty(capacity, dtype=np.int64)
    queue_x = np.empty(capacity, dtype=np.int64)
    component_count = 0
    for start_y in range(height):
        for start_x in range(width):
            if labels[start_y, start_x] != 0 or components[start_y, start_x] != 0:
                continue
            component_count += 1
            head = 0
            tail = 1
            queue_y[0] = start_y
            queue_x[0] = start_x
            components[start_y, start_x] = component_count
            while head < tail:
                y = queue_y[head]
                x = queue_x[head]
                head += 1
                sizes[component_count] += 1
                if y == 0 or y == height - 1 or x == 0 or (x == width - 1):
                    touches_border[component_count] = True
                if y > 0 and labels[y - 1, x] == 0 and (components[y - 1, x] == 0):
                    components[y - 1, x] = component_count
                    queue_y[tail] = y - 1
                    queue_x[tail] = x
                    tail += 1
                if (
                    y + 1 < height
                    and labels[y + 1, x] == 0
                    and (components[y + 1, x] == 0)
                ):
                    components[y + 1, x] = component_count
                    queue_y[tail] = y + 1
                    queue_x[tail] = x
                    tail += 1
                if x > 0 and labels[y, x - 1] == 0 and (components[y, x - 1] == 0):
                    components[y, x - 1] = component_count
                    queue_y[tail] = y
                    queue_x[tail] = x - 1
                    tail += 1
                if (
                    x + 1 < width
                    and labels[y, x + 1] == 0
                    and (components[y, x + 1] == 0)
                ):
                    components[y, x + 1] = component_count
                    queue_y[tail] = y
                    queue_x[tail] = x + 1
                    tail += 1
    return (components, sizes, touches_border, component_count)


@njit(cache=True)
def _hole_fill_flags_below_size_numba(
    sizes: np.ndarray,
    touches_border: np.ndarray,
    component_count: int,
    maximum_hole_size: int,
) -> np.ndarray:
    fill_flags = np.zeros(component_count + 1, dtype=np.bool_)
    for component_id in range(1, component_count + 1):
        fill_flags[component_id] = (
            not touches_border[component_id] and sizes[component_id] < maximum_hole_size
        )
    return fill_flags


@njit(cache=True)
def _fill_binary_holes_from_components_numba(
    labels: np.ndarray, components: np.ndarray, fill_flags: np.ndarray
) -> np.ndarray:
    height, width = labels.shape
    has_fillable_component = False
    for component in range(fill_flags.size):
        if fill_flags[component]:
            has_fillable_component = True
            break
    if not has_fillable_component:
        return labels
    output = labels.copy()
    for y in range(height):
        for x in range(width):
            component = components[y, x]
            if component > 0 and fill_flags[component]:
                output[y, x] = True
    return output


@njit(cache=True)
def _binary_shrink_2d_numba(
    image: np.ndarray,
    tables: np.ndarray,
    maximum_iterations: int,
) -> np.ndarray:
    height, width = image.shape
    current = np.zeros((height + 2, width + 2), dtype=image.dtype)
    capacity = height * width
    coords_y = np.empty(capacity, dtype=np.int64)
    coords_x = np.empty(capacity, dtype=np.int64)
    removed_y = np.empty(capacity, dtype=np.int64)
    removed_x = np.empty(capacity, dtype=np.int64)
    count = 0
    for y in range(height):
        for x in range(width):
            if image[y, x] == 0:
                continue
            padded_y = y + 1
            padded_x = x + 1
            current[padded_y, padded_x] = image[y, x]
            coords_y[count] = padded_y
            coords_x[count] = padded_x
            count += 1
    iterations = count if maximum_iterations < 0 else min(count, maximum_iterations)
    # A deletion only changes the eight neighboring patterns. Keep their bits
    # within this invocation instead of rebuilding every surviving neighborhood
    # in each of the four ordered subpasses.
    patterns = np.zeros(current.shape, dtype=np.uint16)
    if iterations:
        for coord_index in range(count):
            y = coords_y[coord_index]
            x = coords_x[coord_index]
            center_value = current[y, x]
            pattern_index = 0
            bit = 1
            for dy in range(-1, 2):
                for dx in range(-1, 2):
                    if current[y + dy, x + dx] == center_value:
                        pattern_index += bit
                    bit <<= 1
            patterns[y, x] = pattern_index
    for _iteration in range(iterations):
        pixel_count = count
        for table_index in range(4):
            table = tables[table_index]
            new_count = 0
            removed_count = 0
            for coord_index in range(count):
                y = coords_y[coord_index]
                x = coords_x[coord_index]
                if table[patterns[y, x]]:
                    coords_y[new_count] = y
                    coords_x[new_count] = x
                    new_count += 1
                else:
                    removed_y[removed_count] = y
                    removed_x[removed_count] = x
                    removed_count += 1
            for removed_index in range(removed_count):
                y = removed_y[removed_index]
                x = removed_x[removed_index]
                center_value = current[y, x]
                current[y, x] = 0
                for dy in range(-1, 2):
                    for dx in range(-1, 2):
                        if current[y + dy, x + dx] == center_value:
                            bit = 1 << ((1 - dy) * 3 + (1 - dx))
                            patterns[y + dy, x + dx] &= 511 ^ bit
            count = new_count
        if count == pixel_count:
            break
    output = np.zeros((height, width), dtype=image.dtype)
    for coord_index in range(count):
        y = coords_y[coord_index]
        x = coords_x[coord_index]
        output[y - 1, x - 1] = current[y, x]
    return output


@njit(cache=True)
def _relabel_sequential_flat_numba(labels: np.ndarray) -> tuple[np.ndarray, int]:
    max_label = 0
    for index in range(labels.size):
        label = labels[index]
        if label > max_label:
            max_label = label
    if max_label <= 0:
        return (np.zeros(labels.shape, dtype=np.int32), 0)
    present = np.zeros(max_label + 1, dtype=np.bool_)
    for index in range(labels.size):
        label = labels[index]
        if label > 0:
            present[label] = True
    mapping = np.zeros(max_label + 1, dtype=np.int32)
    count = 0
    for label in range(1, max_label + 1):
        if present[label]:
            count += 1
            mapping[label] = count
    output = np.zeros(labels.shape, dtype=np.int32)
    for index in range(labels.size):
        label = labels[index]
        if label > 0:
            output[index] = mapping[label]
    return (output, count)


@njit(cache=True)
def _relabel_sequential_numba(labels: np.ndarray) -> tuple[np.ndarray, int]:
    height, width = labels.shape
    flat_output, count = _relabel_sequential_flat_numba(labels.reshape(height * width))
    return (flat_output.reshape((height, width)), count)
