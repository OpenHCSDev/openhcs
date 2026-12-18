from __future__ import annotations


import numpy as np
from arraypipe.payload.array_shapes import apply_over_trailing_spatial_axes
from arraypipe.payload.numba_runtime import NUMBA_FLOAT_DTYPES

from openhcs.processing.backends.cellprofiler.morphology_family import morphology_label_filters_numba as morphology_label_filters_numba
from openhcs.processing.backends.cellprofiler.shared.label_hull_geometry import (
    _cross_label_hull_points_numba,
    _monotone_label_hull_numba,
)
from openhcs.processing.backends.cellprofiler.morphology_family.morphology_footprints import (
    FootprintOffsetTable,
)
from openhcs.processing.backends.cellprofiler.morphology_family.morphology_hole_filling import _cellprofiler_fill_labeled_holes_2d
from openhcs.processing.backends.cellprofiler.morphology_family.morphology_scipy_backend import NumpyMorphologyBackendStrategy
from openhcs.processing.backends.cellprofiler.morphology_family.morphology_types import (
    CellProfilerDeclumpMethod,
    HolePredicate,
)
from openhcs.processing.backends.cellprofiler.morphology_family.numba_binary_morphology_kernels import (
    _background_components_2d_numba,
    _binary_shrink_2d_numba,
    _binary_shrink_table_stack,
    _fill_binary_holes_from_components_numba,
    _foreground_components_2d_numba,
    _hole_fill_flags_below_size_numba,
)
from openhcs.processing.backends.cellprofiler.shared._backend import NumbaNumpyDefaultBackend
from arraypipe.payload.numba_runtime import njit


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



@njit(cache=True)
def _convex_hull_image_numba(mask: np.ndarray) -> np.ndarray:
    height, width = mask.shape
    output = np.zeros((height, width), dtype=np.bool_)
    point_count = 0
    for y in range(height):
        for x in range(width):
            if mask[y, x]:
                point_count += 1
    if point_count == 0:
        return output
    row_count2 = height * 2 + 1
    min_col_by_row = np.empty(row_count2, dtype=np.int64)
    max_col_by_row = np.empty(row_count2, dtype=np.int64)
    point_capacity = max(2, row_count2 * 2)
    point_y = np.empty(point_capacity, dtype=np.int64)
    point_x = np.empty(point_capacity, dtype=np.int64)
    hull_y = np.empty(point_capacity * 2, dtype=np.int64)
    hull_x = np.empty(point_capacity * 2, dtype=np.int64)
    point_count = _collect_convex_hull_diamond_extreme_points_numba(
        mask, min_col_by_row, max_col_by_row, point_y, point_x
    )
    if point_count == 0:
        return output
    hull_count = _monotone_label_hull_numba(
        point_y, point_x, 0, point_count, hull_y, hull_x
    )
    _paint_convex_hull_mask_numba(output, hull_y, hull_x, hull_count)
    return output

@njit(cache=True)
def _collect_convex_hull_diamond_extreme_points_numba(
    mask: np.ndarray,
    min_col_by_row: np.ndarray,
    max_col_by_row: np.ndarray,
    point_y: np.ndarray,
    point_x: np.ndarray,
) -> int:
    height, width = mask.shape
    row_count2 = height * 2 + 1
    for row_index in range(row_count2):
        min_col_by_row[row_index] = 9223372036854775807
        max_col_by_row[row_index] = -9223372036854775807
    for y in range(height):
        for x in range(width):
            if mask[y, x]:
                _add_convex_hull_diamond_vertex_numba(
                    min_col_by_row, max_col_by_row, 2 * y - 1, 2 * x
                )
                _add_convex_hull_diamond_vertex_numba(
                    min_col_by_row, max_col_by_row, 2 * y + 1, 2 * x
                )
                _add_convex_hull_diamond_vertex_numba(
                    min_col_by_row, max_col_by_row, 2 * y, 2 * x - 1
                )
                _add_convex_hull_diamond_vertex_numba(
                    min_col_by_row, max_col_by_row, 2 * y, 2 * x + 1
                )
    point_count = 0
    for row_index in range(row_count2):
        max_col = max_col_by_row[row_index]
        if max_col < -9223372036854775800:
            continue
        row2 = row_index - 1
        min_col = min_col_by_row[row_index]
        point_y[point_count] = row2
        point_x[point_count] = min_col
        point_count += 1
        if max_col != min_col:
            point_y[point_count] = row2
            point_x[point_count] = max_col
            point_count += 1
    return point_count

@njit(cache=True)
def _add_convex_hull_diamond_vertex_numba(
    min_col_by_row: np.ndarray, max_col_by_row: np.ndarray, row2: int, col2: int
) -> None:
    row_index = row2 + 1
    if col2 < min_col_by_row[row_index]:
        min_col_by_row[row_index] = col2
    if col2 > max_col_by_row[row_index]:
        max_col_by_row[row_index] = col2

@njit(cache=True)
def _paint_convex_hull_mask_numba(
    output: np.ndarray, hull_y: np.ndarray, hull_x: np.ndarray, hull_count: int
) -> None:
    if hull_count <= 0:
        return
    if hull_count == 1:
        if hull_y[0] % 2 != 0 or hull_x[0] % 2 != 0:
            return
        y = hull_y[0] // 2
        x = hull_x[0] // 2
        if y >= 0 and y < output.shape[0] and (x >= 0) and (x < output.shape[1]):
            output[y, x] = True
        return
    min_row2 = hull_y[0]
    max_row2 = hull_y[0]
    min_col2 = hull_x[0]
    max_col2 = hull_x[0]
    for index in range(1, hull_count):
        row2 = hull_y[index]
        col2 = hull_x[index]
        if row2 < min_row2:
            min_row2 = row2
        if row2 > max_row2:
            max_row2 = row2
        if col2 < min_col2:
            min_col2 = col2
        if col2 > max_col2:
            max_col2 = col2
    if hull_count == 2:
        _paint_convex_hull_line_mask_numba(
            output,
            hull_y[0],
            hull_x[0],
            hull_y[1],
            hull_x[1],
            min_row2,
            max_row2,
            min_col2,
            max_col2,
        )
        return
    area2 = 0
    for index in range(hull_count):
        next_index = 0 if index == hull_count - 1 else index + 1
        area2 += hull_y[index] * hull_x[next_index]
        area2 -= hull_y[next_index] * hull_x[index]
    positive_orientation = area2 >= 0
    image_height, image_width = output.shape
    min_y = max(0, _ceil_div2_numba(min_row2))
    max_y = min(image_height - 1, _floor_div2_numba(max_row2))
    min_x = max(0, _ceil_div2_numba(min_col2))
    max_x = min(image_width - 1, _floor_div2_numba(max_col2))
    for y in range(min_y, max_y + 1):
        query_row2 = y * 2
        for x in range(min_x, max_x + 1):
            query_col2 = x * 2
            inside = True
            for index in range(hull_count):
                next_index = 0 if index == hull_count - 1 else index + 1
                cross = _cross_label_hull_points_numba(
                    hull_y[index],
                    hull_x[index],
                    hull_y[next_index],
                    hull_x[next_index],
                    query_row2,
                    query_col2,
                )
                if positive_orientation:
                    if cross < 0:
                        inside = False
                        break
                elif cross > 0:
                    inside = False
                    break
            if inside:
                output[y, x] = True

@njit(cache=True)
def _ceil_div2_numba(value: int) -> int:
    if value >= 0:
        return (value + 1) // 2
    return value // 2

@njit(cache=True)
def _floor_div2_numba(value: int) -> int:
    if value >= 0:
        return value // 2
    return -((-value + 1) // 2)

@njit(cache=True)
def _paint_convex_hull_line_mask_numba(
    output: np.ndarray,
    y0: int,
    x0: int,
    y1: int,
    x1: int,
    min_row2: int,
    max_row2: int,
    min_col2: int,
    max_col2: int,
) -> None:
    dy = y1 - y0
    dx = x1 - x0
    length2 = dy * dy + dx * dx
    if length2 == 0:
        if y0 % 2 == 0 and x0 % 2 == 0:
            y = y0 // 2
            x = x0 // 2
            if y >= 0 and y < output.shape[0] and (x >= 0) and (x < output.shape[1]):
                output[y, x] = True
        return
    image_height, image_width = output.shape
    min_y = max(0, _ceil_div2_numba(min_row2))
    max_y = min(image_height - 1, _floor_div2_numba(max_row2))
    min_x = max(0, _ceil_div2_numba(min_col2))
    max_x = min(image_width - 1, _floor_div2_numba(max_col2))
    for y in range(min_y, max_y + 1):
        query_row2 = y * 2
        for x in range(min_x, max_x + 1):
            query_col2 = x * 2
            dot = (query_row2 - y0) * dy + (query_col2 - x0) * dx
            if dot < 0 or dot > length2:
                continue
            cross = dy * (query_col2 - x0) - dx * (query_row2 - y0)
            if cross == 0:
                output[y, x] = True



class NumbaNumpyMorphologyBackendStrategy(NumbaNumpyDefaultBackend, NumpyMorphologyBackendStrategy):
    """Numba-accelerated NumPy morphology backend."""
    def prepare_backend(self) -> None:
        super().prepare_backend()
        mask = np.array(
            [[False, True, False], [True, True, False], [False, False, True]],
            dtype=np.bool_,
        )
        labels = np.array([[0, 1, 0], [1, 1, 0], [0, 0, 2]], dtype=np.int32)
        image = np.arange(9, dtype=np.float64).reshape((3, 3))
        footprint = np.ones((3, 3), dtype=np.bool_)
        self.connected_components(mask, connectivity=2)
        self.fill_labeled_holes(labels)
        for writable_mask in (False, True):
            hole_mask = mask.copy()
            hole_mask.flags.writeable = writable_mask
            _cellprofiler_fill_labeled_holes_2d(labels, mask=hole_mask)
        self.erode_labeled_objects(labels, footprint)
        self.erode_labeled_objects(
            np.stack((labels, labels)), np.ones((3, 3, 3), dtype=np.bool_)
        )
        self.local_maxima_by_label(image, labels, footprint)
        for dtype in NUMBA_FLOAT_DTYPES:
            for writable_image in (False, True):
                image = np.arange(9, dtype=dtype).reshape((3, 3))
                image.flags.writeable = writable_image
                # Named on this class: the OpenCV subclass replaces closing
                # with cv2 and shares this preparation.
                NumbaNumpyMorphologyBackendStrategy.grayscale_closing(
                    self, image, footprint
                )
                for full_mask in (False, True):
                    for writable_mask in (False, True):
                        smoothing_mask = (
                            np.ones(mask.shape, dtype=np.bool_)
                            if full_mask else mask.copy()
                        )
                        smoothing_mask.flags.writeable = writable_mask
                        self.smooth_image_for_declumping(image, smoothing_mask, 1.0)

    def connected_components(
        self, mask: np.ndarray, *, connectivity: int = 2
    ) -> tuple[np.ndarray, int]:
        mask_array = np.asarray(mask, dtype=bool)
        if mask_array.ndim != 2:
            return self._connected_components_planewise(
                mask_array, connectivity=connectivity
            )
        if connectivity != 2:
            return super().connected_components(mask_array, connectivity=connectivity)
        return _foreground_components_2d_numba(np.ascontiguousarray(mask_array))

    def _connected_components_planewise(
        self, mask: np.ndarray, *, connectivity: int
    ) -> tuple[np.ndarray, int]:
        if mask.ndim < 2:
            raise ValueError("Connected components requires at least two dimensions.")
        labels = np.zeros(mask.shape, dtype=np.int32)
        plane_count = int(np.prod(mask.shape[:-2], dtype=np.int64))
        source_planes = mask.reshape((plane_count, *mask.shape[-2:]))
        target_planes = labels.reshape((plane_count, *mask.shape[-2:]))
        label_offset = 0
        for plane_index in range(plane_count):
            plane_labels, plane_count_labels = self.connected_components(
                source_planes[plane_index], connectivity=connectivity
            )
            if plane_count_labels:
                target_planes[plane_index] = np.where(
                    plane_labels > 0, plane_labels + label_offset, 0
                )
                label_offset += plane_count_labels
        return (labels, label_offset)

    def convex_hull_image(self, mask: np.ndarray) -> np.ndarray:
        mask_array = np.asarray(mask, dtype=bool)
        if mask_array.ndim != 2:
            raise NotImplementedError(
                "Numba morphology backend currently supports 2-D convex hulls."
            )
        return _convex_hull_image_numba(np.ascontiguousarray(mask_array))

    def _grayscale_morphology(
        self,
        image: np.ndarray,
        footprint: np.ndarray,
        *,
        first_pass_is_dilation: bool,
    ) -> np.ndarray:
        image_array = np.asarray(image)
        footprint_array = np.asarray(footprint, dtype=bool)
        if image_array.ndim > 2:
            footprint_2d = footprint_array.reshape(footprint_array.shape[-2:])
            return apply_over_trailing_spatial_axes(
                image_array,
                2,
                lambda plane: self._grayscale_morphology(
                    plane,
                    footprint_2d,
                    first_pass_is_dilation=first_pass_is_dilation,
                ),
            )
        if image_array.ndim != 2 or footprint_array.ndim != 2:
            raise NotImplementedError(
                "Numba morphology backend currently supports 2-D grayscale morphology."
            )
        footprint_offsets = FootprintOffsetTable.from_footprint(footprint_array)
        return _grayscale_morphology_2d_numba(
            np.ascontiguousarray(image_array),
            footprint_offsets.y_offsets,
            footprint_offsets.x_offsets,
            first_pass_is_dilation,
        )

    def blockwise_minimum(
        self, image: np.ndarray, block_size: int
    ) -> np.ndarray:
        image_array = np.asarray(image)
        if image_array.ndim not in (2, 3):
            return super().blockwise_minimum(image_array, block_size)
        return _blockwise_minimum_numba(
            np.ascontiguousarray(image_array),
            _EMPTY_BLOCKWISE_MASK,
            False,
            max(1, int(block_size)),
        )

    def blockwise_minimum_masked(
        self, image: np.ndarray, mask: np.ndarray, block_size: int
    ) -> np.ndarray:
        image_array = np.asarray(image)
        if image_array.ndim not in (2, 3):
            return super().blockwise_minimum_masked(image_array, mask, block_size)
        mask_array = np.asarray(mask, dtype=np.bool_)
        if mask_array.shape != image_array.shape[:2]:
            raise ValueError(
                f"Blockwise minimum mask must match image spatial shape; got mask {mask_array.shape!r} for image {image_array.shape!r}."
            )
        return _blockwise_minimum_numba(
            np.ascontiguousarray(image_array),
            np.ascontiguousarray(mask_array),
            True,
            max(1, int(block_size)),
        )

    def erode_labeled_objects(
        self, labels: np.ndarray, footprint: np.ndarray
    ) -> np.ndarray:
        labels_array = np.asarray(labels)
        footprint_array = np.asarray(footprint, dtype=bool)
        if labels_array.ndim not in (2, 3) or footprint_array.ndim != labels_array.ndim:
            return super().erode_labeled_objects(labels_array, footprint_array)
        offsets = FootprintOffsetTable.from_footprint(
            footprint_array, supported_dimensions=(2, 3)
        ).offsets
        return _erode_labeled_objects_numba(
            np.ascontiguousarray(labels_array), offsets
        ).astype(labels_array.dtype, copy=False)

    def local_maxima_by_label(
        self, image: np.ndarray, labels: np.ndarray, footprint: np.ndarray
    ) -> np.ndarray:
        image_array = np.ascontiguousarray(image)
        labels_array = np.ascontiguousarray(labels)
        footprint_offsets = FootprintOffsetTable.from_footprint(footprint)
        offset_distances = np.sum(
            footprint_offsets.offsets * footprint_offsets.offsets, axis=1
        )
        offset_order = np.argsort(offset_distances, kind="stable")
        return _local_maxima_by_label_numba(
            image_array,
            labels_array,
            np.ascontiguousarray(footprint_offsets.y_offsets[offset_order]),
            np.ascontiguousarray(footprint_offsets.x_offsets[offset_order]),
        )

    def smooth_image_for_declumping(
        self,
        image: np.ndarray,
        mask: np.ndarray,
        filter_size: float,
        *,
        declump_method: CellProfilerDeclumpMethod = CellProfilerDeclumpMethod.SHAPE,
        suppress_size: float | None = None,
        min_diameter: float | None = None,
    ) -> np.ndarray:
        image_array = np.asarray(image)
        mask_array = np.asarray(mask, dtype=bool)
        if image_array.ndim != 2 or mask_array.ndim != 2:
            return self._smooth_image_for_declumping_planewise(
                image_array,
                mask_array,
                filter_size,
                declump_method=declump_method,
                suppress_size=suppress_size,
                min_diameter=min_diameter,
            )
        if image_array.shape != mask_array.shape:
            raise ValueError(
                f"Declumping smoothing mask must match the image shape; got mask {mask_array.shape!r} for image {image_array.shape!r}."
            )
        kernel = self.declumping_smoothing_kernel(
            filter_size,
            declump_method=declump_method,
            suppress_size=suppress_size,
            min_diameter=min_diameter,
        )
        if kernel.size == 0:
            return image_array
        if bool(np.all(mask_array)):
            return _smooth_image_for_declumping_full_mask_numba(
                np.ascontiguousarray(image_array), kernel
            )
        return _smooth_image_for_declumping_numba(
            np.ascontiguousarray(image_array), np.ascontiguousarray(mask_array), kernel
        )

    @staticmethod
    def _apply_2d_planewise(
        *arrays: np.ndarray,
        fn,
        out_dtype=None,
        ndim_error: str,
        shape_error: str | None = None,
    ) -> np.ndarray:
        first = arrays[0]
        if any(arr.ndim < 2 for arr in arrays):
            raise ValueError(ndim_error)
        if shape_error is not None and any(arr.shape != first.shape for arr in arrays[1:]):
            raise ValueError(shape_error)
        output = np.empty(first.shape, dtype=first.dtype if out_dtype is None else out_dtype)
        plane_count = int(np.prod(first.shape[:-2], dtype=np.int64))
        reshaped = [arr.reshape((plane_count, *arr.shape[-2:])) for arr in arrays]
        target_planes = output.reshape((plane_count, *first.shape[-2:]))
        for plane_index in range(plane_count):
            target_planes[plane_index] = fn(*(planes[plane_index] for planes in reshaped))
        return output

    def _smooth_image_for_declumping_planewise(
        self,
        image: np.ndarray,
        mask: np.ndarray,
        filter_size: float,
        *,
        declump_method: CellProfilerDeclumpMethod,
        suppress_size: float | None,
        min_diameter: float | None,
    ) -> np.ndarray:
        return self._apply_2d_planewise(
            image,
            mask,
            fn=lambda img_plane, mask_plane: self.smooth_image_for_declumping(
                img_plane,
                mask_plane,
                filter_size,
                declump_method=declump_method,
                suppress_size=suppress_size,
                min_diameter=min_diameter,
            ),
            ndim_error="Declumping smoothing requires at least two dimensions.",
            shape_error=(
                f"Declumping smoothing mask must match the image shape; "
                f"got mask {mask.shape!r} for image {image.shape!r}."
            ),
        )

    def fill_labeled_holes(
        self,
        labels: np.ndarray,
        *,
        mask: np.ndarray | None = None,
        size_predicate: HolePredicate | None = None,
    ) -> np.ndarray:
        labels_array = np.asarray(labels)
        excluded_background = None
        if mask is not None:
            mask_array = np.asarray(mask, dtype=bool)
            if mask_array.shape != labels_array.shape:
                raise ValueError(
                    f"Hole-fill mask shape must match labels shape; got {mask_array.shape!r} for {labels_array.shape!r}."
                )
            excluded_background = (labels_array == 0) & ~mask_array
            labels_array = np.where(
                excluded_background,
                1,
                labels_array,
            )
        if labels_array.ndim != 2:
            filled = self._apply_2d_planewise(
                labels_array,
                fn=lambda plane: self._fill_labeled_holes_2d(
                    plane, size_predicate=size_predicate
                ),
                ndim_error="Hole filling requires at least two dimensions.",
            )
        else:
            filled = self._fill_labeled_holes_2d(
                labels_array, size_predicate=size_predicate
            )
        if excluded_background is not None and np.any(excluded_background):
            filled = filled.copy()
            filled[excluded_background] = 0
        return filled

    def _fill_labeled_holes_2d(
        self, labels: np.ndarray, *, size_predicate: HolePredicate | None = None
    ) -> np.ndarray:
        return _cellprofiler_fill_labeled_holes_2d(
            labels,
            size_predicate=size_predicate,
        )

    def fill_labeled_holes_below_size(
        self, labels: np.ndarray, maximum_hole_size: int
    ) -> np.ndarray:
        labels_array = np.asarray(labels)
        if labels_array.dtype != np.bool_:
            return super().fill_labeled_holes_below_size(
                labels_array, maximum_hole_size
            )
        if labels_array.ndim != 2:
            return self._apply_2d_planewise(
                labels_array,
                fn=lambda plane: self._fill_labeled_holes_below_size_2d(
                    plane, maximum_hole_size
                ),
                ndim_error="Hole filling requires at least two dimensions.",
            )
        return self._fill_labeled_holes_below_size_2d(labels_array, maximum_hole_size)

    def _fill_labeled_holes_below_size_2d(
        self, labels: np.ndarray, maximum_hole_size: int
    ) -> np.ndarray:
        components, sizes, touches_border, component_count = (
            _background_components_2d_numba(np.ascontiguousarray(labels))
        )
        fill_flags = _hole_fill_flags_below_size_numba(
            sizes, touches_border, component_count, int(maximum_hole_size)
        )
        return _fill_binary_holes_from_components_numba(
            np.ascontiguousarray(labels), components, fill_flags
        )

    def shrink_components_to_seed_points(self, mask: np.ndarray) -> np.ndarray:
        mask_array = np.asarray(mask, dtype=bool)
        if mask_array.ndim != 2:
            raise NotImplementedError(
                "Numba morphology backend currently supports 2-D seed shrinking."
            )
        return _binary_shrink_2d_numba(
            np.ascontiguousarray(mask_array),
            _binary_shrink_table_stack(),
            -1,
        )

    def declumping_seed_points(
        self,
        image: np.ndarray,
        labels: np.ndarray,
        footprint: np.ndarray,
        image_resize_factor: float,
    ) -> np.ndarray:
        image_array = np.asarray(image)
        labels_array = np.asarray(labels)
        if image_array.ndim != 2 or labels_array.ndim != 2:
            return self._apply_2d_planewise(
                image_array,
                labels_array,
                fn=lambda img_plane, lbl_plane: self.declumping_seed_points(
                    img_plane, lbl_plane, footprint, image_resize_factor
                ),
                out_dtype=bool,
                ndim_error="Declumping seed extraction requires at least two dimensions.",
                shape_error="image and labels must have identical shapes for declumping seed extraction",
            )
        if image_array.shape != labels_array.shape:
            raise ValueError(
                "image and labels must have identical shapes for declumping seed extraction"
            )
        if float(image_resize_factor) != 1.0:
            return super().declumping_seed_points(
                image_array, labels_array, footprint, image_resize_factor
            )
        maxima = self.local_maxima_by_label(image_array, labels_array, footprint)
        maxima[np.asarray(image_array) <= 0] = 0
        return self.shrink_components_to_seed_points(maxima)

    def relabel_sequential(self, labels: np.ndarray) -> tuple[np.ndarray, int]:
        labels_array = np.asarray(labels)
        label_dtype = (
            labels_array.dtype
            if np.issubdtype(labels_array.dtype, np.integer)
            else np.dtype(np.int64)
        )
        if labels_array.ndim != 2:
            return super().relabel_sequential(labels_array)
        return _relabel_sequential_numba(
            np.ascontiguousarray(labels_array, dtype=label_dtype)
        )


_EMPTY_BLOCKWISE_MASK = np.empty((0, 0), dtype=np.bool_)
