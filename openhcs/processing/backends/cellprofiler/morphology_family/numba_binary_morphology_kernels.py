from __future__ import annotations

from functools import lru_cache

import numpy as np
from arraypipe.payload.numba_runtime import njit

from openhcs.processing.backends.cellprofiler.morphology_family.morphology_footprints import BinaryShrinkPattern


@lru_cache(maxsize=1)
def _binary_shrink_table_stack() -> np.ndarray:
    erode_table = np.array(
        [
            (pattern := BinaryShrinkPattern(index)).has_center
            and pattern.without_center().component_count() != 1
            for index in range(512)
        ],
        dtype=np.bool_,
    )
    erode_table[
        BinaryShrinkPattern.from_pattern(np.ones((3, 3), dtype=bool)).index
    ] = True
    tables = (
        erode_table
        | BinaryShrinkPattern.make_table(
            False,
            np.array([[0, 0, 0], [1, 1, 0], [0, 0, 0]], dtype=bool),
            np.array([[0, 0, 0], [1, 1, 1], [0, 0, 0]], dtype=bool),
        )
        & BinaryShrinkPattern.make_table(
            False,
            np.array([[1, 0, 0], [0, 1, 0], [0, 0, 0]], dtype=bool),
            np.array([[1, 0, 0], [0, 1, 1], [0, 1, 1]], dtype=bool),
        ),
        erode_table
        | BinaryShrinkPattern.make_table(
            False,
            np.array([[0, 1, 0], [0, 1, 0], [0, 0, 0]], dtype=bool),
            np.array([[0, 1, 0], [0, 1, 0], [0, 1, 0]], dtype=bool),
        )
        & BinaryShrinkPattern.make_table(
            False,
            np.array([[0, 0, 1], [0, 1, 0], [0, 0, 0]], dtype=bool),
            np.array([[0, 0, 1], [1, 1, 0], [1, 1, 0]], dtype=bool),
        ),
        erode_table
        | BinaryShrinkPattern.make_table(
            False,
            np.array([[0, 0, 0], [0, 1, 1], [0, 0, 0]], dtype=bool),
            np.array([[0, 0, 0], [1, 1, 1], [0, 0, 0]], dtype=bool),
        )
        & BinaryShrinkPattern.make_table(
            False,
            np.array([[0, 0, 0], [0, 1, 0], [0, 0, 1]], dtype=bool),
            np.array([[1, 1, 0], [1, 1, 0], [0, 0, 1]], dtype=bool),
        ),
        erode_table
        | BinaryShrinkPattern.make_table(
            False,
            np.array([[0, 0, 0], [0, 1, 0], [0, 1, 0]], dtype=bool),
            np.array([[0, 1, 0], [0, 1, 0], [0, 1, 0]], dtype=bool),
        )
        & BinaryShrinkPattern.make_table(
            False,
            np.array([[0, 0, 0], [0, 1, 0], [1, 0, 0]], dtype=bool),
            np.array([[0, 1, 1], [0, 1, 1], [1, 0, 0]], dtype=bool),
        ),
    )
    return np.ascontiguousarray(np.stack(tables), dtype=np.bool_)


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
