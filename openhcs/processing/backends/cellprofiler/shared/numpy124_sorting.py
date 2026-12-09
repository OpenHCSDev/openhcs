from __future__ import annotations

import numpy as np

from openhcs.core.util.numba_runtime import njit


def _grouped_minimum_positions(
    values: np.ndarray,
    labels: np.ndarray,
    indexes: np.ndarray,
) -> np.ndarray:
    """Return SciPy minimum positions with NumPy 1.24 quicksort tie ordering."""
    value_array = np.asarray(values)
    label_array = np.asarray(labels)
    index_array = np.asarray(indexes, dtype=int)
    max_label = int(np.max(label_array)) if label_array.size else 0
    requested = index_array.ravel().copy()
    found = (requested >= 0) & (requested <= max_label)
    requested[~found] = max_label + 1
    order = _numpy124_aquicksort_indices(value_array.ravel())
    sorted_labels = label_array.ravel()[order]
    sorted_positions = np.arange(value_array.size, dtype=int)[order]
    minimum_positions = np.zeros(max_label + 2, dtype=int)
    minimum_positions[sorted_labels[::-1]] = sorted_positions[::-1]
    return minimum_positions[requested].reshape(index_array.shape)


@njit(cache=True)
def _numpy124_msb_numba(value: int) -> int:
    depth_limit = 0
    while value >> 1:
        value >>= 1
        depth_limit += 1
    return depth_limit


@njit(cache=True)
def _numpy124_aheapsort_indices_numba(
    values: np.ndarray, indices: np.ndarray, start: int, count: int
) -> None:
    n = count
    level = n >> 1
    while level > 0:
        temporary = indices[start + level - 1]
        parent = level
        child = level << 1
        while child <= n:
            if (
                child < n
                and values[indices[start + child - 1]] < values[indices[start + child]]
            ):
                child += 1
            if values[temporary] < values[indices[start + child - 1]]:
                indices[start + parent - 1] = indices[start + child - 1]
                parent = child
                child += child
            else:
                break
        indices[start + parent - 1] = temporary
        level -= 1
    while n > 1:
        temporary = indices[start + n - 1]
        indices[start + n - 1] = indices[start]
        n -= 1
        parent = 1
        child = 2
        while child <= n:
            if (
                child < n
                and values[indices[start + child - 1]] < values[indices[start + child]]
            ):
                child += 1
            if values[temporary] < values[indices[start + child - 1]]:
                indices[start + parent - 1] = indices[start + child - 1]
                parent = child
                child += child
            else:
                break
        indices[start + parent - 1] = temporary


_EMPTY_RETAINED_MASK = np.empty(0, dtype=np.bool_)


@njit(cache=True, inline="always")
def _numpy124_partition_has_retained(
    indices: np.ndarray, retained: np.ndarray, left: int, right: int
) -> bool:
    """A full ordering retains every partition; a selection owns its interest."""
    if retained.size == 0:
        return True
    for position in range(left, right + 1):
        if retained[indices[position]]:
            return True
    return False


@njit(cache=True)
def _numpy124_partition_indices_numba(
    values: np.ndarray, retained: np.ndarray
) -> np.ndarray:
    count = values.size
    indices = np.arange(count, dtype=np.int64)
    if count < 2:
        return indices
    stack_left = np.empty(128, dtype=np.int64)
    stack_right = np.empty(128, dtype=np.int64)
    stack_depth = np.empty(128, dtype=np.int64)
    stack_size = 0
    left = 0
    right = count - 1
    current_depth = _numpy124_msb_numba(count) * 2
    while True:
        active = _numpy124_partition_has_retained(indices, retained, left, right)
        if not active:
            if stack_size == 0:
                break
            stack_size -= 1
            left = stack_left[stack_size]
            right = stack_right[stack_size]
            current_depth = stack_depth[stack_size]
            continue
        if current_depth < 0:
            _numpy124_aheapsort_indices_numba(values, indices, left, right - left + 1)
            if stack_size == 0:
                break
            stack_size -= 1
            left = stack_left[stack_size]
            right = stack_right[stack_size]
            current_depth = stack_depth[stack_size]
            continue
        while right - left > 15:
            if not _numpy124_partition_has_retained(indices, retained, left, right):
                active = False
                break
            middle = left + (right - left >> 1)
            if values[indices[middle]] < values[indices[left]]:
                indices[middle], indices[left] = (indices[left], indices[middle])
            if values[indices[right]] < values[indices[middle]]:
                indices[right], indices[middle] = (indices[middle], indices[right])
            if values[indices[middle]] < values[indices[left]]:
                indices[middle], indices[left] = (indices[left], indices[middle])
            pivot_value = values[indices[middle]]
            scan_left = left
            scan_right = right - 1
            indices[middle], indices[scan_right] = (
                indices[scan_right],
                indices[middle],
            )
            while True:
                scan_left += 1
                while values[indices[scan_left]] < pivot_value:
                    scan_left += 1
                scan_right -= 1
                while pivot_value < values[indices[scan_right]]:
                    scan_right -= 1
                if scan_left >= scan_right:
                    break
                indices[scan_left], indices[scan_right] = (
                    indices[scan_right],
                    indices[scan_left],
                )
            pivot_slot = right - 1
            indices[scan_left], indices[pivot_slot] = (
                indices[pivot_slot],
                indices[scan_left],
            )
            if scan_left - left < right - scan_left:
                stack_left[stack_size] = scan_left + 1
                stack_right[stack_size] = right
                stack_size += 1
                right = scan_left - 1
            else:
                stack_left[stack_size] = left
                stack_right[stack_size] = scan_left - 1
                stack_size += 1
                left = scan_left + 1
            current_depth -= 1
            stack_depth[stack_size - 1] = current_depth
        insertion_index = left + 1
        while active and insertion_index <= right:
            current_index = indices[insertion_index]
            current_value = values[current_index]
            target = insertion_index
            previous = insertion_index - 1
            while target > left and current_value < values[indices[previous]]:
                indices[target] = indices[previous]
                target -= 1
                previous -= 1
            indices[target] = current_index
            insertion_index += 1
        if stack_size == 0:
            break
        stack_size -= 1
        left = stack_left[stack_size]
        right = stack_right[stack_size]
        current_depth = stack_depth[stack_size]
    return indices


def _numpy124_aquicksort_indices(values: np.ndarray) -> np.ndarray:
    return _numpy124_partition_indices_numba(
        np.asarray(values), _EMPTY_RETAINED_MASK
    )


@njit(cache=True)
def _numpy124_label_maximum_retention(
    values: np.ndarray,
    labels: np.ndarray,
    requested_labels: np.ndarray,
    max_label: int,
) -> np.ndarray:
    """Retain possible winners without changing the complete-sort tie order.

    NaNs do not define the legacy comparator's ordinary maximum ordering. Keep
    that complete domain so its existing sort and last-position behavior remains.
    """
    needed = np.zeros(max_label + 2, dtype=np.bool_)
    for label in requested_labels:
        needed[label if 0 <= label <= max_label else 0] = True
    maxima = np.empty(max_label + 2, dtype=values.dtype)
    seen = np.zeros(max_label + 2, dtype=np.bool_)
    for index in range(values.size):
        value = values[index]
        if value != value:
            return np.ones(values.size, dtype=np.bool_)
        label = labels[index]
        if label < 0 or label > max_label or not needed[label]:
            continue
        if not seen[label] or value > maxima[label]:
            maxima[label] = value
            seen[label] = True
    retained = np.zeros(values.size, dtype=np.bool_)
    for index in range(values.size):
        label = labels[index]
        if label < 0 or label > max_label or not needed[label]:
            continue
        retained[index] = values[index] == maxima[label]
    return retained


def _numpy124_ordered_label_maximum_indices(
    values: np.ndarray,
    labels: np.ndarray,
    requested_labels: np.ndarray,
    max_label: int,
) -> np.ndarray:
    """Project requested maxima from the same partition mechanism as full sort.

    Disjoint partitions without a retained position cannot change the relative
    order of retained positions. Their sorting work may therefore be omitted.
    """
    retained = _numpy124_label_maximum_retention(
        values, labels, requested_labels, max_label
    )
    order = _numpy124_partition_indices_numba(values, retained)
    return order[retained[order]]
