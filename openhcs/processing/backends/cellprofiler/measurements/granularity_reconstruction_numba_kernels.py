from __future__ import annotations

import numpy as np
from arraypipe.util.numba_runtime import njit


@njit(cache=True)
def _granularity_reconstruction_radius_one_numba(
    seed: np.ndarray,
    mask: np.ndarray,
) -> np.ndarray:
    """Exact 4-connected grayscale reconstruction-by-dilation."""
    queue_rows = np.empty(seed.size, dtype=np.int64)
    queue_cols = np.empty(seed.size, dtype=np.int64)
    queued = np.empty(seed.shape, dtype=np.bool_)
    return _granularity_reconstruction_radius_one_numba_with_queue(
        seed,
        mask,
        queue_rows,
        queue_cols,
        queued,
    )


@njit(cache=True)
def _granularity_reconstruction_radius_one_numba_with_queue(
    seed: np.ndarray,
    mask: np.ndarray,
    queue_rows: np.ndarray,
    queue_cols: np.ndarray,
    queued: np.ndarray,
) -> np.ndarray:
    """Exact 4-connected grayscale reconstruction-by-dilation using caller scratch."""
    height, width = seed.shape
    output = seed.copy()
    queued.fill(False)

    head = 0
    tail = 0
    queue_count = 0
    queue_capacity = queue_rows.size

    for row in range(height):
        for column in range(width):
            value = output[row, column]
            if row > 0 and output[row - 1, column] > value:
                value = output[row - 1, column]
            if column > 0 and output[row, column - 1] > value:
                value = output[row, column - 1]
            mask_value = mask[row, column]
            if value > mask_value:
                value = mask_value
            output[row, column] = value

    for row in range(height - 1, -1, -1):
        for column in range(width - 1, -1, -1):
            value = output[row, column]
            if row + 1 < height and output[row + 1, column] > value:
                value = output[row + 1, column]
            if column + 1 < width and output[row, column + 1] > value:
                value = output[row, column + 1]
            mask_value = mask[row, column]
            if value > mask_value:
                value = mask_value
            output[row, column] = value

            if _granularity_reconstruction_can_raise_any_neighbor(
                output,
                mask,
                value,
                row,
                column,
            ):
                tail, queue_count = _granularity_reconstruction_enqueue(
                    queue_rows,
                    queue_cols,
                    queued,
                    row,
                    column,
                    tail,
                    queue_count,
                    queue_capacity,
                )

    while queue_count > 0:
        row = queue_rows[head]
        column = queue_cols[head]
        queued[row, column] = False
        head += 1
        if head == queue_capacity:
            head = 0
        queue_count -= 1

        value = output[row, column]
        if row > 0:
            tail, queue_count = _granularity_reconstruction_update_neighbor(
                output,
                mask,
                row - 1,
                column,
                value,
                queue_rows,
                queue_cols,
                queued,
                tail,
                queue_count,
                queue_capacity,
            )
        if row + 1 < height:
            tail, queue_count = _granularity_reconstruction_update_neighbor(
                output,
                mask,
                row + 1,
                column,
                value,
                queue_rows,
                queue_cols,
                queued,
                tail,
                queue_count,
                queue_capacity,
            )
        if column > 0:
            tail, queue_count = _granularity_reconstruction_update_neighbor(
                output,
                mask,
                row,
                column - 1,
                value,
                queue_rows,
                queue_cols,
                queued,
                tail,
                queue_count,
                queue_capacity,
            )
        if column + 1 < width:
            tail, queue_count = _granularity_reconstruction_update_neighbor(
                output,
                mask,
                row,
                column + 1,
                value,
                queue_rows,
                queue_cols,
                queued,
                tail,
                queue_count,
                queue_capacity,
            )
    return output


@njit(cache=True)
def _granularity_reconstruction_can_raise_any_neighbor(
    output: np.ndarray,
    mask: np.ndarray,
    value: float,
    row: int,
    column: int,
) -> bool:
    height, width = output.shape
    if (
        row > 0
        and output[row - 1, column] < value
        and output[row - 1, column] < mask[row - 1, column]
    ):
        return True
    if (
        row + 1 < height
        and output[row + 1, column] < value
        and output[row + 1, column] < mask[row + 1, column]
    ):
        return True
    if (
        column > 0
        and output[row, column - 1] < value
        and output[row, column - 1] < mask[row, column - 1]
    ):
        return True
    return (
        column + 1 < width
        and output[row, column + 1] < value
        and output[row, column + 1] < mask[row, column + 1]
    )


@njit(cache=True)
def _granularity_reconstruction_update_neighbor(
    output: np.ndarray,
    mask: np.ndarray,
    row: int,
    column: int,
    source_value: float,
    queue_rows: np.ndarray,
    queue_cols: np.ndarray,
    queued: np.ndarray,
    tail: int,
    queue_count: int,
    queue_capacity: int,
) -> tuple[int, int]:
    candidate = source_value
    mask_value = mask[row, column]
    if candidate > mask_value:
        candidate = mask_value
    if candidate <= output[row, column]:
        return tail, queue_count
    output[row, column] = candidate
    return _granularity_reconstruction_enqueue(
        queue_rows,
        queue_cols,
        queued,
        row,
        column,
        tail,
        queue_count,
        queue_capacity,
    )


@njit(cache=True)
def _granularity_reconstruction_enqueue(
    queue_rows: np.ndarray,
    queue_cols: np.ndarray,
    queued: np.ndarray,
    row: int,
    column: int,
    tail: int,
    queue_count: int,
    queue_capacity: int,
) -> tuple[int, int]:
    if queued[row, column]:
        return tail, queue_count
    queued[row, column] = True
    queue_rows[tail] = row
    queue_cols[tail] = column
    tail += 1
    if tail == queue_capacity:
        tail = 0
    queue_count += 1
    return tail, queue_count
