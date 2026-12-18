from __future__ import annotations

from functools import lru_cache

import numpy as np
from arraypipe.payload.numba_runtime import njit
from scipy.ndimage import distance_transform_edt
from scipy.ndimage import label



def eight_connectivity() -> np.ndarray:
    """Return an 8-connectivity structuring element."""
    return np.ones((3, 3), bool)


def _apply_lookup_table(
    image: np.ndarray, table: np.ndarray, *, border_value: bool = False
) -> np.ndarray:
    """Apply a centrosome-compatible 3x3 lookup-table projection."""
    image = np.asarray(image, dtype=bool)
    indexer = np.zeros(image.shape, dtype=np.int16)
    indexer[1:, 1:] += image[:-1, :-1] * 2**0
    indexer[1:, :] += image[:-1, :] * 2**1
    indexer[1:, :-1] += image[:-1, 1:] * 2**2
    indexer[:, 1:] += image[:, :-1] * 2**3
    indexer[:, :] += image[:, :] * 2**4
    indexer[:, :-1] += image[:, 1:] * 2**5
    indexer[:-1, 1:] += image[1:, :-1] * 2**6
    indexer[:-1, :] += image[1:, :] * 2**7
    indexer[:-1, :-1] += image[1:, 1:] * 2**8
    if border_value:
        indexer[0, :] |= 2**0 + 2**1 + 2**2
        indexer[-1, :] |= 2**6 + 2**7 + 2**8
        indexer[:, 0] |= 2**0 + 2**3 + 2**6
        indexer[:, -1] |= 2**2 + 2**5 + 2**8
    return table[indexer]


def _lookup_pattern(index: int) -> np.ndarray:
    """Return the boolean 3x3 neighborhood for one centrosome table index."""
    return np.array(
        [
            [index & 2**0, index & 2**1, index & 2**2],
            [index & 2**3, index & 2**4, index & 2**5],
            [index & 2**6, index & 2**7, index & 2**8],
        ],
        bool,
    )


def _cellprofiler_skeletonize(
    image: np.ndarray,
    mask: np.ndarray | None = None,
    ordering: np.ndarray | None = None,
) -> np.ndarray:
    """Port of ``centrosome.cpmorphology.skeletonize`` with a numba erosion loop."""

    if mask is None:
        masked_image = np.asarray(image, dtype=bool)
    else:
        masked_image = np.asarray(image, dtype=bool).copy()
        masked_image[~np.asarray(mask, dtype=bool)] = False

    if not np.any(masked_image):
        return masked_image.copy()

    if ordering is None:
        distance = distance_transform_edt(masked_image)
    else:
        distance = np.asarray(ordering)

    corner_score = _apply_lookup_table(
        masked_image, _cellprofiler_cornerness_table(), border_value=False
    )
    rows, cols = np.mgrid[0 : image.shape[0], 0 : image.shape[1]]
    result_mask = masked_image
    result = np.ascontiguousarray(result_mask, dtype=np.uint8)
    active_rows = np.ascontiguousarray(rows[result_mask], dtype=np.int32)
    active_cols = np.ascontiguousarray(cols[result_mask], dtype=np.int32)

    rng = np.random.RandomState(0)
    tiebreaker = rng.permutation(np.arange(int(np.prod(masked_image.shape))))
    tiebreaker.shape = masked_image.shape
    order = np.lexsort(
        (
            tiebreaker[result_mask],
            corner_score[result_mask],
            distance[result_mask],
        )
    )
    _skeletonize_loop_numba(
        result,
        active_rows,
        active_cols,
        np.ascontiguousarray(order, dtype=np.int32),
        _cellprofiler_skeletonize_table_uint8(),
    )

    skeleton = result.astype(bool)
    if mask is not None:
        skeleton[~mask] = image[~mask]
    return skeleton


@lru_cache(maxsize=1)
def _cellprofiler_cornerness_table() -> np.ndarray:
    return np.array([9 - np.sum(_lookup_pattern(index)) for index in range(512)])


def _cellprofiler_skeletonize_table_uint8() -> np.ndarray:
    return _cellprofiler_skeletonize_table().astype(np.uint8)


@lru_cache(maxsize=1)
def _cellprofiler_skeletonize_table() -> np.ndarray:

    isolated_center = _make_table(
        True,
        np.array([[0, 0, 0], [0, 1, 0], [0, 0, 0]], bool),
        np.array([[0, 0, 0], [0, 1, 0], [0, 0, 0]], bool),
    )
    return isolated_center & np.array(
        [
            label(_lookup_pattern(index), eight_connectivity())[1]
            != label(_lookup_pattern(index & ~(2**4)), eight_connectivity())[1]
            or np.sum(_lookup_pattern(index)) < 3
            for index in range(512)
        ],
        dtype=bool,
    )


@lru_cache(maxsize=1)
def _cellprofiler_branchpoints_table() -> np.ndarray:

    four_connectivity = np.array(
        [[False, True, False], [True, True, True], [False, True, False]],
        dtype=bool,
    )
    return np.array(
        [
            _lookup_pattern(index)[1, 1]
            and label(_lookup_pattern(index - 2**4), four_connectivity)[1] > 2
            for index in range(512)
        ],
        dtype=bool,
    )


@lru_cache(maxsize=1)
def _cellprofiler_endpoints_table() -> np.ndarray:
    return np.array(
        [
            _lookup_pattern(index)[1, 1] and np.sum(_lookup_pattern(index)) <= 2
            for index in range(512)
        ],
        dtype=bool,
    )


def _make_table(
    value: bool,
    pattern: np.ndarray,
    care: np.ndarray,
) -> np.ndarray:
    def matches(index: int, bit: int, row: int, column: int) -> bool:
        return (((index & 2**bit) > 0) == pattern[row, column]) or not care[
            row,
            column,
        ]

    return np.array(
        [
            (
                value
                if (
                    matches(index, 0, 0, 0)
                    and matches(index, 1, 0, 1)
                    and matches(index, 2, 0, 2)
                    and matches(index, 3, 1, 0)
                    and matches(index, 4, 1, 1)
                    and matches(index, 5, 1, 2)
                    and matches(index, 6, 2, 0)
                    and matches(index, 7, 2, 1)
                    and matches(index, 8, 2, 2)
                )
                else not value
            )
            for index in range(512)
        ],
        bool,
    )


@njit(cache=True)
def _skeletonize_loop_numba(
    result: np.ndarray,
    rows: np.ndarray,
    cols: np.ndarray,
    order: np.ndarray,
    table: np.ndarray,
) -> None:
    height, width = result.shape
    for order_index in range(order.shape[0]):
        pixel_index = order[order_index]
        row = rows[pixel_index]
        col = cols[pixel_index]
        if result[row, col] == 0:
            continue

        # Preserve Centrosome's compiled border behavior exactly. Its lower
        # neighbor checks are intentionally nested under the upper-row guard.
        table_index = 16
        if row > 0:
            if col > 0 and result[row - 1, col - 1]:
                table_index += 1
            if result[row - 1, col]:
                table_index += 2
            if col < width - 1 and result[row - 1, col + 1]:
                table_index += 4
            if col > 0 and result[row, col - 1]:
                table_index += 8
            if col < width - 1 and result[row, col + 1]:
                table_index += 32
            if row < height - 1:
                if col > 0 and result[row + 1, col - 1]:
                    table_index += 64
                if result[row + 1, col]:
                    table_index += 128
                if col < width - 1 and result[row + 1, col + 1]:
                    table_index += 256
        result[row, col] = table[table_index]


def branchpoints(skeleton: np.ndarray) -> np.ndarray:
    """Find branchpoints in a skeleton using CellProfiler's lookup semantics."""
    return _apply_lookup_table(
        skeleton, _cellprofiler_branchpoints_table(), border_value=False
    )


def endpoints(skeleton: np.ndarray) -> np.ndarray:
    """Find endpoints in a skeleton using CellProfiler's lookup semantics."""
    return _apply_lookup_table(
        skeleton, _cellprofiler_endpoints_table(), border_value=False
    )
