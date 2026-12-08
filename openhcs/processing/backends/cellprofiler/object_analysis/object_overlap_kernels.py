from __future__ import annotations

from enum import Enum
from typing import Tuple

import numpy as np


class DecimationMethod(Enum):
    KMEANS = "kmeans"
    SKELETON = "skeleton"


def _nan_divide(numerator: float, denominator: float) -> float:
    """Safe division that returns NaN for zero denominator."""
    if denominator == 0:
        return np.nan
    return float(numerator) / float(denominator)


def _compute_rand_index_ijv(
    gt_ijv: np.ndarray, test_ijv: np.ndarray, shape: Tuple[int, int]
) -> Tuple[float, float]:
    """
    Compute the Rand Index for IJV matrices.

    Based on the Omega Index from Collins (1988).
    """
    gt_bkgd = np.ones(shape, bool)
    if len(gt_ijv) > 0:
        gt_bkgd[gt_ijv[:, 0], gt_ijv[:, 1]] = False
    test_bkgd = np.ones(shape, bool)
    if len(test_ijv) > 0:
        test_bkgd[test_ijv[:, 0], test_ijv[:, 1]] = False
    gt_bkgd_coords = np.argwhere(gt_bkgd)
    test_bkgd_coords = np.argwhere(test_bkgd)
    if len(gt_bkgd_coords) > 0:
        gt_ijv = (
            np.vstack(
                [
                    gt_ijv,
                    np.column_stack(
                        [
                            gt_bkgd_coords,
                            np.zeros(
                                len(gt_bkgd_coords),
                                dtype=gt_ijv.dtype if len(gt_ijv) > 0 else np.int32,
                            ),
                        ]
                    ),
                ]
            )
            if len(gt_ijv) > 0
            else np.column_stack(
                [gt_bkgd_coords, np.zeros(len(gt_bkgd_coords), dtype=np.int32)]
            )
        )
    if len(test_bkgd_coords) > 0:
        test_ijv = (
            np.vstack(
                [
                    test_ijv,
                    np.column_stack(
                        [
                            test_bkgd_coords,
                            np.zeros(
                                len(test_bkgd_coords),
                                dtype=test_ijv.dtype if len(test_ijv) > 0 else np.int32,
                            ),
                        ]
                    ),
                ]
            )
            if len(test_ijv) > 0
            else np.column_stack(
                [test_bkgd_coords, np.zeros(len(test_bkgd_coords), dtype=np.int32)]
            )
        )
    if len(gt_ijv) == 0 or len(test_ijv) == 0:
        return (np.nan, np.nan)
    u = np.vstack(
        [
            np.column_stack([gt_ijv, np.zeros(gt_ijv.shape[0], dtype=np.int32)]),
            np.column_stack([test_ijv, np.ones(test_ijv.shape[0], dtype=np.int32)]),
        ]
    )
    order = np.lexsort([u[:, 2], u[:, 3], u[:, 0], u[:, 1]])
    u = u[order, :]
    first = np.hstack([[True], np.any(u[:-1, :] != u[1:, :], axis=1)])
    u = u[first, :]
    coord_changes = np.hstack(
        [
            [0],
            np.argwhere((u[:-1, 0] != u[1:, 0]) | (u[:-1, 1] != u[1:, 1])).flatten()
            + 1,
            [u.shape[0]],
        ]
    )
    coord_counts = coord_changes[1:] - coord_changes[:-1]
    rev_idx = np.repeat(np.arange(len(coord_counts)), coord_counts)
    count_test = np.bincount(rev_idx, u[:, 3]).astype(np.int64)
    count_gt = coord_counts - count_test
    n_coords = len(coord_counts)
    if n_coords < 2:
        return (1.0, 1.0)
    total_pairs = n_coords * (n_coords - 1) // 2
    agreements = 0
    for i in range(n_coords):
        for j in range(i + 1, min(i + 100, n_coords)):
            same_gt = count_gt[i] > 0 and count_gt[j] > 0
            same_test = count_test[i] > 0 and count_test[j] > 0
            if same_gt == same_test:
                agreements += 1
    sampled_pairs = min(total_pairs, n_coords * 50)
    rand_index = agreements / sampled_pairs if sampled_pairs > 0 else np.nan
    adjusted_rand_index = 2 * rand_index - 1 if not np.isnan(rand_index) else np.nan
    return (rand_index, adjusted_rand_index)


def _labels_to_ijv(labels: np.ndarray) -> np.ndarray:
    """Convert label image to IJV format (row, col, label)."""
    i, j = np.where(labels > 0)
    if len(i) == 0:
        return np.zeros((0, 3), dtype=np.int32)
    v = labels[i, j]
    return np.column_stack([i, j, v]).astype(np.int32)


def _compute_emd_simple(
    src_labels: np.ndarray,
    dest_labels: np.ndarray,
    max_points: int,
    max_distance: int,
    penalize_missing: bool,
) -> float:
    """
    Compute simplified Earth Mover's Distance between two label images.
    """
    src_mask = src_labels > 0
    dest_mask = dest_labels > 0
    src_area = np.sum(src_mask)
    dest_area = np.sum(dest_mask)
    if src_area == 0 and dest_area == 0:
        return 0.0
    if src_area == 0 or dest_area == 0:
        if penalize_missing:
            return max(src_area, dest_area) * max_distance
        return 0.0
    src_coords = np.argwhere(src_mask)
    dest_coords = np.argwhere(dest_mask)
    if len(src_coords) > max_points:
        idx = np.linspace(0, len(src_coords) - 1, max_points).astype(int)
        src_coords = src_coords[idx]
    if len(dest_coords) > max_points:
        idx = np.linspace(0, len(dest_coords) - 1, max_points).astype(int)
        dest_coords = dest_coords[idx]
    total_distance = 0.0
    for sc in src_coords:
        if len(dest_coords) == 0:
            total_distance += max_distance
            continue
        distances = np.sqrt(np.sum((dest_coords - sc) ** 2, axis=1))
        min_dist = np.min(distances)
        total_distance += min(min_dist, max_distance)
    return total_distance / len(src_coords) if len(src_coords) > 0 else 0.0


def compute_image_earth_movers_distance(
    ground_truth: np.ndarray,
    test: np.ndarray,
    max_distance: int,
    penalize_missing: bool,
    decimation_method: DecimationMethod,
    max_points: int,
) -> float:
    from scipy.spatial.distance import cdist

    gt_coords = np.argwhere(ground_truth)
    test_coords = np.argwhere(test)
    if len(gt_coords) == 0 or len(test_coords) == 0:
        if penalize_missing:
            return float(max_distance)
        return 0.0
    if len(gt_coords) > max_points:
        gt_coords = decimate_overlap_points(gt_coords, max_points, decimation_method)
    if len(test_coords) > max_points:
        test_coords = decimate_overlap_points(
            test_coords, max_points, decimation_method
        )
    distances = cdist(gt_coords, test_coords, metric="euclidean")
    distances = np.minimum(distances, max_distance)
    min_dist_gt_to_test = np.mean(np.min(distances, axis=1))
    min_dist_test_to_gt = np.mean(np.min(distances, axis=0))
    return float((min_dist_gt_to_test + min_dist_test_to_gt) / 2)


def decimate_overlap_points(
    coords: np.ndarray, max_points: int, method: DecimationMethod
) -> np.ndarray:
    del method
    indices = np.linspace(0, len(coords) - 1, max_points, dtype=int)
    return coords[indices]
