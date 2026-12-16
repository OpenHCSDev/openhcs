"""
Quality Metrics for MIST Algorithm

Functions for computing correlation quality and adaptive thresholds.
"""
from __future__ import annotations


import logging
from typing import List, Tuple

from arraypipe.util.import_utils import optional_import_placeholder

# Import CuPy as an optional dependency
cp = optional_import_placeholder("cupy")


def compute_correlation_quality_gpu(region1: cp.ndarray, region2: cp.ndarray) -> float:  # type: ignore
    """GPU-only normalized cross-correlation quality metric."""
    # Validate input regions have same shape
    if region1.shape != region2.shape:
        return 0.0

    # Check for empty or single-pixel regions
    if region1.size <= 1:
        return 0.0

    r1_flat = region1.flatten()
    r2_flat = region2.flatten()

    # Normalize (GPU)
    r1_mean = cp.mean(r1_flat)
    r2_mean = cp.mean(r2_flat)
    r1_norm = r1_flat - r1_mean
    r2_norm = r2_flat - r2_mean

    # Correlation (GPU)
    numerator = cp.sum(r1_norm * r2_norm)
    denom1 = cp.sqrt(cp.sum(r1_norm**2))
    denom2 = cp.sqrt(cp.sum(r2_norm**2))

    # Avoid division by zero with more robust threshold (GPU)
    eps = cp.finfo(cp.float32).eps * 1000.0
    correlation = cp.where(
        (denom1 > eps) & (denom2 > eps),
        cp.abs(numerator / (denom1 * denom2)),
        cp.float32(0.0),
    )

    return float(correlation)


def compute_correlation_quality_gpu_aligned(region1: cp.ndarray, region2: cp.ndarray, dx: float, dy: float) -> float:  # type: ignore
    """
    GPU-only normalized cross-correlation quality metric after applying computed shift.

    This measures how well the regions align after applying the phase correlation shift.
    """
    # Convert shifts to integer pixels for alignment
    shift_x = int(round(dx))
    shift_y = int(round(dy))

    # Get region dimensions
    h1, w1 = region1.shape
    h2, w2 = region2.shape

    # Calculate overlap region after applying shift
    # For horizontal alignment: region1 is left, region2 is right
    # For vertical alignment: region1 is top, region2 is bottom

    # Determine overlap bounds considering the shift
    if abs(shift_x) >= min(w1, w2) or abs(shift_y) >= min(h1, h2):
        # No overlap after shift
        return 0.0

    # Calculate actual overlap region
    if shift_x >= 0:
        # region2 shifted right
        x1_start = max(0, shift_x)
        x1_end = min(w1, w2 + shift_x)
        x2_start = max(0, -shift_x)
        x2_end = min(w2, w1 - shift_x)
    else:
        # region2 shifted left
        x1_start = max(0, -shift_x)
        x1_end = min(w1, w2 - shift_x)
        x2_start = max(0, shift_x)
        x2_end = min(w2, w1 + shift_x)

    if shift_y >= 0:
        # region2 shifted down
        y1_start = max(0, shift_y)
        y1_end = min(h1, h2 + shift_y)
        y2_start = max(0, -shift_y)
        y2_end = min(h2, h1 - shift_y)
    else:
        # region2 shifted up
        y1_start = max(0, -shift_y)
        y1_end = min(h1, h2 - shift_y)
        y2_start = max(0, shift_y)
        y2_end = min(h2, h1 + shift_y)

    # Extract aligned overlap regions
    if any(
        end <= start
        for start, end in (
            (x1_start, x1_end),
            (y1_start, y1_end),
            (x2_start, x2_end),
            (y2_start, y2_end),
        )
    ):
        return 0.0

    aligned_region1 = region1[y1_start:y1_end, x1_start:x1_end]
    aligned_region2 = region2[y2_start:y2_end, x2_start:x2_end]

    # Ensure regions have the same size
    min_h = min(aligned_region1.shape[0], aligned_region2.shape[0])
    min_w = min(aligned_region1.shape[1], aligned_region2.shape[1])

    if min_h <= 0 or min_w <= 0:
        return 0.0

    aligned_region1 = aligned_region1[:min_h, :min_w]
    aligned_region2 = aligned_region2[:min_h, :min_w]

    # Compute normalized cross-correlation on aligned regions
    return compute_correlation_quality_gpu(aligned_region1, aligned_region2)


def compute_adaptive_quality_threshold(
    all_qualities: List[float],
    base_threshold: float = 0.3,
    percentile_threshold: float = 0.25,
) -> float:
    """
    Compute adaptive quality threshold based on distribution of correlation values.

    Based on NIST stage model validation approach.
    """
    if not all_qualities:
        return base_threshold

    qualities_array = cp.array(all_qualities)

    # Remove invalid correlations
    valid_qualities = qualities_array[qualities_array >= 0]

    if len(valid_qualities) == 0:
        return base_threshold

    # Use percentile-based threshold
    percentile_value = float(cp.percentile(valid_qualities, percentile_threshold * 100))

    # Ensure minimum threshold
    adaptive_threshold = max(base_threshold, percentile_value)

    return adaptive_threshold


def validate_translation_consistency(
    translations: List[Tuple[float, float, float]],
    expected_spacing: Tuple[float, float],
    tolerance_factor: float = 0.2,
    min_quality: float = 0.3,
) -> List[bool]:
    """
    Validate translation consistency against expected grid spacing.

    Based on NIST stage model validation.
    """
    expected_dx, expected_dy = expected_spacing
    tolerance_dx = expected_dx * tolerance_factor
    tolerance_dy = expected_dy * tolerance_factor

    valid_flags = []

    for dy, dx, quality in translations:
        # Check if displacement is within expected range
        dx_valid = abs(dx - expected_dx) <= tolerance_dx
        dy_valid = abs(dy - expected_dy) <= tolerance_dy
        quality_valid = quality >= min_quality  # Minimum quality threshold

        is_valid = dx_valid and dy_valid and quality_valid
        valid_flags.append(is_valid)

    return valid_flags


def log_coordinate_transformation(
    original_dy: float,
    original_dx: float,
    tile_dy: float,
    tile_dx: float,
    direction: str,
    tile_index: Tuple[int, int],
) -> None:
    """
    Log coordinate transformation details for debugging.
    """
    logging.info(f"Coordinate Transform - Tile {tile_index}, Direction: {direction}")
    logging.info(
        f"  Original (overlap coords): dy={original_dy:.2f}, dx={original_dx:.2f}"
    )
    logging.info(f"  Transformed (tile coords): dy={tile_dy:.2f}, dx={tile_dx:.2f}")
    logging.info(
        f"  Delta: dy_delta={tile_dy-original_dy:.2f}, dx_delta={tile_dx-original_dx:.2f}"
    )
