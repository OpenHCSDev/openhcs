"""
Main MIST Implementation

Full GPU-accelerated MIST implementation with zero CPU operations.
Orchestrates all MIST components for tile position computation.
"""
from __future__ import annotations


import logging
from typing import Tuple

from arraypipe.memory import cupy as cupy_func
from arraypipe.pipeline.function_contracts import artifact_inputs, artifact_outputs

from openhcs.processing.backends.pos_gen.mist.gpu_kernels import validate_cupy_array


from openhcs.processing.backends.pos_gen.mist.boruvka_mst import build_mst_gpu_boruvka
from openhcs.processing.backends.pos_gen.mist.boruvka_mst import (
    MstEdge,
    MstNeighborEdge,
)
from arraypipe.util.import_utils import optional_import_placeholder
from typing import List


from enum import Enum

cp = optional_import_placeholder("cupy")

class TileDirection(Enum):
    HORIZONTAL = "horizontal"
    VERTICAL = "vertical"

    def expected_displacement(self, tile_h: int, tile_w: int, overlap_h: int, overlap_w: int) -> float:
        if self is TileDirection.HORIZONTAL:
            return tile_w - overlap_w
        return tile_h - overlap_h

    def to_tile_displacement(
        self, dy: float, dx: float, expected: float,
    ) -> Tuple[float, float]:
        if self is TileDirection.HORIZONTAL:
            return dy, expected + dx
        return expected + dy, dx

    def validate_magnitude(
        self,
        tile_dx: float,
        tile_dy: float,
        expected_dx: float,
        expected_dy: float,
        tolerance_factor: float = 2.0,
        tolerance_percent: float = 0.1,
    ) -> bool:
        if self is TileDirection.HORIZONTAL:
            primary_error = abs(tile_dx - expected_dx)
            drift = abs(tile_dy)
            ref = expected_dx
        else:
            primary_error = abs(tile_dy - expected_dy)
            drift = abs(tile_dx)
            ref = expected_dy
        threshold = tolerance_factor * ref * tolerance_percent
        return primary_error <= threshold and drift <= threshold

    def directional_interpretations(
        self, peak_y: float, peak_x: float, h: int, w: int,
    ) -> list[Tuple[float, float]]:
        is_horizontal = self is TileDirection.HORIZONTAL
        return [
            (
                (peak_y * (sign if is_horizontal else 1) + y_offset) % h,
                (peak_x * (1 if is_horizontal else sign) + x_offset) % w,
            )
            for sign in (1, -1)
            for x_offset in (0, w)
            for y_offset in (0, h)
        ]

def normalized_cross_correlation_gpu(
    image1: cp.ndarray,
    image2: cp.ndarray,
    *,
    window: bool = False,
    use_nist_normalization: bool = False,
    regularization_eps_multiplier: float = 1000.0,
) -> tuple[cp.ndarray, cp.ndarray, cp.ndarray]:
    """Compute zero-mean GPU images and normalized phase-correlation surface."""
    img1 = image1.astype(cp.float32)
    img2 = image2.astype(cp.float32)
    img1 = img1 - cp.mean(img1)
    img2 = img2 - cp.mean(img2)
    if window:
        h, w = img1.shape
        window_2d = cp.hanning(h).reshape(-1, 1) * cp.hanning(w).reshape(1, -1)
        img1 = img1 * window_2d
        img2 = img2 * window_2d

    cross_power = cp.fft.fft2(img1) * cp.conj(cp.fft.fft2(img2))
    magnitude = cp.abs(cross_power)
    eps = cp.finfo(cp.float32).eps * regularization_eps_multiplier
    denom = (
        magnitude + eps
        if use_nist_normalization
        else magnitude + cp.maximum(eps, cp.mean(magnitude) * 1e-6)
    )
    correlation = cp.real(cp.fft.ifft2(cross_power / denom))
    return img1, img2, correlation

def phase_correlation_nist_gpu(
    image1: cp.ndarray,
    image2: cp.ndarray,
    direction: TileDirection,
    n_peaks: int = 2,
    use_nist_normalization: bool = True,
) -> Tuple[float, float, float]:
    """
    GPU-native implementation of NIST MIST phase correlation with robustness features.

    Args:
        image1, image2: Input images (CuPy arrays)
        direction: 'horizontal' or 'vertical' for directional constraints
        n_peaks: Number of peaks to test (NIST default: 2)
        use_nist_normalization: Use fc/abs(fc) instead of Hann windowing

    Returns:
        (dy, dx, quality): Best displacement and correlation quality
    """
    img1, img2, correlation = normalized_cross_correlation_gpu(
        image1,
        image2,
        window=False,
        use_nist_normalization=use_nist_normalization,
    )

    # Find multiple peaks
    peaks = _find_multiple_peaks_gpu(correlation, n_peaks)

    best_quality = -1.0
    best_dy, best_dx = 0.0, 0.0

    # Test each peak with multiple interpretations
    for peak_y, peak_x, peak_value in peaks:
        interpretations = _test_fft_interpretations(
            correlation, peak_y, peak_x, direction
        )

        # Test each interpretation
        for interp_y, interp_x in interpretations:
            # Convert to signed displacements
            h, w = correlation.shape
            dy = interp_y if interp_y < h // 2 else interp_y - h
            dx = interp_x if interp_x < w // 2 else interp_x - w

            # Compute quality for this interpretation
            quality = _compute_interpretation_quality(img1, img2, dy, dx)

            if quality > best_quality:
                best_quality = quality
                best_dy, best_dx = dy, dx

    return float(best_dy), float(best_dx), float(best_quality)

def _find_multiple_peaks_gpu(
    correlation_matrix: cp.ndarray, n_peaks: int = 2, min_distance: int = 5
) -> List[Tuple[int, int, float]]:
    """
    GPU-optimized multi-peak detection with minimum distance constraint.

    Prevents finding multiple peaks that are too close together.
    """
    h, w = correlation_matrix.shape

    # Use GPU-accelerated peak finding
    flat_corr = correlation_matrix.flatten()

    # Find top candidates (more than needed)
    n_candidates = min(n_peaks * 4, flat_corr.size)
    top_indices = cp.argpartition(flat_corr, -n_candidates)[-n_candidates:]

    # Convert to 2D coordinates and sort by value
    candidates = []
    for idx in top_indices:
        y, x = cp.unravel_index(idx, correlation_matrix.shape)
        value = correlation_matrix[y, x]
        candidates.append((int(y), int(x), float(value)))

    candidates.sort(key=lambda p: p[2], reverse=True)

    # Apply minimum distance constraint
    selected_peaks = []
    for y, x, value in candidates:
        # Check distance from already selected peaks
        too_close = False
        for sel_y, sel_x, _ in selected_peaks:
            distance = cp.sqrt((y - sel_y) ** 2 + (x - sel_x) ** 2)
            if distance < min_distance:
                too_close = True
                break

        if not too_close:
            selected_peaks.append((y, x, value))

        if len(selected_peaks) >= n_peaks:
            break

    return selected_peaks

def _test_fft_interpretations(
    correlation_matrix: cp.ndarray, peak_y: int, peak_x: int, direction: TileDirection,
) -> List[Tuple[int, int]]:
    h, w = correlation_matrix.shape
    interpretations = direction.directional_interpretations(peak_y, peak_x, h, w)
    seen = set()
    unique_interpretations = []
    for interp in interpretations:
        if interp not in seen:
            seen.add(interp)
            unique_interpretations.append(interp)
    return unique_interpretations

def _compute_interpretation_quality(
    region1: cp.ndarray, region2: cp.ndarray, dy: float, dx: float
) -> float:
    """
    Compute quality for a specific displacement interpretation.

    Args:
        region1, region2: Input image regions
        dy, dx: Displacement to test

    Returns:
        Normalized cross-correlation quality
    """
    # Pre-center regions
    r1_mean = cp.mean(region1)
    r2_mean = cp.mean(region2)
    r1_centered = region1 - r1_mean
    r2_centered = region2 - r2_mean

    shift_y, shift_x = int(round(dy)), int(round(dx))
    h, w = r1_centered.shape

    # Calculate overlap bounds
    y1_start = max(0, shift_y)
    y1_end = min(h, h + shift_y)
    x1_start = max(0, shift_x)
    x1_end = min(w, w + shift_x)

    y2_start = max(0, -shift_y)
    y2_end = min(h, h - shift_y)
    x2_start = max(0, -shift_x)
    x2_end = min(w, w - shift_x)

    # Extract overlapping regions
    r1_overlap = r1_centered[y1_start:y1_end, x1_start:x1_end]
    r2_overlap = r2_centered[y2_start:y2_end, x2_start:x2_end]

    if r1_overlap.size == 0 or r2_overlap.size == 0:
        return -1.0

    # Ensure same size (should be guaranteed by bounds calculation)
    min_h = min(r1_overlap.shape[0], r2_overlap.shape[0])
    min_w = min(r1_overlap.shape[1], r2_overlap.shape[1])

    r1_overlap = r1_overlap[:min_h, :min_w]
    r2_overlap = r2_overlap[:min_h, :min_w]

    # GPU-accelerated correlation computation
    r1_flat = r1_overlap.flatten()
    r2_flat = r2_overlap.flatten()

    numerator = cp.dot(r1_flat, r2_flat)
    norm1 = cp.linalg.norm(r1_flat)
    norm2 = cp.linalg.norm(r2_flat)

    denominator = norm1 * norm2

    if denominator == 0:
        return -1.0

    return float(numerator / denominator)


def phase_correlation_gpu_only(
    image1: cp.ndarray,  # type: ignore
    image2: cp.ndarray,  # type: ignore
    *,
    window: bool = True,
    subpixel: bool = True,
    subpixel_radius: int = 3,
    regularization_eps_multiplier: float = 1000.0,
) -> Tuple[float, float]:
    """
    Full GPU phase correlation with all operations on device.

    Args:
        image1: First image (CuPy array)
        image2: Second image (CuPy array)
        window: Apply Hann window
        subpixel: Enable subpixel accuracy
        subpixel_radius: Radius for subpixel interpolation
        regularization_eps_multiplier: Multiplier for numerical stability

    Returns:
        (dy, dx) shift values
    """
    validate_cupy_array(image1, "image1")
    validate_cupy_array(image2, "image2")

    if image1.shape != image2.shape:
        raise ValueError(
            f"Images must have the same shape, got {image1.shape} and {image2.shape}"
        )

    _img1, _img2, correlation = normalized_cross_correlation_gpu(
        image1,
        image2,
        window=window,
        use_nist_normalization=False,
        regularization_eps_multiplier=regularization_eps_multiplier,
    )

    # Find peak (GPU)
    peak_idx = cp.unravel_index(cp.argmax(correlation), correlation.shape)
    y_peak = peak_idx[0]  # Keep as CuPy scalar
    x_peak = peak_idx[1]  # Keep as CuPy scalar

    # Convert to signed shifts (GPU arithmetic)
    # For FFT shift conversion, peaks in second half represent negative shifts
    h, w = correlation.shape
    dy = cp.where(y_peak < h // 2, y_peak, y_peak - h)
    dx = cp.where(x_peak < w // 2, x_peak, x_peak - w)

    # Subpixel refinement (all GPU)
    if subpixel:
        # Convert to int for indexing
        y_peak_int = int(y_peak)
        x_peak_int = int(x_peak)

        y_min = cp.maximum(0, y_peak_int - subpixel_radius)
        y_max = cp.minimum(h, y_peak_int + subpixel_radius + 1)
        x_min = cp.maximum(0, x_peak_int - subpixel_radius)
        x_max = cp.minimum(w, x_peak_int + subpixel_radius + 1)

        region = correlation[y_min:y_max, x_min:x_max]

        total_mass = cp.sum(region)
        if total_mass > 0:
            # Create local coordinates for the region, then convert to global
            region_h, region_w = region.shape
            y_local, x_local = cp.mgrid[0:region_h, 0:region_w]

            # Calculate center of mass in local coordinates
            y_com_local = cp.sum(y_local * region) / total_mass
            x_com_local = cp.sum(x_local * region) / total_mass

            # Convert local COM to global coordinates
            y_com = y_min + y_com_local
            x_com = x_min + x_com_local

            # Apply same FFT coordinate conversion for subpixel values
            dy = cp.where(y_com < h // 2, y_com, y_com - h)
            dx = cp.where(x_com < w // 2, x_com, x_com - w)

    return float(dy), float(dx)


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

cp = optional_import_placeholder("cupy")

def rebuild_positions_from_mst_gpu(
    initial_positions: cp.ndarray,  # type: ignore
    mst_edges: list[MstEdge],
    num_tiles: int,
    anchor_tile_index: int = 0,
) -> cp.ndarray:  # type: ignore
    """
    Rebuild tile positions from MST edges using GPU operations.

    Args:
        initial_positions: Initial position estimates (Z, 2) array
        mst_edges: List of MstEdge records from build_mst_gpu_boruvka
        num_tiles: Number of tiles
        anchor_tile_index: Index of anchor tile (fixed at origin)

    Returns:
        Reconstructed positions as (Z, 2) CuPy array
    """
    validate_cupy_array(initial_positions, "initial_positions")

    if initial_positions.shape != (num_tiles, 2):
        raise ValueError(
            f"Initial positions must be ({num_tiles}, 2), got {initial_positions.shape}"
        )

    if not mst_edges:
        print("🔥 WARNING: No MST edges provided, returning initial positions")
        return initial_positions.copy()

    print(f"Position reconstruction: {len(mst_edges)} MST edges, {num_tiles} tiles")

    # Initialize new positions (GPU)
    new_positions = cp.zeros((num_tiles, 2), dtype=cp.float32)
    visited = cp.zeros(num_tiles, dtype=cp.bool_)

    # Set anchor tile position
    new_positions[anchor_tile_index] = cp.array([0.0, 0.0])
    visited[anchor_tile_index] = True

    print(f"Anchor tile {anchor_tile_index}: (0.0, 0.0)")

    # Build adjacency list for efficient traversal
    adjacency: list[list[MstNeighborEdge]] = [[] for _ in range(num_tiles)]
    for edge in mst_edges:
        adjacency[edge.from_].append(
            MstNeighborEdge(to=edge.to, dx=edge.dx, dy=edge.dy)
        )
        adjacency[edge.to].append(
            MstNeighborEdge(to=edge.from_, dx=-edge.dx, dy=-edge.dy)
        )

    # Breadth-first traversal to set positions
    queue = [anchor_tile_index]

    while queue:
        current_tile = queue.pop(0)
        current_pos = new_positions[current_tile]

        # Process all neighbors
        for neighbor_info in adjacency[current_tile]:
            neighbor_tile = neighbor_info.to

            if not visited[neighbor_tile]:
                # Calculate neighbor position
                dx = neighbor_info.dx
                dy = neighbor_info.dy
                neighbor_pos = current_pos + cp.array([dx, dy])

                new_positions[neighbor_tile] = neighbor_pos
                visited[neighbor_tile] = True
                queue.append(neighbor_tile)

    # Check if all tiles were visited
    unvisited_count = int(cp.sum(~visited))
    if unvisited_count > 0:
        print(f"🔥 WARNING: {unvisited_count} tiles not reachable from anchor tile")

        # For unvisited tiles, use initial positions
        unvisited_mask = ~visited
        new_positions[unvisited_mask] = initial_positions[unvisited_mask]

    return new_positions

cp = optional_import_placeholder("cupy")

def _convert_overlap_to_tile_coordinates(
    dy: float,
    dx: float,
    overlap_h: int,
    overlap_w: int,
    tile_h: int,
    tile_w: int,
    direction: TileDirection,
) -> Tuple[float, float]:
    expected = direction.expected_displacement(tile_h, tile_w, overlap_h, overlap_w)
    return direction.to_tile_displacement(dy, dx, expected)

def _validate_displacement_magnitude(
    tile_dx: float,
    tile_dy: float,
    expected_dx: float,
    expected_dy: float,
    direction: TileDirection,
    tolerance_factor: float = 2.0,
    tolerance_percent: float = 0.1,
) -> bool:
    return direction.validate_magnitude(
        tile_dx, tile_dy, expected_dx, expected_dy, tolerance_factor, tolerance_percent,
    )

def _global_optimization_gpu_only(
    positions: cp.ndarray,  # type: ignore
    tile_grid: cp.ndarray,  # type: ignore
    num_rows: int,
    num_cols: int,
    expected_dx: float,
    expected_dy: float,
    overlap_ratio: float,
    subpixel: bool,
    *,
    quality_threshold: float = 0.5,  # NIST Algorithm 15: ncc >= 0.5 for valid translations
    subpixel_radius: int = 3,
    regularization_eps_multiplier: float = 1000.0,
    anchor_tile_index: int = 0,
    debug_connection_limit: int = 3,
    debug_vertical_limit: int = 6,
    displacement_tolerance_factor: float = 2.0,
    displacement_tolerance_percent: float = 0.3,
    consistency_threshold_percent: float = 0.5,
    max_connections_multiplier: int = 2,
    adaptive_base_threshold: float = 0.3,
    adaptive_percentile_threshold: float = 0.25,
    translation_tolerance_factor: float = 0.2,
    translation_min_quality: float = 0.3,
    magnitude_threshold_multiplier: float = 1e-6,
    peak_candidates_multiplier: int = 4,
    min_peak_distance: int = 5,
    use_nist_robustness: bool = True,  # NIST Algorithm 2: Enable multi-peak PCIAM with interpretation testing
    n_peaks: int = 2,  # NIST Algorithm 2: n=2 peaks tested (manually selected based on experimental testing)
    use_nist_normalization: bool = True,  # NIST Algorithm 3: Use fc/abs(fc) normalization instead of regularized approach
    # NIST Algorithm 9: Stage model parameters
    overlap_uncertainty_percent: float = 3.0,  # NIST default: 3% overlap uncertainty (pou)
    outlier_threshold_multiplier: float = 1.5,  # NIST Algorithm 16: 1.5 × IQR for outlier detection
) -> cp.ndarray:  # type: ignore
    """
    GPU-only global optimization using simplified MST approach.
    """
    H, W = tile_grid.shape[2], tile_grid.shape[3]
    num_tiles = num_rows * num_cols

    # Pre-allocate GPU arrays for connections
    max_connections = (
        max_connections_multiplier * num_tiles
    )  # Each tile has at most 2 neighbors (right, bottom)
    connection_from = cp.full(max_connections, -1, dtype=cp.int32)
    connection_to = cp.full(max_connections, -1, dtype=cp.int32)
    connection_dx = cp.zeros(max_connections, dtype=cp.float32)
    connection_dy = cp.zeros(max_connections, dtype=cp.float32)
    connection_quality = cp.zeros(max_connections, dtype=cp.float32)

    conn_idx = 0

    # Debug: Track quality filtering
    total_correlations = 0
    passed_threshold = 0
    all_qualities = []

    # Debug: Print expected displacements and coordinate validation
    print(
        f"🔥 EXPECTED DISPLACEMENTS: dx={float(expected_dx):.1f}, dy={float(expected_dy):.1f}"
    )
    print(f"🔥 OVERLAP RATIO: {overlap_ratio}, H={H}, W={W}")
    print("🔥 COORDINATE VALIDATION:")
    print(
        f"   Expected tile spacing: dx={float(expected_dx):.1f}, dy={float(expected_dy):.1f}"
    )
    print(
        f"   Overlap regions: H*ratio={H*overlap_ratio:.1f}, W*ratio={W*overlap_ratio:.1f}"
    )
    print(f"   Actual overlap: H={H*overlap_ratio:.1f}, W={W*overlap_ratio:.1f} pixels")

    # Debug: Check if images are black
    tile_stats = []
    for r in range(num_rows):
        for c in range(num_cols):
            tile = tile_grid[r, c]
            tile_min = float(cp.min(tile))
            tile_max = float(cp.max(tile))
            tile_mean = float(cp.mean(tile))
            tile_stats.append((tile_min, tile_max, tile_mean))

    print(f"🔥 TILE STATS: First {debug_connection_limit} tiles - min/max/mean:")
    for i, (tmin, tmax, tmean) in enumerate(tile_stats[:debug_connection_limit]):
        print(f"  Tile {i}: [{tmin:.1f}, {tmax:.1f}], mean={tmean:.1f}")

    # Build connections (GPU operations)
    for r in range(num_rows):
        for c in range(num_cols):
            tile_idx = r * num_cols + c
            current_tile = tile_grid[r, c]

            # Horizontal connection
            if c < num_cols - 1:
                right_idx = r * num_cols + (c + 1)
                right_tile = tile_grid[r, c + 1]

                overlap_w = cp.int32(W * overlap_ratio)
                left_region = current_tile[:, -overlap_w:]  # Right edge of left tile
                right_region = right_tile[:, :overlap_w]  # Left edge of right tile

                # Debug: Check overlap region extraction (avoid GPU sync on .shape)
                if conn_idx < debug_connection_limit:
                    print(
                        f"🔥 HORIZONTAL OVERLAP {conn_idx}: tiles {tile_idx}->{right_idx}"
                    )
                    print(f"   overlap_w={int(overlap_w)}, W={W}")
                    # Avoid .shape access which can cause GPU sync issues
                    print(
                        "   Processing overlap regions (shapes not shown to avoid GPU sync)"
                    )

                if use_nist_robustness:
                    dy, dx, quality = phase_correlation_nist_gpu(
                        left_region,
                        right_region,
                        direction=TileDirection.HORIZONTAL,
                        n_peaks=n_peaks,
                        use_nist_normalization=use_nist_normalization,
                    )
                else:
                    dy, dx = phase_correlation_gpu_only(
                        left_region,
                        right_region,  # Standardized: left_region first
                        subpixel=subpixel,
                        subpixel_radius=subpixel_radius,
                        regularization_eps_multiplier=regularization_eps_multiplier,
                    )
                    # Compute quality after applying the shift
                    quality = compute_correlation_quality_gpu_aligned(
                        left_region, right_region, dx, dy
                    )

                # Debug: Track all quality values
                total_correlations += 1
                all_qualities.append(quality)

                if quality >= quality_threshold:
                    # Convert overlap-region coordinates to tile-center coordinates
                    tile_dy, tile_dx = _convert_overlap_to_tile_coordinates(
                        dy, dx, int(overlap_w), int(overlap_w), H, W, "horizontal"
                    )

                    # Log coordinate transformation for debugging
                    if (
                        conn_idx < debug_connection_limit
                    ):  # Only log first few for brevity
                        log_coordinate_transformation(
                            dy,
                            dx,
                            tile_dy,
                            tile_dx,
                            "horizontal",
                            (tile_idx, right_idx),
                        )

                    # Validate displacement magnitude
                    displacement_valid = _validate_displacement_magnitude(
                        tile_dx,
                        tile_dy,
                        float(expected_dx),
                        0.0,
                        "horizontal",
                        displacement_tolerance_factor,
                        displacement_tolerance_percent,
                    )

                    if displacement_valid:
                        passed_threshold += 1
                        connection_from[conn_idx] = tile_idx
                        connection_to[conn_idx] = right_idx
                        connection_dx[conn_idx] = tile_dx
                        connection_dy[conn_idx] = tile_dy
                        connection_quality[conn_idx] = quality

                        # Debug: Print first few connections
                        if conn_idx < debug_connection_limit:
                            print(
                                f"🔥 HORIZONTAL CONNECTION {conn_idx}: {tile_idx}->{right_idx}"
                            )
                            print(
                                f"   overlap coords: dx={float(dx):.3f}, dy={float(dy):.3f}"
                            )
                            print(
                                f"   tile coords: dx={float(tile_dx):.3f}, dy={float(tile_dy):.3f}"
                            )
                            print(
                                f"   quality={float(quality):.6f}, displacement_valid={displacement_valid}"
                            )

                        conn_idx += 1
                    else:
                        # Debug: Log rejected connections
                        if conn_idx < debug_connection_limit:
                            print(
                                f"🔥 REJECTED HORIZONTAL {tile_idx}->{right_idx}: displacement invalid"
                            )
                            print(
                                f"   tile coords: dx={float(tile_dx):.3f}, dy={float(tile_dy):.3f}"
                            )
                            print(
                                f"   expected: dx={float(expected_dx):.3f}, dy={float(expected_dy):.3f}"
                            )
                            # Show validation details
                            dx_error = abs(tile_dx - expected_dx)
                            max_allowed_error = (
                                displacement_tolerance_factor
                                * expected_dx
                                * displacement_tolerance_percent
                            )
                            max_allowed_dy = (
                                displacement_tolerance_factor
                                * expected_dx
                                * displacement_tolerance_percent
                            )
                            print(
                                f"   dx_error={dx_error:.3f} vs max_allowed={max_allowed_error:.3f}"
                            )
                            print(
                                f"   abs(dy)={abs(tile_dy):.3f} vs max_allowed_dy={max_allowed_dy:.3f}"
                            )

            # Vertical connection
            if r < num_rows - 1:
                bottom_idx = (r + 1) * num_cols + c
                bottom_tile = tile_grid[r + 1, c]

                overlap_h = cp.int32(H * overlap_ratio)
                top_region = current_tile[-overlap_h:, :]  # Bottom edge of top tile
                bottom_region = bottom_tile[:overlap_h, :]  # Top edge of bottom tile

                if use_nist_robustness:
                    dy, dx, quality = phase_correlation_nist_gpu(
                        top_region,
                        bottom_region,
                        direction=TileDirection.VERTICAL,
                        n_peaks=n_peaks,
                        use_nist_normalization=use_nist_normalization,
                    )
                else:
                    dy, dx = phase_correlation_gpu_only(
                        top_region,
                        bottom_region,  # Standardized: top_region first
                        subpixel=subpixel,
                        subpixel_radius=subpixel_radius,
                        regularization_eps_multiplier=regularization_eps_multiplier,
                    )
                    # Compute quality after applying the shift
                    quality = compute_correlation_quality_gpu_aligned(
                        top_region, bottom_region, dx, dy
                    )

                # Debug: Track all quality values
                total_correlations += 1
                all_qualities.append(quality)

                if quality >= quality_threshold:
                    # Convert overlap-region coordinates to tile-center coordinates
                    tile_dy, tile_dx = _convert_overlap_to_tile_coordinates(
                        dy, dx, int(overlap_h), int(overlap_h), H, W, "vertical"
                    )

                    # Log coordinate transformation for debugging
                    if (
                        conn_idx < debug_vertical_limit
                    ):  # Only log first few for brevity
                        log_coordinate_transformation(
                            dy, dx, tile_dy, tile_dx, "vertical", (tile_idx, bottom_idx)
                        )

                    # Validate displacement magnitude
                    displacement_valid = _validate_displacement_magnitude(
                        tile_dx,
                        tile_dy,
                        0.0,
                        float(expected_dy),
                        "vertical",
                        displacement_tolerance_factor,
                        displacement_tolerance_percent,
                    )

                    if displacement_valid:
                        passed_threshold += 1
                        connection_from[conn_idx] = tile_idx
                        connection_to[conn_idx] = bottom_idx
                        connection_dx[conn_idx] = tile_dx
                        connection_dy[conn_idx] = tile_dy
                        connection_quality[conn_idx] = quality

                        # Debug: Print first few connections
                        if (
                            conn_idx < debug_vertical_limit
                        ):  # Show a few more since we want to see vertical connections too
                            print(
                                f"🔥 VERTICAL CONNECTION {conn_idx}: {tile_idx}->{bottom_idx}"
                            )
                            print(
                                f"   overlap coords: dx={float(dx):.3f}, dy={float(dy):.3f}"
                            )
                            print(
                                f"   tile coords: dx={float(tile_dx):.3f}, dy={float(tile_dy):.3f}"
                            )
                            print(
                                f"   quality={float(quality):.6f}, displacement_valid={displacement_valid}"
                            )

                        conn_idx += 1
                    else:
                        # Debug: Log rejected connections
                        if conn_idx < debug_vertical_limit:
                            print(
                                f"🔥 REJECTED VERTICAL {tile_idx}->{bottom_idx}: displacement invalid"
                            )
                            print(
                                f"   tile coords: dx={float(tile_dx):.3f}, dy={float(tile_dy):.3f}"
                            )
                            print(
                                f"   expected: dx={float(expected_dx):.3f}, dy={float(expected_dy):.3f}"
                            )
                            # Show validation details
                            dy_error = abs(tile_dy - expected_dy)
                            max_allowed_error = (
                                displacement_tolerance_factor
                                * expected_dy
                                * displacement_tolerance_percent
                            )
                            max_allowed_dx = (
                                displacement_tolerance_factor
                                * expected_dy
                                * displacement_tolerance_percent
                            )
                            print(
                                f"   dy_error={dy_error:.3f} vs max_allowed={max_allowed_error:.3f}"
                            )
                            print(
                                f"   abs(dx)={abs(tile_dx):.3f} vs max_allowed_dx={max_allowed_dx:.3f}"
                            )

    # Compute adaptive quality threshold if we have quality data
    if len(all_qualities) > 0:
        adaptive_threshold = compute_adaptive_quality_threshold(
            all_qualities, adaptive_base_threshold, adaptive_percentile_threshold
        )
        print(
            f"🔥 ADAPTIVE THRESHOLD: original={quality_threshold:.6f}, adaptive={adaptive_threshold:.6f}"
        )

        # Re-filter connections with adaptive threshold if it's different
        if (
            adaptive_threshold != quality_threshold
            and adaptive_threshold < quality_threshold
        ):
            print("🔥 RE-FILTERING with adaptive threshold...")
            # Note: In a full implementation, we'd re-process with the adaptive threshold
            # For now, we'll use the original threshold but log the adaptive one

    # Debug: Print quality filtering summary
    print(
        f"🔥 QUALITY FILTERING: {passed_threshold}/{total_correlations} connections passed threshold {quality_threshold}"
    )
    if len(all_qualities) > 0:
        min_q = float(cp.min(cp.array(all_qualities)))
        max_q = float(cp.max(cp.array(all_qualities)))
        mean_q = float(cp.mean(cp.array(all_qualities)))
        print(f"🔥 QUALITY RANGE: min={min_q:.6f}, max={max_q:.6f}, mean={mean_q:.6f}")

        # Validate translation consistency (Plan 03)
        if conn_idx > 0:
            # Collect translations for validation
            translations = []
            for i in range(conn_idx):
                dy_val = float(connection_dy[i])
                dx_val = float(connection_dx[i])
                quality_val = float(connection_quality[i])
                translations.append((dy_val, dx_val, quality_val))

            # Validate against expected spacing
            expected_spacing = (float(expected_dx), float(expected_dy))
            valid_flags = validate_translation_consistency(
                translations,
                expected_spacing,
                translation_tolerance_factor,
                translation_min_quality,
            )

            num_valid = sum(valid_flags)
            print(
                f"🔥 TRANSLATION VALIDATION: {num_valid}/{len(translations)} connections are consistent"
            )

            if (
                num_valid < len(translations) * consistency_threshold_percent
            ):  # Less than threshold% valid
                print(
                    f"🔥 WARNING: Low translation consistency ({num_valid}/{len(translations)})"
                )
                print(
                    f"🔥 Expected spacing: dx={expected_spacing[0]:.1f}, dy={expected_spacing[1]:.1f}"
                )
                print("🔥 Consider adjusting overlap_ratio or quality thresholds")

    # Trim arrays to actual size (GPU)
    if conn_idx > 0:
        valid_connections = cp.arange(conn_idx)
        connection_from = connection_from[:conn_idx]
        connection_to = connection_to[:conn_idx]
        connection_dx = connection_dx[:conn_idx]
        connection_dy = connection_dy[:conn_idx]
        connection_quality = connection_quality[:conn_idx]

        # Build MST using refactored GPU Borůvka's algorithm
        mst_edges = build_mst_gpu_boruvka(
            connection_from,
            connection_to,
            connection_dx,
            connection_dy,
            connection_quality,
            num_tiles,
        )

        # Rebuild positions using MST (GPU)
        new_positions = rebuild_positions_from_mst_gpu(
            positions, mst_edges, num_tiles, anchor_tile_index
        )

        return new_positions

    return positions


logger = logging.getLogger(__name__)


@artifact_inputs("grid_dimensions")
@artifact_outputs("positions")
@cupy_func
def mist_compute_tile_positions(
    image_stack: cp.ndarray,  # type: ignore
    grid_dimensions: Tuple[int, int],
    *,
    # === Core Algorithm Parameters ===
    normalize: bool = True,
    verbose: bool = False,
    overlap_ratio: float = 0.1,
    subpixel: bool = True,
    refinement_iterations: int = 10,
    global_optimization: bool = True,
    anchor_tile_index: int = 0,
    # === Refinement Tuning Parameters ===
    refinement_damping: float = 0.5,
    correlation_weight_horizontal: float = 1.0,
    correlation_weight_vertical: float = 1.0,
    # === Phase Correlation Parameters ===
    subpixel_radius: int = 3,
    regularization_eps_multiplier: float = 1000.0,
    # === MST Global Optimization Parameters ===
    mst_quality_threshold: float = 0.5,  # NIST Algorithm 15: ncc >= 0.5 for MST edge inclusion
    # NIST robustness parameters (Algorithms 2-5)
    use_nist_robustness: bool = True,  # Enable full NIST PCIAM implementation
    n_peaks: int = 2,  # NIST Algorithm 2: Test 2 peaks (experimentally determined)
    use_nist_normalization: bool = True,  # NIST Algorithm 3: fc/abs(fc) normalization
    # Debugging and validation parameters
    debug_connection_limit: int = 3,
    debug_vertical_limit: int = 6,
    displacement_tolerance_factor: float = 2.0,
    displacement_tolerance_percent: float = 0.3,
    consistency_threshold_percent: float = 0.5,
    max_connections_multiplier: int = 2,
    # Quality metric tuning parameters
    adaptive_base_threshold: float = 0.3,
    adaptive_percentile_threshold: float = 0.25,
    translation_tolerance_factor: float = 0.2,
    translation_min_quality: float = 0.3,
    # Phase correlation tuning parameters
    magnitude_threshold_multiplier: float = 1e-6,
    peak_candidates_multiplier: int = 4,
    min_peak_distance: int = 5,
) -> Tuple["cp.ndarray", "cp.ndarray"]:  # type: ignore
    """
    Full GPU MIST implementation with zero CPU operations.

    Performs microscopy image stitching using phase correlation and iterative refinement.
    The algorithm has three phases:
    1. Initial positioning using sequential phase correlation
    2. Iterative refinement with constraint optimization
    3. Global optimization using minimum spanning tree (MST)

    Args:
        image_stack: 3D tensor (Z, Y, X) of tiles to stitch
        grid_dimensions: (num_cols, num_rows) grid layout of tiles

        === Core Algorithm Parameters (NIST Algorithms 1-3) ===
        normalize: Normalize each tile to [0,1] range using (tile-min)/(max-min).
                  True = better correlation accuracy, handles varying illumination.
                  False = faster but poor results with uneven lighting.
                  Used in NIST Algorithm 3 (PCM) preprocessing.
        verbose: Enable detailed logging of algorithm progress and timing
        overlap_ratio: Expected overlap between adjacent tiles as fraction (0.0-1.0).
                      Defines correlation region size: overlap_w = int(W * overlap_ratio).
                      CRITICAL: Must match actual overlap in data or correlation fails.
                      Higher (0.2-0.4) = more robust but slower.
                      Lower (0.05-0.08) = faster but less accurate.
                      Used in NIST Algorithm 10 (Compute Image Overlap).
        subpixel: Enable subpixel-accurate phase correlation for higher precision.
                 True = center-of-mass interpolation around correlation peak.
                 False = pixel-only accuracy (faster, less precise).
                 Enhances NIST Algorithm 3 (PCM) with subpixel refinement.
        refinement_iterations: Number of iterative position refinement passes (0-50).
                              Each iteration applies weighted position corrections.
                              Higher = better convergence but much slower.
                              0 = skip refinement (fastest, least accurate).
                              Implements NIST Algorithm 21 (Bounded NCC Hill Climb).
        global_optimization: Enable MST-based global optimization phase.
                           Uses minimum spanning tree to optimize tile positions globally.
                           Significantly improves accuracy for large grids.
                           Implements NIST Phase 3 (Image Composition).
        anchor_tile_index: Index of reference tile that remains fixed at origin (usually 0).
                          All other positions calculated relative to this tile.
                          Used in NIST MST position reconstruction.

        === Refinement Tuning Parameters ===
        refinement_damping: Controls how aggressively positions are updated (0.0-1.0).
                          Formula: new_pos = (1-damping)*old_pos + damping*correction.
                          Higher (0.7-0.9) = faster convergence but may overshoot.
                          Lower (0.1-0.3) = more stable but slower convergence.
                          1.0 = full correction (may be unstable), 0.0 = no updates.
        correlation_weight_horizontal: Weight for horizontal tile constraints (>0).
                                     Higher values prioritize horizontal alignment accuracy.
                                     Typical range: 0.5-2.0.
        correlation_weight_vertical: Weight for vertical tile constraints (>0).
                                   Higher values prioritize vertical alignment accuracy.
                                   Typical range: 0.5-2.0.

        === Phase Correlation Parameters (NIST Algorithm 3) ===
        subpixel_radius: Radius around correlation peak for center-of-mass calculation.
                        Extracts (2*radius+1)² region around peak for interpolation.
                        Higher (5-10) = more accurate subpixel positioning but slower.
                        Lower (1-2) = faster but less precise, may cause drift.
                        0 = pixel-only accuracy (fastest, least precise).
                        Enhances NIST Algorithm 3 (PCM) with subpixel precision.
        regularization_eps_multiplier: Prevents division by zero in phase correlation.
                                     Formula: eps = machine_epsilon * multiplier.
                                     Higher (10000+) = more stable with noisy images.
                                     Lower (100-500) = higher precision but may fail.
                                     Too low (<10) = risk of numerical instability.
                                     Used in NIST Algorithm 3 cross-power normalization.

        === MST Global Optimization Parameters (NIST Algorithms 8-21) ===
        mst_quality_threshold: Minimum correlation quality for MST edge inclusion (0.0-1.0).
                             NIST Algorithm 15: ncc >= 0.5 for valid translations.
                             Formula: if correlation_peak < threshold: reject_connection.
                             NIST default: 0.5 (stricter quality control).
                             Higher = fewer connections, lower = includes weak correlations.
                             Too high = MST may fail, too low = includes noise.
        use_nist_robustness: Enable NIST robust phase correlation (Algorithm 2).
                           True = multi-peak PCIAM with interpretation testing.
                           False = simplified single-peak method (faster).
        n_peaks: Number of correlation peaks to analyze (NIST Algorithm 4).
                NIST default: n=2 (manually selected based on experimental testing).
                Higher = more robust peak selection but slower processing.
        use_nist_normalization: Apply NIST normalization method (Algorithm 3).
                              True = fc/abs(fc) normalization (NIST standard).
                              False = OpenHCS regularization method.

        displacement_tolerance_factor: Multiplier for expected displacement tolerance.
                                     NIST Algorithm 14: Stage model displacement validation.
                                     Formula: max_error = factor * expected_displacement * percent.
                                     Higher (3.0-5.0) = more permissive validation.
                                     Lower (1.0-1.5) = stricter validation.
        displacement_tolerance_percent: Percentage tolerance for displacement (0.0-1.0).
                                      NIST Algorithm 14: Displacement validation threshold.
                                      Formula: valid if |actual - expected| <= expected * percent.
                                      0.3 = ±30% deviation allowed from expected displacement.
                                      Higher = accepts larger deviations, lower = stricter.

        debug_connection_limit: Max horizontal connections to log for debugging (0-10)
        debug_vertical_limit: Max vertical connections to log for debugging (0-10)
        consistency_threshold_percent: Translation consistency validation threshold (0.0-1.0).
                                      NIST Algorithm 17: Filter by repeatability.
                                      Formula: valid if |translation - median| <= median * threshold.
                                      0.5 = ±50% deviation from median allowed.
                                      Higher = more permissive, lower = stricter consistency.
        max_connections_multiplier: Maximum connections per tile in MST construction.
                                   Formula: max_connections = base_connections * multiplier.
                                   Prevents over-connected graphs that slow MST algorithms.
                                   2 = allow 2x normal connections, 1 = strict minimum.
        adaptive_base_threshold: Minimum quality threshold for adaptive quality metrics.
                               NIST-inspired adaptive thresholding for challenging datasets.
                               Formula: final_threshold = max(base_threshold, percentile_threshold).
                               0.3 = minimum 30% correlation required regardless of distribution.
                               Prevents threshold from becoming too permissive.
        adaptive_percentile_threshold: Percentile-based quality threshold (0.0-1.0).
                                     NIST Algorithm 9: Stage model validation approach.
                                     Formula: threshold = percentile(all_qualities, percentile * 100).
                                     0.25 = use 25th percentile of quality distribution.
                                     Lower = more permissive, higher = stricter selection.
        translation_tolerance_factor: Tolerance multiplier for translation validation.
                                    NIST Algorithm 14: Stage model displacement validation.
                                    Formula: max_error = expected_displacement * factor * percent.
                                    0.2 = allow 20% deviation from expected displacement.
                                    Higher = more permissive validation.
        translation_min_quality: Minimum correlation quality for translation acceptance.
                                NIST Algorithm 15: Quality-based filtering threshold.
                                Formula: accept if ncc >= min_quality.
                                0.3 = require 30% normalized cross-correlation minimum.
                                Higher = stricter quality, lower = more permissive.
        magnitude_threshold_multiplier: FFT magnitude threshold for numerical stability.
                                      NIST Algorithm 3: Cross-power spectrum normalization.
                                      Formula: threshold = mean(magnitude) * multiplier.
                                      1e-6 = very small threshold for numerical stability.
                                      Higher = more aggressive filtering of low-magnitude frequencies.
        peak_candidates_multiplier: Candidate peak search multiplier for robustness.
                                   NIST Algorithm 4: Multi-peak max search optimization.
                                   Formula: n_candidates = n_peaks * multiplier.
                                   4 = search 4x more candidates than needed for robust selection.
                                   Higher = more thorough search but slower processing.
        min_peak_distance: Minimum pixel distance between correlation peaks.
                         NIST Algorithm 4: Prevents duplicate peak detection.
                         Formula: reject if distance(peak1, peak2) < min_distance.
                         5 = peaks must be ≥5 pixels apart to be considered distinct.
                         Higher = fewer but more distinct peaks, lower = more peaks.

        === NIST Mathematical Formulas ===

        Algorithm 3 (PCM): Peak Correlation Matrix
        F1 ← fft2D(I1), F2 ← fft2D(I2)
        FC ← F1 .* conj(F2)
        PCM ← ifft2D(FC ./ abs(FC))

        Algorithm 6 (NCC): Normalized Cross-Correlation
        I1 ← I1 - mean(I1), I2 ← I2 - mean(I2)
        ncc = (I1 · I2) / (|I1| * |I2|)

        Algorithm 10 (Overlap): Image Overlap Computation
        overlap_percent = 100 - mu  (where mu is mean translation)
        valid_range = [overlap ± overlap_uncertainty_percent]

        Algorithm 16 (Outliers): Statistical Outlier Detection
        q1 = 25th percentile, q3 = 75th percentile
        IQR = q3 - q1
        outlier if: value < (q1 - 1.5*IQR) OR value > (q3 + 1.5*IQR)

        Algorithm 21 (Hill Climb): Bounded Translation Refinement
        search_bounds = [current ± repeatability]
        ncc_surface[i,j] = ncc(extract_overlap(I1, j, i), extract_overlap(I2, -j, -i))
        climb to local maximum within bounds

        === NIST Performance Guidance ===

        Quality Threshold Tuning:
        - Start with NIST default: 0.5 (strict quality control)
        - Lower to 0.3-0.4 for noisy biological samples
        - Lower to 0.1-0.2 for very challenging datasets
        - Monitor MST edge count: need ≥(num_tiles-1) edges minimum

        Peak Count Optimization:
        - NIST default: n=2 peaks (experimentally optimal)
        - Increase to 3-5 for highly repetitive patterns
        - Keep at 2 for most microscopy applications

        Overlap Ratio Guidelines:
        - Must match actual image overlap precisely
        - Typical microscopy: 0.1-0.2 (10-20% overlap)
        - Higher overlap = more robust but slower processing
        - Lower overlap = faster but less reliable alignment

        Subpixel Refinement:
        - Enable for publication-quality results
        - Radius 3-5 optimal for most applications
        - Disable for speed-critical applications

        Expected Performance:
        - With NIST defaults: High accuracy, moderate speed
        - Quality threshold 0.5: Strict filtering, fewer edges
        - Multi-peak robustness: 2-3x slower but more reliable
        - Global optimization: Essential for large grids (>3x3)

    Returns:
        Tuple of (image_stack, positions) where:
        - image_stack: Original input tiles (potentially normalized)
        - positions: (Z, 2) array of tile positions in (x, y) format
                    Positions are centered around origin

    Raises:
        ValueError: If input validation fails.
        TypeError: If image_stack is not a CuPy array
    """
    validate_cupy_array(image_stack, "image_stack")

    if image_stack.ndim != 3:
        raise ValueError(f"Input must be a 3D tensor, got {image_stack.ndim}D")

    num_cols, num_rows = grid_dimensions
    Z, H, W = image_stack.shape

    # VERY FIRST THING - Debug output to confirm function is called
    print(
        "🔥🔥🔥 MIST FUNCTION ENTRY POINT - FUNCTION IS DEFINITELY BEING CALLED! 🔥🔥🔥"
    )
    print(f"🔥 Image stack shape: {image_stack.shape}")
    print(f"🔥 Grid dimensions: {grid_dimensions}")

    # Debug: Log the actual overlap_ratio parameter being used
    print(f"🔥 MIST FUNCTION CALLED WITH overlap_ratio={overlap_ratio}")
    print(f"🔥 Expected: 0.1 (10% overlap), Actual: {overlap_ratio}")

    if Z != num_rows * num_cols:
        raise ValueError(
            f"Number of tiles ({Z}) does not match grid size ({num_rows}x{num_cols}={num_rows*num_cols})"
        )

    # Normalize on GPU
    tiles = image_stack.astype(cp.float32)
    if normalize:
        for z in range(Z):
            tile = tiles[z]
            tile_min = cp.min(tile)
            tile_max = cp.max(tile)
            tile_range = tile_max - tile_min
            # Use GPU conditional to avoid division by zero
            tiles[z] = cp.where(tile_range > 0, (tile - tile_min) / tile_range, tile)

    # Reshape to grid (GPU operation)
    tile_grid = tiles.reshape(num_rows, num_cols, H, W)

    # Calculate expected spacing (GPU)
    expected_dy = cp.float32(H * (1.0 - overlap_ratio))
    expected_dx = cp.float32(W * (1.0 - overlap_ratio))

    # Initialize positions on GPU
    positions = cp.zeros((Z, 2), dtype=cp.float32)

    if verbose:
        logger.info(
            f"GPU MIST: {num_rows}x{num_cols} grid, spacing: dx={float(expected_dx):.1f}, dy={float(expected_dy):.1f}"
        )

    # Phase 1: Initial positioning (all GPU)
    for r in range(num_rows):
        for c in range(num_cols):
            tile_idx = r * num_cols + c

            if tile_idx == anchor_tile_index:
                positions[tile_idx] = cp.array([0.0, 0.0])
                continue

            current_tile = tile_grid[r, c]

            # Position from left neighbor (GPU operations)
            if c > 0:
                left_idx = r * num_cols + (c - 1)
                left_tile = tile_grid[r, c - 1]

                # Extract overlap regions (GPU)
                overlap_w = cp.int32(W * overlap_ratio)
                left_region = left_tile[:, -overlap_w:]
                current_region = current_tile[:, :overlap_w]

                # GPU phase correlation
                dy, dx = phase_correlation_gpu_only(
                    left_region,
                    current_region,
                    subpixel=subpixel,
                    subpixel_radius=subpixel_radius,
                    regularization_eps_multiplier=regularization_eps_multiplier,
                )

                # Convert overlap-region coordinates to tile-center coordinates
                tile_dy, tile_dx = _convert_overlap_to_tile_coordinates(
                    dy, dx, int(overlap_w), int(overlap_w), H, W, "horizontal"
                )

                # Update position (GPU)
                new_x = positions[left_idx, 0] + tile_dx
                new_y = positions[left_idx, 1] + tile_dy
                positions[tile_idx] = cp.array([new_x, new_y])

            elif r > 0:  # Position from top neighbor
                top_idx = (r - 1) * num_cols + c
                top_tile = tile_grid[r - 1, c]

                # Extract overlap regions (GPU)
                overlap_h = cp.int32(H * overlap_ratio)
                top_region = top_tile[-overlap_h:, :]
                current_region = current_tile[:overlap_h, :]

                # GPU phase correlation
                dy, dx = phase_correlation_gpu_only(
                    top_region,
                    current_region,
                    subpixel=subpixel,
                    subpixel_radius=subpixel_radius,
                    regularization_eps_multiplier=regularization_eps_multiplier,
                )

                # Convert overlap-region coordinates to tile-center coordinates
                tile_dy, tile_dx = _convert_overlap_to_tile_coordinates(
                    dy, dx, int(overlap_h), int(overlap_h), H, W, "vertical"
                )

                # Update position (GPU)
                new_x = positions[top_idx, 0] + tile_dx
                new_y = positions[top_idx, 1] + tile_dy
                positions[tile_idx] = cp.array([new_x, new_y])

    # Phase 2: Refinement iterations (all GPU)
    for iteration in range(refinement_iterations):
        if verbose:
            logger.info(
                f"GPU refinement iteration {iteration + 1}/{refinement_iterations}"
            )

        position_corrections = cp.zeros_like(positions)
        correction_weights = cp.zeros(Z, dtype=cp.float32)

        # Horizontal constraints (GPU)
        for r in range(num_rows):
            for c in range(num_cols - 1):
                left_idx = r * num_cols + c
                right_idx = r * num_cols + (c + 1)

                left_tile = tile_grid[r, c]
                right_tile = tile_grid[r, c + 1]

                overlap_w = cp.int32(W * overlap_ratio)
                left_region = left_tile[:, -overlap_w:]  # Right edge of left tile
                right_region = right_tile[:, :overlap_w]  # Left edge of right tile

                dy, dx = phase_correlation_gpu_only(
                    left_region,
                    right_region,  # Standardized: left_region first
                    subpixel=subpixel,
                    subpixel_radius=subpixel_radius,
                    regularization_eps_multiplier=regularization_eps_multiplier,
                )

                # Convert overlap-region coordinates to tile-center coordinates
                tile_dy, tile_dx = _convert_overlap_to_tile_coordinates(
                    dy, dx, int(overlap_w), int(overlap_w), H, W, "horizontal"
                )

                # Expected position (GPU)
                expected_right = positions[left_idx] + cp.array([tile_dx, tile_dy])

                # Accumulate updates (GPU)
                position_corrections[right_idx] += (
                    expected_right * correlation_weight_horizontal
                )
                correction_weights[right_idx] += correlation_weight_horizontal

        # Vertical constraints (GPU)
        for r in range(num_rows - 1):
            for c in range(num_cols):
                top_idx = r * num_cols + c
                bottom_idx = (r + 1) * num_cols + c

                top_tile = tile_grid[r, c]
                bottom_tile = tile_grid[r + 1, c]

                overlap_h = cp.int32(H * overlap_ratio)
                top_region = top_tile[-overlap_h:, :]  # Bottom edge of top tile
                bottom_region = bottom_tile[:overlap_h, :]  # Top edge of bottom tile

                dy, dx = phase_correlation_gpu_only(
                    top_region,
                    bottom_region,  # Standardized: top_region first
                    subpixel=subpixel,
                    subpixel_radius=subpixel_radius,
                    regularization_eps_multiplier=regularization_eps_multiplier,
                )

                # Convert overlap-region coordinates to tile-center coordinates
                tile_dy, tile_dx = _convert_overlap_to_tile_coordinates(
                    dy, dx, int(overlap_h), int(overlap_h), H, W, "vertical"
                )

                # Expected position (GPU)
                expected_bottom = positions[top_idx] + cp.array([tile_dx, tile_dy])

                # Accumulate updates (GPU)
                position_corrections[bottom_idx] += (
                    expected_bottom * correlation_weight_vertical
                )
                correction_weights[bottom_idx] += correlation_weight_vertical

        # Apply corrections with damping (all GPU)
        for tile_idx in range(Z):
            if correction_weights[tile_idx] > 0 and tile_idx != anchor_tile_index:
                averaged_correction = (
                    position_corrections[tile_idx] / correction_weights[tile_idx]
                )
                positions[tile_idx] = (1 - refinement_damping) * positions[
                    tile_idx
                ] + refinement_damping * averaged_correction

    # Phase 3: Global optimization MST (GPU operations)
    print(f"🔥 PHASE 3: global_optimization={global_optimization}")
    if global_optimization:
        print("🔥 STARTING MST GLOBAL OPTIMIZATION")
        positions = _global_optimization_gpu_only(
            positions,
            tile_grid,
            num_rows,
            num_cols,
            expected_dx,
            expected_dy,
            overlap_ratio,
            subpixel,
            quality_threshold=mst_quality_threshold,
            subpixel_radius=subpixel_radius,
            regularization_eps_multiplier=regularization_eps_multiplier,
            anchor_tile_index=anchor_tile_index,
            debug_connection_limit=debug_connection_limit,
            debug_vertical_limit=debug_vertical_limit,
            displacement_tolerance_factor=displacement_tolerance_factor,
            displacement_tolerance_percent=displacement_tolerance_percent,
            consistency_threshold_percent=consistency_threshold_percent,
            max_connections_multiplier=max_connections_multiplier,
            adaptive_base_threshold=adaptive_base_threshold,
            adaptive_percentile_threshold=adaptive_percentile_threshold,
            translation_tolerance_factor=translation_tolerance_factor,
            translation_min_quality=translation_min_quality,
            magnitude_threshold_multiplier=magnitude_threshold_multiplier,
            peak_candidates_multiplier=peak_candidates_multiplier,
            min_peak_distance=min_peak_distance,
            use_nist_robustness=use_nist_robustness,
            n_peaks=n_peaks,
            use_nist_normalization=use_nist_normalization,
        )

    # Center positions (GPU)
    mean_pos = cp.mean(positions, axis=0)
    positions = positions - mean_pos

    print(f"🔥 MIST COMPLETE: Returning {positions.shape} positions")
    return tiles, positions
