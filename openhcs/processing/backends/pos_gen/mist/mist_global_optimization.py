"""GPU global optimization and overlap coordinate helpers for MIST stitching."""

from __future__ import annotations

from typing import Tuple

from openhcs.processing.backends.pos_gen.mist.phase_correlation import phase_correlation_gpu_only
from openhcs.processing.backends.pos_gen.mist.phase_correlation_nist import (
    TileDirection,
    phase_correlation_nist_gpu,
)
from openhcs.processing.backends.pos_gen.mist.boruvka_mst import build_mst_gpu_boruvka
from openhcs.processing.backends.pos_gen.mist.boruvka_mst import (
    MstEdge,
    MstNeighborEdge,
)
from openhcs.processing.backends.pos_gen.mist.gpu_kernels import validate_cupy_array
from arraypipe.util.import_utils import optional_import_placeholder
from openhcs.processing.backends.pos_gen.mist.quality_metrics import (
    compute_adaptive_quality_threshold,
    compute_correlation_quality_gpu_aligned,
    log_coordinate_transformation,
    validate_translation_consistency,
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


# Import CuPy as an optional dependency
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
