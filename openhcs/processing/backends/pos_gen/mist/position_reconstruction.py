"""
Position Reconstruction from MST for MIST Algorithm

Functions for rebuilding tile positions from minimum spanning tree.
"""
from __future__ import annotations



from openhcs.processing.backends.pos_gen.mist.boruvka_mst import (
    MstEdge,
    MstNeighborEdge,
)
from openhcs.processing.backends.pos_gen.mist.gpu_kernels import validate_cupy_array
from arraypipe.util.import_utils import optional_import_placeholder

# Import CuPy as an optional dependency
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
