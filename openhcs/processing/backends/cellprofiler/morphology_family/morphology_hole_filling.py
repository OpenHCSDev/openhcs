from __future__ import annotations

import numpy as np

from openhcs.core.util.numba_runtime import njit
from openhcs.processing.backends.cellprofiler.morphology_family.morphology_types import HolePredicate


@njit(cache=True, inline="always")
def _labeled_hole_node_at_numba(source, background, offset, y, x):
    background_node = background[y, x]
    return (
        source[y, x]
        if background_node == 0 else background_node + offset + 1
    )


@njit(cache=True)
def _labeled_hole_graph_numba(source, background, offset, node_count):
    height, width = source.shape
    boundary_nodes = set()
    areas = np.zeros(node_count, dtype=np.int64)
    edges = set()
    for y in range(height):
        for x in range(width):
            node = _labeled_hole_node_at_numba(source, background, offset, y, x)
            areas[node] += 1
            if node != 0 and (y == 0 or y + 1 == height or x == 0 or x + 1 == width):
                boundary_nodes.add(node)
            if y + 1 < height:
                other = _labeled_hole_node_at_numba(source, background, offset, y + 1, x)
                if node != other:
                    edges.add(min(node, other) * node_count + max(node, other))
            if x + 1 < width:
                other = _labeled_hole_node_at_numba(source, background, offset, y, x + 1)
                if node != other:
                    edges.add(min(node, other) * node_count + max(node, other))
    encoded = np.empty(len(edges), dtype=np.int64)
    index = 0
    for edge in edges:
        encoded[index] = edge
        index += 1
    boundary = np.empty(len(boundary_nodes), dtype=np.int64)
    index = 0
    for node in boundary_nodes:
        boundary[index] = node
        index += 1
    return encoded, boundary, areas


@njit(cache=True)
def _write_labeled_holes_numba(source, background, offset, lookup, mask, has_mask):
    output = np.empty_like(source)
    for y in range(source.shape[0]):
        for x in range(source.shape[1]):
            node = _labeled_hole_node_at_numba(source, background, offset, y, x)
            output[y, x] = node if has_mask and not mask[y, x] else lookup[node]
    return output


def _cellprofiler_fill_labeled_holes_2d(
    labels: np.ndarray,
    *,
    mask: np.ndarray | None = None,
    size_predicate: HolePredicate | None = None,
) -> np.ndarray:
    """Fill nested foreground/background regions using CellProfiler's graph.

    A labeled hole is not limited to pixels whose value is zero. A foreground
    object fully enclosed by another foreground object is also a hole and must
    inherit the enclosing label. CellProfiler determines this by walking the
    four-connected adjacency graph of foreground labels and background
    components from the image boundary.
    """

    from scipy import ndimage as ndi

    source = np.asarray(labels)
    if source.ndim != 2:
        raise ValueError(
            f"CellProfiler labeled-hole filling requires a 2-D plane, got "
            f"shape {source.shape!r}."
        )
    mask_array = None if mask is None else np.asarray(mask, dtype=bool)
    if mask_array is not None and mask_array.shape != source.shape:
        raise ValueError(
            f"Hole-fill mask shape must match labels shape; got "
            f"{mask_array.shape!r} for {source.shape!r}."
        )

    background = source == 0
    if mask_array is not None:
        background &= mask_array
    background_labels, background_count = ndi.label(
        background,
        structure=ndi.generate_binary_structure(2, 1),
    )
    # The predicate may mutate the caller's labels. Capture pixels at the
    # original working-plane admission epoch, before graph/predicate work.
    captured_source = source.copy(order="C").astype(np.int64, copy=False)
    if captured_source.size == 0:
        captured_source[0, 0]  # Preserve the original empty-plane IndexError.
    foreground_label_count = int(captured_source.max(initial=0))
    node_count = foreground_label_count + int(background_count) + 2
    minimum_node = int(captured_source.min(initial=0))
    if minimum_node < -node_count:
        raise IndexError(
            f"index {minimum_node} is out of bounds for axis 0 with size {node_count}"
        )
    # Source extrema and scipy's component count admit every dynamic node
    # index once; the matching plane shapes and raster loops bound pixel reads.
    edges, boundary_nodes, areas = _labeled_hole_graph_numba(
        captured_source, background_labels, foreground_label_count, node_count
    )
    boundary_nodes = np.sort(boundary_nodes)
    is_not_hole = np.zeros(node_count, dtype=bool)
    is_not_hole[boundary_nodes] = True
    to_visit = [int(node) for node in boundary_nodes]
    undirected_edges = np.sort(edges)
    adjacency: list[list[int]] = [[] for _ in range(node_count)]
    for encoded_edge in undirected_edges:
        left, right = divmod(int(encoded_edge), node_count)
        adjacency[left].append(right)
        adjacency[right].append(left)

    if size_predicate is not None:
        if minimum_node < 0:
            raise ValueError("'list' argument must have no negative elements")
        for node, area in enumerate(areas):
            if node <= 0 or area <= 0 or is_not_hole[node]:
                continue
            if not size_predicate(
                int(area),
                node <= foreground_label_count,
            ):
                is_not_hole[node] = True
                to_visit.append(node)

    adjacent_non_hole = np.zeros(node_count, dtype=np.int64)
    while to_visit:
        current = to_visit.pop()
        for neighbor in adjacency[current]:
            if is_not_hole[neighbor]:
                continue
            if current <= foreground_label_count:
                if adjacent_non_hole[neighbor] == 0:
                    adjacent_non_hole[neighbor] = current
                    continue
                if adjacent_non_hole[neighbor] == current:
                    continue
            elif neighbor > foreground_label_count:
                continue
            is_not_hole[neighbor] = True
            to_visit.append(neighbor)

    to_visit = [
        node
        for node in range(node_count)
        if not is_not_hole[node] and adjacent_non_hole[node] != 0
    ]
    while to_visit:
        current = to_visit.pop()
        for neighbor in adjacency[current]:
            if not is_not_hole[neighbor] and adjacent_non_hole[neighbor] == 0:
                adjacent_non_hole[neighbor] = adjacent_non_hole[current]
                to_visit.append(neighbor)

    lookup = np.arange(node_count, dtype=np.int64)
    lookup[foreground_label_count + 1 :] = 0
    lookup[~is_not_hole] = adjacent_non_hole[~is_not_hole]
    if mask_array is not None and mask_array.shape != captured_source.shape:
        # Boolean indexing historically rejects a predicate-mutated mask shape.
        np.empty(captured_source.shape)[mask_array]
    output_mask = (
        np.empty((0, 0), dtype=np.bool_)
        if mask_array is None else np.ascontiguousarray(mask_array)
    )
    output = _write_labeled_holes_numba(
        captured_source, background_labels, foreground_label_count, lookup,
        output_mask, mask_array is not None,
    )
    return output.astype(source.dtype, copy=False)
