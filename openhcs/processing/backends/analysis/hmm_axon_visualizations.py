from __future__ import annotations

import math
from enum import Enum

import networkx as nx
import numpy as np


def _render_none_visualization(
    original_image: np.ndarray, graph: nx.Graph
) -> np.ndarray:
    del graph
    return np.zeros_like(original_image, dtype=original_image.dtype)


def _render_trace_only_visualization(
    original_image: np.ndarray, graph: nx.Graph
) -> np.ndarray:
    trace_mask = np.zeros_like(original_image, dtype=np.uint8)
    for u, v in graph.edges:
        x1, y1 = u  # Nodes are stored as (x, y) tuples
        x2, y2 = v  # Nodes are stored as (x, y) tuples
        if 0 <= y1 < original_image.shape[0] and 0 <= x1 < original_image.shape[1]:
            trace_mask[y1, x1] = 1
        if 0 <= y2 < original_image.shape[0] and 0 <= x2 < original_image.shape[1]:
            trace_mask[y2, x2] = 1
    return trace_mask


class VisualizationMode(Enum):
    """Visualization modes for trace output."""

    def __new__(cls, value: str, renderer):
        member = object.__new__(cls)
        member._value_ = value
        member._renderer = renderer
        return member

    NONE = ("none", _render_none_visualization)
    TRACE_ONLY = ("trace", _render_trace_only_visualization)
    OVERLAY = ("overlay", lambda img, graph: create_overlay_from_graph(img, graph))

    def render(self, original_image: np.ndarray, graph: nx.Graph) -> np.ndarray:
        """Render a 2D visualization array for this visualization mode."""
        return self._renderer(original_image, graph)


def normalize(img, percentile=99.9):
    percentile_value = np.percentile(img, percentile)
    img = img / percentile_value  # Scale the image to the nth percentile value
    img = np.clip(img, 0, 100)  # You can change 1 to 100 if you want percentages
    # img = img - img.min()
    # img = img / img.max()
    return img


def euclidian_distance(x1, y1, x2, y2):
    distance = math.sqrt((x1 - x2) ** 2 + (y1 - y2) ** 2)
    return distance


def extract_graph(root_tree_xx, root_tree_yy):
    graph = nx.Graph()
    for path_x, path_y in zip(root_tree_xx, root_tree_yy):
        for x, y in zip(path_x, path_y):
            graph.add_node((x, y))
        for i in range(len(path_x) - 1):
            distance = euclidian_distance(
                path_x[i], path_y[i], path_x[i + 1], path_y[i + 1]
            )
            graph.add_edge(
                (path_x[i], path_y[i]), (path_x[i + 1], path_y[i + 1]), weight=distance
            )
    return graph


def create_overlay_from_graph(
    original_image: np.ndarray, graph: nx.Graph
) -> np.ndarray:
    """
    Create overlay visualization with traces on original image.

    Args:
        original_image: Original 2D input image (numpy array)
        graph: NetworkX graph containing trace coordinates as (x, y) tuples

    Returns:
        2D overlay array with traces highlighted on original image
    """
    overlay = original_image.copy()
    # Set trace pixels to maximum intensity for visibility
    max_val = np.max(original_image) if original_image.size > 0 else 1

    for u, v in graph.edges:
        x1, y1 = u  # Nodes are stored as (x, y) tuples
        x2, y2 = v  # Nodes are stored as (x, y) tuples
        # Bounds checking
        if 0 <= y1 < original_image.shape[0] and 0 <= x1 < original_image.shape[1]:
            overlay[y1, x1] = max_val
        if 0 <= y2 < original_image.shape[0] and 0 <= x2 < original_image.shape[1]:
            overlay[y2, x2] = max_val

    return overlay
