from __future__ import annotations

import math
from enum import Enum
from typing import List

import networkx as nx
import numpy as np

from openhcs.constants.constants import Backend


def materialize_trace_visualizations(
    data: List[np.ndarray],
    path: str,
    filemanager,
    backend: str = Backend.DISK.value,
) -> str:
    """Materialize trace visualizations as individual TIFF files."""

    if not data:
        # Create empty summary file to indicate no visualizations were generated
        summary_path = path.replace(".pkl", "_trace_summary.txt")
        summary_content = (
            "No trace visualizations generated (return_trace_visualizations=False)\n"
        )
        filemanager.save(summary_content, summary_path, backend)
        return summary_path

    # Generate output file paths based on the input path
    base_path = path.replace(".pkl", "")

    # Save each visualization as a separate TIFF file
    for i, visualization in enumerate(data):
        viz_filename = f"{base_path}_slice_{i:03d}.tif"

        # Convert visualization to uint8 for tracing visualizations (standard format)
        if visualization.dtype != np.uint8:
            # Normalize to uint8 range if needed
            if visualization.max() <= 1.0:
                viz_uint8 = (visualization * 255).astype(np.uint8)
            else:
                viz_uint8 = visualization.astype(np.uint8)
        else:
            viz_uint8 = visualization

        # Save using filemanager
        filemanager.save(viz_uint8, viz_filename, Backend.DISK.value)

    # Return summary path
    summary_path = f"{base_path}_trace_summary.txt"
    summary_content = f"Trace visualizations saved: {len(data)} files\n"
    summary_content += f"Base filename pattern: {base_path}_slice_XXX.tif\n"
    summary_content += f"Visualization dtype: {data[0].dtype}\n"
    summary_content += f"Visualization shape: {data[0].shape}\n"

    filemanager.save(summary_content, summary_path, Backend.DISK.value)

    return summary_path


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


def graph_to_length(graph):
    total_distance = 0
    for u, v, data in graph.edges(data=True):
        total_distance += data["weight"]
    return total_distance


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
