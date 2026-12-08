from __future__ import annotations

import io
import math
from datetime import datetime
from enum import Enum
from typing import Any, Dict, List, Optional, Tuple

import networkx as nx
import numpy as np
import skimage
from skimage.feature import blob_dog as local_max, canny
from skimage.filters import median, threshold_li
from skimage.morphology import skeletonize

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


def _seed_random(
    image: np.ndarray,
    *,
    num_seeds: int = 100,
    min_sigma: float = 1.0,
    max_sigma: float = 2.0,
    threshold: float = 0.02,
) -> Tuple[np.ndarray, np.ndarray]:
    del min_sigma, max_sigma, threshold
    return generate_random_seeds(image.shape, num_seeds)


def _seed_blob_detection(
    image: np.ndarray,
    *,
    num_seeds: int = 100,
    min_sigma: float = 1.0,
    max_sigma: float = 2.0,
    threshold: float = 0.02,
) -> Tuple[np.ndarray, np.ndarray]:
    del num_seeds
    edge_map = boundary_masking_blob(image, min_sigma, max_sigma, threshold)
    return random_seed_by_edge_map(edge_map)


def _seed_canny_edges(
    image: np.ndarray,
    *,
    num_seeds: int = 100,
    min_sigma: float = 1.0,
    max_sigma: float = 2.0,
    threshold: float = 0.02,
) -> Tuple[np.ndarray, np.ndarray]:
    del num_seeds, min_sigma, max_sigma, threshold
    edge_map = boundary_masking_canny(image)
    return random_seed_by_edge_map(edge_map)


def _seed_growth_cones(
    image: np.ndarray,
    *,
    num_seeds: int = 100,
    min_sigma: float = 1.0,
    max_sigma: float = 2.0,
    threshold: float = 0.02,
) -> Tuple[np.ndarray, np.ndarray]:
    del num_seeds, min_sigma, max_sigma, threshold
    return get_growth_cone_positions(image)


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


class SeedingMethod(Enum):
    """Seeding methods for neurite tracing."""

    def __new__(cls, value: str, generator):
        member = object.__new__(cls)
        member._value_ = value
        member._generator = generator
        return member

    RANDOM = ("random", _seed_random)
    BLOB_DETECTION = ("blob", _seed_blob_detection)
    CANNY_EDGES = ("canny", _seed_canny_edges)
    GROWTH_CONES = ("growth_cones", _seed_growth_cones)

    def generate_seeds(
        self,
        image: np.ndarray,
        *,
        num_seeds: int = 100,
        min_sigma: float = 1.0,
        max_sigma: float = 2.0,
        threshold: float = 0.02,
    ) -> Tuple[np.ndarray, np.ndarray]:
        """Generate seed coordinates using this seeding method."""
        return self._generator(
            image,
            num_seeds=num_seeds,
            min_sigma=min_sigma,
            max_sigma=max_sigma,
            threshold=threshold,
        )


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


def boundary_masking_canny(image):
    bool_im_axon_edit = canny(image)
    bool_im_axon_edit[:, :2] = False
    bool_im_axon_edit[:, -2:] = False
    bool_im_axon_edit[:2, :] = False
    bool_im_axon_edit[-2:, :] = False
    return np.array(bool_im_axon_edit, dtype=np.int64)


def boundary_masking_threshold(image, threshold=threshold_li, min_size=2):
    threshed = threshold(image)
    bool_image = image > threshed
    bool_image[:, :2] = False
    bool_image[:, -2:] = False
    bool_image[:2, :] = False
    bool_image[-2:, :] = False
    cleaned_bool_im_axon_edit = skeletonize(bool_image)
    return np.array(bool_image, dtype=np.int64)


def boundary_masking_blob(image, min_sigma=1, max_sigma=2, threshold=0.02):
    if min_sigma is None:
        min_sigma = 1
    if max_sigma is None:
        max_sigma = 2
    if threshold is None:
        threshold = 0.02

    image_median = median(image)
    galaxy = local_max(
        image_median, min_sigma=min_sigma, max_sigma=max_sigma, threshold=threshold
    )
    yy = np.int64(galaxy[:, 0])
    xx = np.int64(galaxy[:, 1])
    boundary_mask = np.copy(image) * 0
    boundary_mask[yy, xx] = 1
    return boundary_mask


def random_seed_by_edge_map(edge_map):
    """Generate random seeds from detected edge/blob locations."""
    yy, xx = edge_map.nonzero()
    if len(xx) == 0:
        # No edges detected, fall back to random seeding
        return generate_random_seeds(edge_map.shape, num_seeds=100)
    seed_index = np.random.choice(len(xx), len(xx))
    seed_xx = xx[seed_index]
    seed_yy = yy[seed_index]
    return seed_xx, seed_yy


def generate_random_seeds(image_shape: Tuple[int, int], num_seeds: int = 100):
    """Generate completely random seeds across the entire image (paper's original method)."""
    height, width = image_shape
    seed_xx = np.random.randint(0, width, num_seeds)
    seed_yy = np.random.randint(0, height, num_seeds)
    return seed_xx, seed_yy


def get_growth_cone_positions(image):
    """
    Detect growth cone positions using morphological operations (OpenHCS-compatible).

    Args:
        image: Input image for growth cone detection

    Returns:
        seed_xx, seed_yy: Arrays of growth cone center coordinates
    """
    # Threshold the image to create a binary mask
    mask = image > skimage.filters.threshold_otsu(image)

    # Use morphological closing to fill in small gaps in the mask
    mask = skimage.morphology.closing(mask, skimage.morphology.disk(3))
    labeled = skimage.measure.label(mask)
    props = skimage.measure.regionprops(labeled)

    seed_xx = []
    seed_yy = []
    for prop in props:
        seed_xx.append(prop.centroid[1])  # x coordinate
        seed_yy.append(prop.centroid[0])  # y coordinate

    return np.array(seed_xx), np.array(seed_yy)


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


def _compile_hmm_analysis_results(
    combined_graph: nx.Graph,
    all_graphs: List[nx.Graph],
    image_shape: Tuple[int, int, int],
    seeding_method: SeedingMethod,
    visualization_mode: VisualizationMode,
    chain_level: float,
    node_r: Optional[int],
    total_node: Optional[int],
    line_length_min: int,
    *,
    algorithm: str = "alvahmm_rrs_torbi",
    gpu_accelerated: bool = True,
) -> Dict[str, Any]:
    """Compile comprehensive HMM analysis results."""

    # Compute summary metrics from the graph
    num_nodes = combined_graph.number_of_nodes()
    num_edges = combined_graph.number_of_edges()

    # Calculate total trace length
    total_length = 0.0
    edge_lengths = []
    for u, v, data in combined_graph.edges(data=True):
        # Calculate Euclidean distance between nodes
        x1, y1 = u
        x2, y2 = v
        length = ((x2 - x1) ** 2 + (y2 - y1) ** 2) ** 0.5
        edge_lengths.append(length)
        total_length += length

    # Summary metrics
    summary = {
        "total_trace_length": float(total_length),
        "num_nodes": int(num_nodes),
        "num_edges": int(num_edges),
        "num_slices_processed": len(all_graphs),
        "mean_edge_length": (
            float(sum(edge_lengths) / len(edge_lengths)) if edge_lengths else 0.0
        ),
        "max_edge_length": float(max(edge_lengths)) if edge_lengths else 0.0,
        "graph_density": float(nx.density(combined_graph)) if num_nodes > 1 else 0.0,
        "num_connected_components": int(nx.number_connected_components(combined_graph)),
    }

    # Metadata
    metadata: Dict[str, Any] = {
        "algorithm": algorithm,
        "seeding_method": seeding_method.value,
        "visualization_mode": visualization_mode.value,
        "chain_level": chain_level,
        "node_r": node_r,
        "total_node": total_node,
        "line_length_min": line_length_min,
        "image_shape": image_shape,
        "processing_timestamp": datetime.now().isoformat(),
    }
    if gpu_accelerated:
        metadata["gpu_accelerated"] = True

    graphml: str = ""
    edges: List[Dict[str, Any]] = []
    if combined_graph and combined_graph.number_of_nodes() > 0:
        try:
            buf = io.StringIO()
            nx.write_graphml(combined_graph, buf)
            graphml = buf.getvalue()
        except (OSError, RuntimeError, TypeError, ValueError):
            graphml = ""

        for u, v, edge_attrs in combined_graph.edges(data=True):
            edges.append(
                {
                    "source_x": u[0],
                    "source_y": u[1],
                    "target_x": v[0],
                    "target_y": v[1],
                    **(edge_attrs or {}),
                }
            )

    return {
        "summary": {**summary, **metadata},
        "graphml": graphml,
        "edges": edges,
    }
