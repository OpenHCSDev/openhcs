from __future__ import annotations
from typing import TypeVar

from openhcs.processing.backends.processors.image_stack_operations import BackendArray


import io
from datetime import datetime
from enum import Enum
from typing import Dict, List, Optional, Tuple

import networkx as nx
import numpy as np

_HmmArrayT = TypeVar('_HmmArrayT', np.ndarray, BackendArray)
import skimage
from skimage.feature import blob_dog as local_max, canny
from skimage.filters import median

from arraypipe.materialization.contracts import MaterializationSpec
from arraypipe.materialization.options import (
    CsvOptions,
    JsonOptions,
    TextOptions,
    TiffStackOptions,
)
from polystore.constants import Backend
from openhcs.processing.backends.analysis.hmm_axon_visualizations import (
    VisualizationMode,
    extract_graph,
    normalize,
)


HMM_TRACE_ARTIFACT_OUTPUTS = (
    (
        "hmm_analysis",
        MaterializationSpec(
            JsonOptions(source="summary", filename_suffix=".json"),
            TextOptions(source="graphml", filename_suffix="_graph.graphml"),
            CsvOptions(source="edges", filename_suffix="_edges.csv"),
            primary=0,
            allowed_backends=[Backend.DISK.value],
        ),
    ),
    (
        "trace_visualizations",
        MaterializationSpec(
            TiffStackOptions(
                normalize_uint8=True,
                summary_suffix="_trace_summary.txt",
            )
        ),
    ),
)


def run_alva_hmm_seeding(
    image,
    seed_xx,
    seed_yy,
    *,
    hmm_cls,
    branch_module,
    chain_method: str,
    chain_level: float = 1.05,
    total_node: int | None = 8,
    node_r: int | None = None,
    line_length_min: int = 32,
    hmm_kwargs: dict[str, object] | None = None,
):
    """Run AlvaHmm chain tracing and branch connection for CPU or Torbi backends."""
    alva_hmm = hmm_cls(
        np.copy(image),
        total_node=total_node,
        total_path=None,
        node_r=node_r,
        node_angle_max=None,
        **(hmm_kwargs or {}),
    )
    chain_hmm_1st, pair_chain_hmm, _pair_seed_xx, _pair_seed_yy = getattr(
        alva_hmm, chain_method
    )(seed_xx=seed_xx, seed_yy=seed_yy, chain_level=chain_level)
    chain_im_fine = alva_hmm.chain_image(chain_hmm_1st, pair_chain_hmm)
    return branch_module.connect_way(
        chain_im_fine,
        line_length_min=line_length_min,
        free_zone_from_y0=None,
    )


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


def boundary_masking_canny(image):
    bool_im_axon_edit = canny(image)
    bool_im_axon_edit[:, :2] = False
    bool_im_axon_edit[:, -2:] = False
    bool_im_axon_edit[:2, :] = False
    bool_im_axon_edit[-2:, :] = False
    return np.array(bool_im_axon_edit, dtype=np.int64)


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


def _compile_hmm_analysis_results(
    combined_graph: nx.Graph,
    all_graphs: List[nx.Graph],
    image_shape: Tuple[int, ...],
    seeding_method: SeedingMethod,
    visualization_mode: VisualizationMode,
    chain_level: float,
    node_r: Optional[int],
    total_node: Optional[int],
    line_length_min: int,
    *,
    algorithm: str = "alvahmm_rrs_torbi",
    gpu_accelerated: bool = True,
) -> Dict[str, object]:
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
    metadata: Dict[str, object] = {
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
    edges: List[Dict[str, object]] = []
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


def run_hmm_trace_stack(
    image_stack: _HmmArrayT,
    *,
    ndim_label: str,
    extract_slice,
    trace_slice,
    seeding_method: SeedingMethod,
    return_trace_visualizations: bool,
    trace_visualization_mode: VisualizationMode,
    chain_level: float,
    node_r: Optional[int],
    total_node: Optional[int],
    line_length_min: int,
    num_seeds: int,
    min_sigma: float,
    max_sigma: float,
    threshold: float,
    normalize_image: bool,
    percentile: float,
    algorithm: str,
    gpu_accelerated: bool,
) -> Tuple[_HmmArrayT, Dict[str, object], List[np.ndarray]]:
    """Shared Z-slice HMM neurite tracing loop for CPU and Torbi backends."""
    if image_stack.ndim != 3:
        raise ValueError(f"Expected 3D {ndim_label}, got {image_stack.ndim}D")

    all_graphs: List[nx.Graph] = []
    trace_visualizations: List[np.ndarray] = []

    for z in range(image_stack.shape[0]):
        im_axon = extract_slice(image_stack[z])
        if normalize_image:
            im_axon = normalize(im_axon, percentile=percentile)
        seed_xx, seed_yy = seeding_method.generate_seeds(
            im_axon,
            num_seeds=num_seeds,
            min_sigma=min_sigma,
            max_sigma=max_sigma,
            threshold=threshold,
        )
        root_tree_yy, root_tree_xx, _root_tip_yy, _root_tip_xx = trace_slice(
            im_axon, seed_xx, seed_yy
        )
        graph = extract_graph(root_tree_xx, root_tree_yy)
        all_graphs.append(graph)
        if return_trace_visualizations:
            trace_visualizations.append(trace_visualization_mode.render(im_axon, graph))

    combined_graph = all_graphs[0] if all_graphs else nx.Graph()
    analysis_results = _compile_hmm_analysis_results(
        combined_graph,
        all_graphs,
        image_stack.shape,
        seeding_method,
        trace_visualization_mode,
        chain_level,
        node_r,
        total_node,
        line_length_min,
        algorithm=algorithm,
        gpu_accelerated=gpu_accelerated,
    )
    return image_stack, analysis_results, trace_visualizations
