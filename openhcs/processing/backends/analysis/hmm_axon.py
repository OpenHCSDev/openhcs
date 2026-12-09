"""
OpenHCS-compatible neurite tracing using alvahmm RRS algorithm.

Converted from file-based processing to pure array-in/array-out functions
following OpenHCS patterns.
"""

from typing import Any, Dict, List, Optional, Tuple

import networkx as nx
import numpy as np

from openhcs.constants.constants import Backend
from openhcs.core.materialization.contracts import MaterializationSpec
from openhcs.core.materialization.options import (
    CsvOptions,
    JsonOptions,
    TextOptions,
    TiffStackOptions,
)
from openhcs.core.memory import numpy
from openhcs.core.pipeline.function_contracts import artifact_outputs
from openhcs.processing.backends.analysis.hmm_axon_seeding import (
    SeedingMethod,
    _compile_hmm_analysis_results,
)
from openhcs.processing.backends.analysis.hmm_axon_visualizations import (
    VisualizationMode,
    extract_graph,
    normalize,
)
from openhcs.utils.import_utils import optional_import_placeholder

# Import alvahmm from its optional dependency without granting it root logging.
alva_MCMC = optional_import_placeholder("alva_machinery.markov.aChain")
alva_branch = optional_import_placeholder("alva_machinery.branching.aWay")
ALVA_AVAILABLE = bool(alva_MCMC and alva_branch)


def selected_seeding(
    image,
    seed_xx,
    seed_yy,
    chain_level=1.05,
    total_node=8,
    node_r=None,
    line_length_min=32,
):
    im_copy = np.copy(image)
    alva_HMM = alva_MCMC.AlvaHmm(
        im_copy,
        total_node=total_node,
        total_path=None,
        node_r=node_r,
        node_angle_max=None,
    )
    chain_HMM_1st, pair_chain_HMM, pair_seed_xx, pair_seed_yy = alva_HMM.pair_HMM_chain(
        seed_xx=seed_xx,
        seed_yy=seed_yy,
        chain_level=chain_level,
    )
    for chain_i in [0, 1]:
        chain_HMM = [chain_HMM_1st, pair_chain_HMM][chain_i]
        real_chain_ii, real_chain_aa, real_chain_xx, real_chain_yy = chain_HMM[0:4]
        seed_node_xx, seed_node_yy = chain_HMM[4:6]

    chain_im_fine = alva_HMM.chain_image(
        chain_HMM_1st,
        pair_chain_HMM,
    )
    return alva_branch.connect_way(
        chain_im_fine,
        line_length_min=line_length_min,
        free_zone_from_y0=None,
    )


@artifact_outputs(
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
@numpy
def trace_neurites_rrs_alva(
    image_stack: np.ndarray,
    seeding_method: SeedingMethod = SeedingMethod.BLOB_DETECTION,
    return_trace_visualizations: bool = False,
    trace_visualization_mode: VisualizationMode = VisualizationMode.TRACE_ONLY,
    chain_level: float = 1.05,
    node_r: Optional[int] = None,
    total_node: Optional[int] = None,
    line_length_min: int = 32,
    num_seeds: int = 100,
    min_sigma: float = 1.0,
    max_sigma: float = 2.0,
    threshold: float = 0.02,
    normalize_image: bool = False,
    percentile: float = 99.9,
) -> Tuple[np.ndarray, Dict[str, Any], List[np.ndarray]]:
    """
    Trace neurites using the alvahmm RRS (Random-Reaction-Seed) algorithm.

    This is the OpenHCS-compatible version of the original alvahmm implementation.
    Performs bidirectional HMM tracing with branching analysis to reconstruct
    complete neurite morphology.

    Args:
        image_stack: 3D array of shape (Z, Y, X) - input image stack
        seeding_method: Method for seed generation (RANDOM=paper default, BLOB_DETECTION=enhanced)
        return_trace_visualizations: Whether to generate trace visualizations as special output
        trace_visualization_mode: How to visualize results (NONE, TRACE_ONLY, OVERLAY)
        chain_level: Validation threshold for HMM chains (default: 1.05)
        node_r: Path length between adjacent nodes (default: None, uses alvahmm default)
        total_node: Number of HMM nodes in chain (default: None, uses alvahmm default)
        line_length_min: Minimum line length for connection (default: 32)
        num_seeds: Number of seeds for random seeding method (default: 100)
        min_sigma: Minimum sigma for blob detection (default: 1.0)
        max_sigma: Maximum sigma for blob detection (default: 2.0)
        threshold: Threshold for blob detection (default: 0.02)
        normalize_image: Whether to apply percentile normalization (default: False, paper doesn't use)
        percentile: Percentile for normalization if enabled (default: 99.9)

    Returns:
        result_image: Original image stack unchanged (Z, Y, X)
        analysis_results: HMM analysis data structure with graph and metrics
        trace_visualizations: (Special output) List of visualization arrays if return_trace_visualizations=True
    """
    # Validate input is 3D
    if image_stack.ndim != 3:
        raise ValueError(f"Expected 3D array, got {image_stack.ndim}D")

    # Process each slice individually
    Z, Y, X = image_stack.shape
    all_graphs = []
    trace_visualizations = []

    for z in range(Z):
        im_axon = image_stack[z].astype(np.float64)

        # Optional normalization (removed from default, paper doesn't use)
        if normalize_image:
            im_axon = normalize(im_axon, percentile=percentile)

        # Generate seeds using selected method
        seed_xx, seed_yy = seeding_method.generate_seeds(
            im_axon,
            num_seeds=num_seeds,
            min_sigma=min_sigma,
            max_sigma=max_sigma,
            threshold=threshold,
        )

        # Perform RRS tracing with bidirectional HMM chains
        root_tree_yy, root_tree_xx, root_tip_yy, root_tip_xx = selected_seeding(
            im_axon,
            seed_xx,
            seed_yy,
            chain_level=chain_level,
            node_r=node_r,
            total_node=total_node,
            line_length_min=line_length_min,
        )

        # Extract graph representation for this slice
        graph = extract_graph(root_tree_xx, root_tree_yy)
        all_graphs.append(graph)

        # Create visualization for this slice if requested
        if return_trace_visualizations:
            visualization = trace_visualization_mode.render(im_axon, graph)
            trace_visualizations.append(visualization)

    # Combine all graphs (for compatibility, return the first one)
    combined_graph = all_graphs[0] if all_graphs else nx.Graph()

    # Compile analysis results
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
        algorithm="alvahmm_rrs",
        gpu_accelerated=False,
    )

    # Always return original image, analysis results, and trace visualizations
    return image_stack, analysis_results, trace_visualizations
