# Torbi-accelerated version of hmm_axon.py
from __future__ import annotations

from openhcs.processing.backends.analysis.hmm_axon_seeding import (
    SeedingMethod,
    run_hmm_trace_stack,
)
from openhcs.processing.backends.analysis.hmm_axon_visualizations import (
    VisualizationMode,
)

"""
OpenHCS-compatible neurite tracing using alvahmm RRS algorithm with torbi GPU acceleration.

This version uses torbi for GPU-accelerated Viterbi decoding while maintaining
the same API as the original CPU version.
"""

from typing import Any, Dict, List, Optional, Tuple

import numpy as np

from polystore.constants import Backend
from arraypipe.util.lazy_gpu_imports import torch
from arraypipe.memory import torch as torch_func
from arraypipe.pipeline.function_contracts import artifact_outputs
from arraypipe.materialization.options import (
    CsvOptions,
    JsonOptions,
    TextOptions,
    TiffStackOptions,
)
from arraypipe.materialization.contracts import MaterializationSpec

# Import torch using the established optional import pattern
from arraypipe.util.import_utils import optional_import_placeholder

# Import torbi for GPU-accelerated Viterbi decoding
torbi = optional_import_placeholder("torbi")


## Greenfield: materialization is writer-driven (no custom materializers).


# Import alvahmm submodules through the optional import boundary so a partial
# installation cannot break module discovery or seize root logging.
alva_MCMC_torbi = optional_import_placeholder("alva_machinery.markov.aChain_torbi")
alva_MCMC = optional_import_placeholder("alva_machinery.markov.aChain")
alva_branch = optional_import_placeholder("alva_machinery.branching.aWay")
ALVA_AVAILABLE = bool(alva_MCMC_torbi and alva_MCMC and alva_branch)


def selected_seeding_torbi(
    image,
    seed_xx,
    seed_yy,
    chain_level=1.05,
    total_node=8,
    node_r=None,
    line_length_min=32,
    device=None,
):
    """
    Torbi-accelerated version of selected_seeding with batched processing.

    Processes all seeds in parallel using torbi's batch capabilities for maximum GPU utilization.
    """
    print(f"🚀 Processing {len(seed_xx)} seeds in parallel with torbi GPU acceleration")

    im_copy = np.copy(image)

    # Use torbi-accelerated HMM class with batched processing
    alva_HMM = alva_MCMC_torbi.AlvaHmmTorbi(
        im_copy,
        total_node=total_node,
        total_path=None,
        node_r=node_r,
        node_angle_max=None,
        device=device,
    )

    # Perform batched bidirectional HMM tracing with torbi acceleration
    chain_HMM_1st, pair_chain_HMM, _pair_seed_xx, _pair_seed_yy = (
        alva_HMM.pair_HMM_chain_batched(
            seed_xx=seed_xx, seed_yy=seed_yy, chain_level=chain_level
        )
    )

    chain_im_fine = alva_HMM.chain_image(chain_HMM_1st, pair_chain_HMM)
    return alva_branch.connect_way(
        chain_im_fine, line_length_min=line_length_min, free_zone_from_y0=None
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
            TiffStackOptions(normalize_uint8=True, summary_suffix="_trace_summary.txt")
        ),
    ),
)
@torch_func
def trace_neurites_rrs_alva_torbi(
    image_stack: torch.Tensor,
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
) -> Tuple[torch.Tensor, Dict[str, Any], List[np.ndarray]]:
    """
    Trace neurites using the alvahmm RRS algorithm with torbi GPU acceleration.

    This is the GPU-accelerated version using torbi for Viterbi decoding while
    maintaining the same API as the CPU version. Falls back to CPU if torbi
    is not available.

    Args:
        image_stack: 3D torch tensor of shape (Z, Y, X) - input image stack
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
    device = image_stack.device
    return run_hmm_trace_stack(
        image_stack,
        ndim_label="tensor",
        extract_slice=lambda slc: slc.cpu().numpy().astype(np.float64),
        trace_slice=lambda im_axon, seed_xx, seed_yy: selected_seeding_torbi(
            im_axon,
            seed_xx,
            seed_yy,
            chain_level=chain_level,
            node_r=node_r,
            total_node=total_node,
            line_length_min=line_length_min,
            device=device,
        ),
        seeding_method=seeding_method,
        return_trace_visualizations=return_trace_visualizations,
        trace_visualization_mode=trace_visualization_mode,
        chain_level=chain_level,
        node_r=node_r,
        total_node=total_node,
        line_length_min=line_length_min,
        num_seeds=num_seeds,
        min_sigma=min_sigma,
        max_sigma=max_sigma,
        threshold=threshold,
        normalize_image=normalize_image,
        percentile=percentile,
        algorithm="alvahmm_rrs_torbi",
        gpu_accelerated=True,
    )
