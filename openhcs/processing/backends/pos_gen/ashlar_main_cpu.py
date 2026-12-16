"""OpenHCS Interface for Ashlar CPU Stitching Algorithm.

Array-based EdgeAligner implementation that works directly with numpy arrays
instead of file-based readers.
"""
from __future__ import annotations

import logging
from typing import List, Tuple

import numpy as np
from arraypipe.memory import numpy as numpy_func

from openhcs.processing.backends.pos_gen.ashlar_config import (
    AshlarPositionRequest,
    build_ashlar_position_entry,
    calculate_initial_positions,
    convert_ashlar_positions_to_openhcs,
)
from openhcs.processing.backends.pos_gen.ashlar_edge_aligner import ArrayEdgeAligner

logger = logging.getLogger(__name__)


def _align_cpu(
    request: AshlarPositionRequest,
) -> Tuple[np.ndarray, List[Tuple[float, float]]]:
    initial_positions = calculate_initial_positions(
        request.image_stack,
        request.grid_dimensions,
        request.overlap_ratio,
    )
    tile_size = np.array(request.image_stack.shape[1:3])
    logger.info("Running complete Ashlar edge-based stitching algorithm")
    aligner = ArrayEdgeAligner(
        image_stack=request.image_stack,
        positions=initial_positions,
        tile_size=tile_size,
        alignment_config=request.alignment,
    )
    aligner.run()
    return request.image_stack, convert_ashlar_positions_to_openhcs(
        aligner.final_positions
    )


ashlar_compute_tile_positions_cpu = build_ashlar_position_entry(
    name="ashlar_compute_tile_positions_cpu",
    module_name=__name__,
    backend_label="Ashlar CPU",
    memory_decorator=numpy_func,
    align_fn=_align_cpu,
)
