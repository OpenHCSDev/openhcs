"""OpenHCS Interface for Ashlar GPU Stitching Algorithm.

Array-based EdgeAligner implementation that works directly with CuPy arrays
instead of file-based readers.
"""
from __future__ import annotations

import logging
from typing import List, Tuple

import numpy as np
from arraypipe.memory import cupy as cupy_func
from arraypipe.pipeline.function_contracts import artifact_inputs, artifact_outputs
from arraypipe.util.import_utils import optional_import_placeholder

from openhcs.processing.backends.pos_gen.ashlar_config import (
    AshlarPositionRequest,
    calculate_initial_positions,
    convert_ashlar_positions_to_openhcs,
    run_ashlar_position_request,
)
import networkx as nx
from openhcs.processing.backends.pos_gen.ashlar_edge_aligner import ArrayEdgeAligner
from openhcs.processing.backends.pos_gen.ashlar_registration_core import (
    Intersection,
    _get_window as _build_hann_window,
    _has_valid_2d_pair,
    ashlar_nccw_for_backend,
)
from openhcs.processing.backends.pos_gen.mist.boruvka_mst import build_mst_gpu_boruvka
from openhcs.processing.backends.pos_gen.tile_position_artifacts import (
    TILE_POSITIONS_OUTPUT,
)


logger = logging.getLogger(__name__)

cp = optional_import_placeholder("cupy")

class IntersectionGPU(Intersection):
    """Calculate intersection region between two tiles on CuPy arrays."""

    @classmethod
    def _array_module(cls):
        if not cp:
            raise ImportError("CuPy is required for GPU intersection calculations")
        return cp

def _get_window(shape):
    """Build a 2D Hann window (from Ashlar utils.get_window) on GPU."""
    if not cp:
        raise ImportError("CuPy is required for GPU window functions")
    return _build_hann_window(shape, xp=cp)

def ashlar_register_gpu(img1, img2, upsample=10):
    """GPU register function using cuCIM - matches CPU version with windowing only."""
    import cucim.skimage.registration

    if not _has_valid_2d_pair(img1, img2):
        return cp.array([0.0, 0.0]), cp.inf

    if not isinstance(img1, cp.ndarray):
        img1 = cp.asarray(img1)
    if not isinstance(img2, cp.ndarray):
        img2 = cp.asarray(img2)

    window = _get_window(img1.shape)
    img1w = img1.astype(cp.float32) * window
    img2w = img2.astype(cp.float32) * window

    try:
        shift, error, _phase_diff = cucim.skimage.registration.phase_cross_correlation(
            img1w, img2w, upsample_factor=upsample
        )
        shift = cp.asnumpy(shift)
        error = float(error)
        if error > 1.0:
            logger.warning(
                "Ashlar GPU: HIGH CORRELATION ERROR - Error=%.4f, Shift=(%.2f, %.2f)",
                error,
                shift[0],
                shift[1],
            )
    except Exception as e:
        logger.error("Ashlar GPU: CORRELATION FAILED - Exception: %s", e)
        shift = cp.array([0.0, 0.0])
        error = cp.inf

    return shift, error

def ashlar_nccw_no_preprocessing_gpu(img1, img2):
    """GPU nccw function - faithful to Ashlar but with better numerical stability."""
    return ashlar_nccw_for_backend(
        img1, img2, xp=cp, backend_label="GPU", validate_pair=False
    )

def ashlar_crop_gpu(img, offset, shape):
    """
    EXACT Ashlar crop function (from ashlar.utils.crop) for GPU arrays with boundary validation.

    Note that this only crops to the nearest whole-pixel offset.
    """
    # Convert to CuPy if needed
    if not isinstance(img, cp.ndarray):
        img = cp.asarray(img)
    if not isinstance(offset, cp.ndarray):
        offset = cp.asarray(offset)
    if not isinstance(shape, cp.ndarray):
        shape = cp.asarray(shape)

    # Validate inputs to prevent zero-sized arrays
    if cp.any(shape <= 0):
        raise ValueError(f"Invalid crop shape: {shape}. Shape must be positive.")

    # Note that this only crops to the nearest whole-pixel offset.
    start = cp.round(offset).astype(int)
    end = start + shape

    # Validate bounds to prevent invalid slicing
    img_shape = cp.array(img.shape)
    if cp.any(start < 0) or cp.any(end > img_shape):
        # Clip to valid bounds
        start = cp.maximum(start, 0)
        end = cp.minimum(end, img_shape)

        # Recalculate shape after clipping
        new_shape = end - start
        if cp.any(new_shape <= 0):
            raise ValueError(
                f"Invalid crop region after bounds checking: start={start}, end={end}, img_shape={img_shape}"
            )

    img = img[start[0] : end[0], start[1] : end[1]]
    return img

class ArrayEdgeAlignerGPU(ArrayEdgeAligner):
    """
    Array-based EdgeAligner that runs the Ashlar algorithm on CuPy GPU arrays.
    """

    _intersection_cls = IntersectionGPU

    def _prepare_image_stack(self, image_stack):
        return cp.asarray(image_stack)

    def _as_cpu(self, value):
        return cp.asnumpy(value) if isinstance(value, cp.ndarray) else super()._as_cpu(value)

    def _to_array(self, value, *, dtype=None):
        return cp.asarray(value, dtype=cp.float64 if dtype is float else dtype)

    def _empty_array(self, shape):
        return cp.empty(shape)

    def _full_array(self, shape, fill_value):
        return cp.full(shape, fill_value)

    def _register_images(self, img1, img2, *, upsample):
        return ashlar_register_gpu(img1, img2, upsample=upsample)

    def _nccw_images(self, img1, img2):
        return ashlar_nccw_no_preprocessing_gpu(img1, img2)

    def _crop_image(self, img, offset, shape):
        return ashlar_crop_gpu(img, offset, shape)

    def build_spanning_tree(self):
        """Build minimum spanning tree using GPU Boruvka algorithm."""
        valid_edges = [
            (t1, t2, shift, error)
            for (t1, t2), (shift, error) in self._cache.items()
            if cp.isfinite(error)
        ]

        if len(valid_edges) == 0:
            self.spanning_tree = nx.Graph()
            self.spanning_tree.add_nodes_from(range(len(self.positions)))
            return

        connection_from = cp.array(
            [t1 for t1, t2, shift, error in valid_edges], dtype=cp.int32
        )
        connection_to = cp.array(
            [t2 for t1, t2, shift, error in valid_edges], dtype=cp.int32
        )
        connection_dx = cp.array(
            [shift[1] for t1, t2, shift, error in valid_edges], dtype=cp.float32
        )
        connection_dy = cp.array(
            [shift[0] for t1, t2, shift, error in valid_edges], dtype=cp.float32
        )
        connection_quality = cp.array(
            [-error for t1, t2, shift, error in valid_edges], dtype=cp.float32
        )

        num_nodes = len(self.positions)
        try:
            mst_result = build_mst_gpu_boruvka(
                connection_from,
                connection_to,
                connection_dx,
                connection_dy,
                connection_quality,
                num_nodes,
            )
        except (ArithmeticError, RuntimeError, TypeError, ValueError) as e:
            logger.warning(f"Boruvka MST failed, falling back to NetworkX: {e}")
            super().build_spanning_tree()
            return

        self.spanning_tree = nx.Graph()
        self.spanning_tree.add_nodes_from(range(num_nodes))
        for edge in mst_result:
            self.spanning_tree.add_edge(edge.from_, edge.to, weight=0.0)


logger = logging.getLogger(__name__)
cp = optional_import_placeholder("cupy")


def _is_cupy_array(value) -> bool:
    """Return whether value is a CuPy array for real and optional-import modules."""
    return bool(cp) and isinstance(cp.ndarray, type) and isinstance(value, cp.ndarray)


def _align_gpu(
    request: AshlarPositionRequest,
) -> Tuple[np.ndarray, List[Tuple[float, float]]]:
    request_stack_is_gpu = _is_cupy_array(request.image_stack)
    image_stack_gpu = (
        request.image_stack if request_stack_is_gpu else cp.asarray(request.image_stack)
    )
    initial_positions = calculate_initial_positions(
        image_stack_gpu,
        request.grid_dimensions,
        request.overlap_ratio,
        array_factory=lambda rows: cp.array(rows, dtype=cp.float64),
    )
    tile_size = cp.array(image_stack_gpu.shape[1:3])
    logger.info("Running complete Ashlar edge-based stitching algorithm on GPU")
    aligner = ArrayEdgeAlignerGPU(
        image_stack=image_stack_gpu,
        positions=initial_positions,
        tile_size=tile_size,
        alignment_config=request.alignment,
    )
    aligner.run()
    positions = convert_ashlar_positions_to_openhcs(
        aligner.final_positions,
        to_numpy=lambda arr: cp.asnumpy(arr) if isinstance(arr, cp.ndarray) else arr,
    )
    result_stack = (
        image_stack_gpu if request_stack_is_gpu else cp.asnumpy(image_stack_gpu)
    )
    return result_stack, positions


@artifact_inputs("grid_dimensions")
@artifact_outputs(TILE_POSITIONS_OUTPUT)
@cupy_func
def ashlar_compute_tile_positions_gpu(
    image_stack,
    grid_dimensions: Tuple[int, int],
    overlap_ratio: float = 0.1,
    pixel_size: float = 1.0,
    max_shift: float = 30.0,
    stitch_alpha: float = 0.05,
    max_error: float = None,
    randomize: bool = False,
    verbose: bool = False,
    upsample_factor: int = 50,
    permutation_upsample: int = 1,
    permutation_samples: int = 1000,
    min_permutation_samples: int = 10,
    max_permutation_tries: int = 100,
    window_size_factor: float = 0.15,
) -> Tuple[np.ndarray, List[Tuple[float, float]]]:
    """Compute tile positions using the Ashlar GPU algorithm.

    Args:
        image_stack: 3D numpy/cupy array of shape ``(num_tiles, height, width)``.
        grid_dimensions: ``(grid_rows, grid_cols)`` matching ``len(image_stack)``.
        overlap_ratio: Expected fractional overlap between adjacent tiles (0.0-1.0).
        pixel_size: Physical size of one pixel in micrometers (µm/pixel).
        max_shift: Maximum allowed shift correction in micrometers.
        stitch_alpha: Statistical error threshold alpha (0.0-1.0).
        max_error: Explicit error threshold (``None`` auto-computes via permutations).
        randomize: Whether to randomize the permutation-test RNG seed.
        verbose: Enable detailed progress logging.
        upsample_factor: Sub-pixel phase cross-correlation upsampling factor.
        permutation_upsample: Upsampling factor for permutation testing.
        permutation_samples: Number of random permutation samples.
        min_permutation_samples: Minimum permutation samples for small datasets.
        max_permutation_tries: Maximum attempts to sample non-overlapping strips.
        window_size_factor: Fraction of tile size for maximum overlap window.

    Returns:
        ``(image_stack, positions)`` where ``positions`` are ``(x, y)`` tuples.
    """
    request = AshlarPositionRequest.from_parameters(
        image_stack=image_stack,
        grid_dimensions=grid_dimensions,
        overlap_ratio=overlap_ratio,
        pixel_size=pixel_size,
        max_shift=max_shift,
        stitch_alpha=stitch_alpha,
        max_error=max_error,
        randomize=randomize,
        verbose=verbose,
        upsample_factor=upsample_factor,
        permutation_upsample=permutation_upsample,
        permutation_samples=permutation_samples,
        min_permutation_samples=min_permutation_samples,
        max_permutation_tries=max_permutation_tries,
        window_size_factor=window_size_factor,
    )
    return run_ashlar_position_request(
        request,
        backend_label="Ashlar GPU",
        align_fn=_align_gpu,
        log_start=verbose,
    )
