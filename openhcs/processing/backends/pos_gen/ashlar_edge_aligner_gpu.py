"""GPU edge alignment and cross-correlation registration for Ashlar."""

from __future__ import annotations

import logging
from collections.abc import Mapping
from dataclasses import dataclass

import networkx as nx

from openhcs.processing.backends.pos_gen.ashlar_edge_aligner import ArrayEdgeAligner
from openhcs.processing.backends.pos_gen.ashlar_registration_core import (
    Intersection,
    _get_window as _build_hann_window,
    _has_valid_2d_pair,
    ashlar_nccw_for_backend,
)
from openhcs.processing.backends.pos_gen.mist.boruvka_mst import build_mst_gpu_boruvka
from arraypipe.util.import_utils import optional_import_placeholder

logger = logging.getLogger(__name__)


# Import CuPy using the established optional import pattern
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


@dataclass(frozen=True)
class _SpanningTreeEdge:
    from_: int
    to: int
    quality: float = 0.0

    @classmethod
    def from_mapping(cls, edge: Mapping[str, object]) -> _SpanningTreeEdge:
        return cls(
            from_=int(edge["from"]),
            to=int(edge["to"]),
            quality=float(edge["quality"]) if "quality" in edge else 0.0,
        )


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
        for edge in mst_result["edges"]:
            decoded_edge = _SpanningTreeEdge.from_mapping(edge)
            self.spanning_tree.add_edge(
                decoded_edge.from_,
                decoded_edge.to,
                weight=-decoded_edge.quality,
            )
