"""CuPy implementation of image assembly functions."""
from __future__ import annotations

from typing import List, Tuple, Union

from arraypipe.array_callable.processing_contracts import VolumetricToSliceContract
from arraypipe.memory import cupy as cupy_func
from arraypipe.callable.function_contracts import artifact_inputs
from arraypipe.util.import_utils import optional_import_placeholder

from openhcs.processing.backends.assemblers.blending import (
    TileBlendMethod,
    assemble_tile_stack,
)

cp = optional_import_placeholder("cupy")
cupyx_scipy = optional_import_placeholder("cupyx.scipy.ndimage") if cp else None
affine_transform = cupyx_scipy.affine_transform if cupyx_scipy else None


@artifact_inputs("positions")
@cupy_func(contract=VolumetricToSliceContract)
def assemble_stack_cupy(
    image_tiles: cp.ndarray,  # type: ignore
    positions: Union[List[Tuple[float, float]], "cp.ndarray"],  # type: ignore
    blend_method: TileBlendMethod = TileBlendMethod.FIXED,
    fixed_margin_ratio: float = 0.1,
    overlap_blend_fraction: float = 1.0,
) -> cp.ndarray:  # type: ignore
    """GPU-accelerated assembly using the shared tile-blending pipeline.

    Args:
        image_tiles: 3D CuPy array of tiles (N, H, W)
        positions: List of (x, y) tuples or 2D array [N, 2]
        blend_method: "none", "fixed", or "dynamic"
        fixed_margin_ratio: Ratio for fixed blending (e.g., 0.1 = 10%)
        overlap_blend_fraction: For dynamic mode, fraction of overlap to blend

    Returns:
        2D CuPy array (H_canvas, W_canvas) with the source tile axis contracted
    """
    if affine_transform is None:
        raise RuntimeError(
            "cupyx.scipy.ndimage.affine_transform is required for CuPy stack assembly."
        )
    return assemble_tile_stack(
        image_tiles,
        positions,
        xp=cp,
        zeros_float32=lambda shape: cp.zeros(shape, dtype=cp.float32),
        affine_sampler=affine_transform,
        backend_name="CuPy",
        blend_method=blend_method,
        fixed_margin_ratio=fixed_margin_ratio,
        overlap_blend_fraction=overlap_blend_fraction,
        as_cpu=cp.asnumpy,
    )
