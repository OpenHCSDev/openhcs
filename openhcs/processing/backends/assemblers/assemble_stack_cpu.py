"""CPU implementation of image assembly functions with fixed/dynamic blending."""
from __future__ import annotations

from typing import List, Tuple, Union

import numpy as np  # type: ignore
from arraypipe.array_callable.processing_contracts import VolumetricToSliceContract
from arraypipe.memory import numpy as numpy_func
from arraypipe.callable.function_contracts import artifact_inputs
from scipy.ndimage import affine_transform  # type: ignore

from openhcs.processing.backends.assemblers.blending import (
    TileBlendMethod,
    assemble_tile_stack,
    to_numpy,
)


@artifact_inputs("positions")
@numpy_func(contract=VolumetricToSliceContract)
def assemble_stack_cpu(
    image_tiles: np.ndarray,
    positions: Union[List[Tuple[float, float]], "np.ndarray"],
    blend_method: TileBlendMethod = TileBlendMethod.FIXED,
    fixed_margin_ratio: float = 0.1,
    overlap_blend_fraction: float = 1.0,
) -> np.ndarray:
    """Stitch/assemble overlapping image tiles with simple blending.

    Args:
        image_tiles: 3D array of tiles (N, H, W)
        positions: List of (x, y) tuples or 2D array [N, 2]
        blend_method: "none", "fixed", or "dynamic"
        fixed_margin_ratio: Ratio for fixed blending (e.g., 0.1 = 10%)
        overlap_blend_fraction: For dynamic mode, fraction of overlap to blend
    """
    return assemble_tile_stack(
        image_tiles,
        positions,
        xp=np,
        zeros_float32=lambda shape: np.zeros(shape, dtype=np.float32),
        affine_sampler=affine_transform,
        backend_name="NumPy",
        blend_method=blend_method,
        fixed_margin_ratio=fixed_margin_ratio,
        overlap_blend_fraction=overlap_blend_fraction,
        normalize_positions=lambda value: (
            value if isinstance(value, np.ndarray) else to_numpy(value)
        ),
    )
