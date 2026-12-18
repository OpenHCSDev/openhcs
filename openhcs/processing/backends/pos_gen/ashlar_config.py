"""Shared request records and execution helpers for Ashlar position generation."""

from __future__ import annotations
from typing import Generic, TypeVar

from openhcs.processing.backends.processors.image_stack_operations import BackendArray

import logging
from collections.abc import Callable, Sequence
from dataclasses import dataclass
from typing import List, Tuple

import numpy as np

from arraypipe.pipeline.function_contracts import artifact_inputs, artifact_outputs

from openhcs.processing.backends.pos_gen.tile_position_artifacts import (
    TILE_POSITIONS_OUTPUT,
)

logger = logging.getLogger(__name__)
_AshlarArrayT = TypeVar('_AshlarArrayT', np.ndarray, BackendArray)


def build_ashlar_position_entry(
    *,
    name: str,
    module_name: str,
    backend_label: str,
    memory_decorator: Callable[..., object],
    align_fn: Callable[[AshlarPositionRequest], Tuple[_AshlarArrayT, List[Tuple[float, float]]]],
    log_start_from_verbose: bool = False,
) -> Callable[..., Tuple[_AshlarArrayT, List[Tuple[float, float]]]]:
    """Build one decorated Ashlar tile-position entry point for CPU or GPU."""

    def _compute_tile_positions(
        image_stack: np.ndarray,
        grid_dimensions: Tuple[int, int],
        overlap_ratio: float = 0.1,
        pixel_size: float = 1.0,
        max_shift: float = 30.0,
        stitch_alpha: float = 0.05,
        max_error: float | None = None,
        randomize: bool = False,
        verbose: bool = False,
        upsample_factor: int = 50,
        permutation_upsample: int = 1,
        permutation_samples: int = 1000,
        min_permutation_samples: int = 10,
        max_permutation_tries: int = 100,
        window_size_factor: float = 0.15,
    ) -> Tuple[_AshlarArrayT, List[Tuple[float, float]]]:
        """Compute tile positions using the Ashlar edge-alignment algorithm."""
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
            backend_label=backend_label,
            align_fn=align_fn,
            log_start=verbose if log_start_from_verbose else True,
        )

    _compute_tile_positions.__name__ = name
    _compute_tile_positions.__module__ = module_name
    _compute_tile_positions.__qualname__ = name
    return artifact_inputs("grid_dimensions")(
        artifact_outputs(TILE_POSITIONS_OUTPUT)(
            memory_decorator(_compute_tile_positions)
        )
    )


@dataclass(frozen=True, slots=True)
class AshlarAlignmentConfig:
    """Alignment parameters shared by CPU and GPU Ashlar implementations."""

    pixel_size: float = 1.0
    max_shift: float = 30.0
    stitch_alpha: float = 0.05
    max_error: float | None = None
    randomize: bool = False
    verbose: bool = False
    upsample_factor: int = 50
    permutation_upsample: int = 1
    permutation_samples: int = 1000
    min_permutation_samples: int = 10
    max_permutation_tries: int = 100
    window_size_factor: float = 0.15





@dataclass(frozen=True, slots=True)
class AshlarPositionRequest(Generic[_AshlarArrayT]):
    """Public Ashlar position-generation request normalized for implementation."""

    image_stack: _AshlarArrayT
    grid_dimensions: Tuple[int, int]
    overlap_ratio: float
    alignment: AshlarAlignmentConfig

    @classmethod
    def from_parameters(
        cls,
        *,
        image_stack: _AshlarArrayT,
        grid_dimensions: Tuple[int, int],
        overlap_ratio: float,
        pixel_size: float = 1.0,
        max_shift: float = 30.0,
        stitch_alpha: float = 0.05,
        max_error: float | None = None,
        randomize: bool = False,
        verbose: bool = False,
        upsample_factor: int = 50,
        permutation_upsample: int = 1,
        permutation_samples: int = 1000,
        min_permutation_samples: int = 10,
        max_permutation_tries: int = 100,
        window_size_factor: float = 0.15,
    ) -> AshlarPositionRequest[_AshlarArrayT]:
        """Build a position request and its nested alignment config from backend options."""
        return cls(
            image_stack=image_stack,
            grid_dimensions=grid_dimensions,
            overlap_ratio=overlap_ratio,
            alignment=AshlarAlignmentConfig(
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
            ),
        )


def calculate_initial_positions(
    image_stack: _AshlarArrayT,
    grid_dims: Tuple[int, int],
    overlap_ratio: float,
    *,
    array_factory: Callable[[list[list[float]]], object] | None = None,
) -> object:
    """Calculate initial grid positions in ``(y, x)`` coordinates from overlap ratio."""
    _, grid_cols = grid_dims
    tile_height, tile_width = image_stack.shape[1:3]
    spacing_factor = 1.0 - overlap_ratio
    positions = [
        [
            (tile_idx // grid_cols) * tile_height * spacing_factor,
            (tile_idx % grid_cols) * tile_width * spacing_factor,
        ]
        for tile_idx in range(len(image_stack))
    ]
    if array_factory is not None:
        return array_factory(positions)
    return np.array(positions, dtype=float)


def fallback_grid_positions(
    image_stack: _AshlarArrayT,
    grid_dims: Tuple[int, int],
    overlap_ratio: float,
) -> List[Tuple[float, float]]:
    """Return fallback ``(x, y)`` OpenHCS grid positions."""
    _, grid_cols = grid_dims
    tile_height, tile_width = image_stack.shape[1:3]
    spacing_factor = 1.0 - overlap_ratio
    return [
        (
            float((tile_idx % grid_cols) * tile_width * spacing_factor),
            float((tile_idx // grid_cols) * tile_height * spacing_factor),
        )
        for tile_idx in range(len(image_stack))
    ]


def convert_ashlar_positions_to_openhcs(
    ashlar_positions: Sequence[Sequence[float]] | np.ndarray | BackendArray,
    *,
    to_numpy: Callable[[Sequence[Sequence[float]] | np.ndarray | BackendArray], Sequence[Sequence[float]] | np.ndarray | BackendArray] | None = None,
) -> List[Tuple[float, float]]:
    """Convert Ashlar ``(y, x)`` coordinates to OpenHCS ``(x, y)`` tuples."""
    resolved = to_numpy(ashlar_positions) if to_numpy is not None else ashlar_positions
    return [
        (float(resolved[tile_idx][1]), float(resolved[tile_idx][0]))
        for tile_idx in range(len(resolved))
    ]


def run_ashlar_position_request(
    request: AshlarPositionRequest,
    *,
    backend_label: str,
    align_fn: Callable[[AshlarPositionRequest], Tuple[_AshlarArrayT, List[Tuple[float, float]]]],
    log_start: bool = True,
) -> Tuple[_AshlarArrayT, List[Tuple[float, float]]]:
    """Run one Ashlar backend alignment with shared logging and grid fallback."""
    grid_rows, grid_cols = request.grid_dimensions
    if log_start:
        logger.info(
            f"{backend_label}: Processing {grid_rows}x{grid_cols} grid with {len(request.image_stack)} tiles"
        )
    try:
        result_stack, positions = align_fn(request)
        logger.info(f"{backend_label} algorithm completed successfully")
    except Exception as exc:
        logger.error(f"{backend_label} algorithm failed: {exc}")
        logger.warning("Falling back to grid-based positioning")
        positions = fallback_grid_positions(
            request.image_stack, request.grid_dimensions, request.overlap_ratio
        )
        result_stack = request.image_stack
    logger.info(f"{backend_label}: Completed processing {len(positions)} tile positions")
    return result_stack, positions
