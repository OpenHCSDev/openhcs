"""Nominal image-tile blending and stack-assembly contract shared by backends."""

from __future__ import annotations

import logging
from collections.abc import Callable, Iterable, Mapping
from dataclasses import dataclass
from enum import Enum
from math import floor, isfinite
from typing import Any, TypeVar

from arraybridge import MemoryType, detect_memory_type

logger = logging.getLogger(__name__)

BlendMasksT = TypeVar("BlendMasksT")


def _identity(value: Any) -> Any:
    return value


def to_numpy(tensor: Any) -> Any:
    """Convert any registered array backend value to a NumPy ndarray."""
    try:
        memory_type = MemoryType(detect_memory_type(tensor))
    except (TypeError, ValueError) as exc:
        raise ValueError(f"Unsupported tensor type: {type(tensor)}") from exc
    return memory_type.library.to_numpy(tensor)


@dataclass(frozen=True, slots=True)
class DynamicBlendEdgeOverlaps:
    """Pixel overlap extents for one tile's four blendable edges."""

    top: float | None = None
    bottom: float | None = None
    left: float | None = None
    right: float | None = None

    def apply_to_weights(self, y_weight, x_weight, overlap_fraction: float) -> None:
        """Populate 1D edge fade weights using endpoint=False ramps on the weight's array backend."""
        array_module = MemoryType(detect_memory_type(y_weight)).library.module
        if self.top is not None:
            overlap_pixels = int(self.top * overlap_fraction)
            if overlap_pixels > 0:
                y_weight[:overlap_pixels] = array_module.linspace(
                    0, 1, overlap_pixels, endpoint=False
                )
        if self.bottom is not None:
            overlap_pixels = int(self.bottom * overlap_fraction)
            if overlap_pixels > 0:
                y_weight[-overlap_pixels:] = array_module.linspace(
                    1, 0, overlap_pixels, endpoint=False
                )
        if self.left is not None:
            overlap_pixels = int(self.left * overlap_fraction)
            if overlap_pixels > 0:
                x_weight[:overlap_pixels] = array_module.linspace(
                    0, 1, overlap_pixels, endpoint=False
                )
        if self.right is not None:
            overlap_pixels = int(self.right * overlap_fraction)
            if overlap_pixels > 0:
                x_weight[-overlap_pixels:] = array_module.linspace(
                    1, 0, overlap_pixels, endpoint=False
                )


def decode_dynamic_blend_edge_overlaps(
    edge_overlaps: Mapping[str, float],
) -> DynamicBlendEdgeOverlaps:
    """Decode an edge-direction overlap mapping into a typed overlap record."""
    return DynamicBlendEdgeOverlaps(
        top=edge_overlaps.get("top"),
        bottom=edge_overlaps.get("bottom"),
        left=edge_overlaps.get("left"),
        right=edge_overlaps.get("right"),
    )


def max_tile_overlaps(
    num_tiles: int,
    edge_pairs: Iterable[tuple[int, int, str, float]],
) -> list[dict[str, float]]:
    """Collapse pairwise tile edge overlaps into maximum overlap per tile direction."""
    tile_overlaps: list[dict[str, float]] = [{} for _ in range(num_tiles)]
    for tile_i, _tile_j, edge_direction, pixel_overlap in edge_pairs:
        previous = tile_overlaps[tile_i].get(edge_direction)
        tile_overlaps[tile_i][edge_direction] = (
            pixel_overlap if previous is None else max(previous, pixel_overlap)
        )
    return tile_overlaps


class TileBlendMethod(Enum):
    """Weighting strategy used where assembled image tiles overlap."""

    NONE = "none"
    FIXED = "fixed"
    DYNAMIC = "dynamic"

    def build_masks(
        self,
        *,
        build_none: Callable[[], BlendMasksT],
        build_overlaps: Callable[[], list[dict[str, float]]],
        build_fixed: Callable[[list[dict[str, float]]], BlendMasksT],
        build_dynamic: Callable[[list[dict[str, float]]], BlendMasksT],
    ) -> BlendMasksT:
        """Build per-tile blending masks for this overlap weighting strategy."""
        if self is TileBlendMethod.NONE:
            return build_none()
        tile_overlaps = build_overlaps()
        if self is TileBlendMethod.FIXED:
            return build_fixed(tile_overlaps)
        return build_dynamic(tile_overlaps)


@dataclass(frozen=True, slots=True)
class SubpixelTilePlacement:
    """One positive fractional translation on an acquisition-relative canvas.

    Pixels and their blending coverage are resampled together. The extra row or
    column retains the fractional boundary instead of cropping shifted pixels.
    The framework's affine sampler is the only backend-specific behavior hook.
    """

    target_xy: tuple[float, float]
    source_shape_yx: tuple[int, int]

    def __post_init__(self) -> None:
        if any(not isfinite(value) for value in self.target_xy):
            raise ValueError("Tile target coordinates must be finite.")

    @property
    def origin_yx(self) -> tuple[int, int]:
        x, y = self.target_xy
        return floor(y), floor(x)

    @property
    def fractional_yx(self) -> tuple[float, float]:
        x, y = self.target_xy
        iy, ix = self.origin_yx
        return y - iy, x - ix

    @property
    def output_shape_yx(self) -> tuple[int, int]:
        fy, fx = self.fractional_yx
        height, width = self.source_shape_yx
        return height + int(fy > 0), width + int(fx > 0)

    def weighted_samples(self, tile, mask, affine_sampler: Callable) -> tuple:
        """Translate preweighted pixels and coverage using identical coordinates."""
        fy, fx = self.fractional_yx
        if fy == 0 and fx == 0:
            return tile * mask, mask
        array_module = MemoryType(detect_memory_type(tile)).library.module
        identity_matrix = array_module.ones(2, dtype=array_module.float64)
        kwargs = {
            "offset": (-fy, -fx),
            "output_shape": self.output_shape_yx,
            "order": 1,
            "mode": "grid-constant",
            "cval": 0.0,
            "prefilter": False,
        }
        return affine_sampler(tile * mask, identity_matrix, **kwargs), affine_sampler(
            mask, identity_matrix, **kwargs
        )


def overlapping_tile_pairs(
    positions: Any,
    tile_shape: tuple[int, int],
    *,
    xp: Any,
    as_cpu: Callable[[Any], Any] = _identity,
) -> list[tuple[int, int, str, float]]:
    """Find all overlapping tile pairs with edge directions on ``xp``."""
    height, width = tile_shape
    num_tiles = positions.shape[0]
    if num_tiles <= 1:
        return []

    pos_i = positions[:, xp.newaxis, :]
    pos_j = positions[xp.newaxis, :, :]
    xi, yi = pos_i[:, :, 0], pos_i[:, :, 1]
    xj, yj = pos_j[:, :, 0], pos_j[:, :, 1]

    x_overlap = xp.maximum(0, xp.minimum(xi + width, xj + width) - xp.maximum(xi, xj))
    y_overlap = xp.maximum(0, xp.minimum(yi + height, yj + height) - xp.maximum(yi, yj))
    valid_overlap = (
        (x_overlap > 0)
        & (y_overlap > 0)
        & (xp.arange(num_tiles)[:, None] != xp.arange(num_tiles)[None, :])
    )
    pair_i, pair_j = xp.where(valid_overlap)
    if len(pair_i) == 0:
        return []

    pair_x_overlaps = x_overlap[pair_i, pair_j]
    pair_y_overlaps = y_overlap[pair_i, pair_j]
    pos_i_valid = positions[pair_i]
    pos_j_valid = positions[pair_j]
    xi_vals, yi_vals = pos_i_valid[:, 0], pos_i_valid[:, 1]
    xj_vals, yj_vals = pos_j_valid[:, 0], pos_j_valid[:, 1]

    indices_i_cpu = as_cpu(pair_i)
    indices_j_cpu = as_cpu(pair_j)
    x_overlaps_cpu = as_cpu(pair_x_overlaps)
    y_overlaps_cpu = as_cpu(pair_y_overlaps)
    left_cpu = as_cpu(xj_vals < xi_vals)
    right_cpu = as_cpu(xj_vals > xi_vals)
    above_cpu = as_cpu(yj_vals < yi_vals)
    below_cpu = as_cpu(yj_vals > yi_vals)

    edge_pairs: list[tuple[int, int, str, float]] = []
    for idx in range(len(indices_i_cpu)):
        i, j = int(indices_i_cpu[idx]), int(indices_j_cpu[idx])
        x_overlap_val = float(x_overlaps_cpu[idx])
        y_overlap_val = float(y_overlaps_cpu[idx])
        if x_overlap_val > 0:
            if left_cpu[idx]:
                edge_pairs.append((i, j, "left", x_overlap_val))
            elif right_cpu[idx]:
                edge_pairs.append((i, j, "right", x_overlap_val))
        if y_overlap_val > 0:
            if above_cpu[idx]:
                edge_pairs.append((i, j, "top", y_overlap_val))
            elif below_cpu[idx]:
                edge_pairs.append((i, j, "bottom", y_overlap_val))
    return edge_pairs


def _fixed_blend_masks(
    tile_shape: tuple[int, int],
    all_edge_overlaps: list[dict[str, float]],
    *,
    margin_ratio: float,
    xp: Any,
) -> Any:
    """Create batched fixed-margin blend masks using endpoint=False ramps."""
    height, width = tile_shape
    num_tiles = len(all_edge_overlaps)
    margin_y = int(height * margin_ratio)
    margin_x = int(width * margin_ratio)

    y_weights = xp.ones((num_tiles, height), dtype=xp.float32)
    x_weights = xp.ones((num_tiles, width), dtype=xp.float32)
    if margin_y > 0:
        top_grad = xp.linspace(0, 1, margin_y, endpoint=False, dtype=xp.float32)
        bottom_grad = xp.linspace(1, 0, margin_y, endpoint=False, dtype=xp.float32)
    if margin_x > 0:
        left_grad = xp.linspace(0, 1, margin_x, endpoint=False, dtype=xp.float32)
        right_grad = xp.linspace(1, 0, margin_x, endpoint=False, dtype=xp.float32)

    for i, edge_overlaps in enumerate(all_edge_overlaps):
        if "top" in edge_overlaps and margin_y > 0:
            y_weights[i, :margin_y] = top_grad
        if "bottom" in edge_overlaps and margin_y > 0:
            y_weights[i, -margin_y:] = bottom_grad
        if "left" in edge_overlaps and margin_x > 0:
            x_weights[i, :margin_x] = left_grad
        if "right" in edge_overlaps and margin_x > 0:
            x_weights[i, -margin_x:] = right_grad
    return (y_weights[:, :, xp.newaxis] * x_weights[:, xp.newaxis, :]).astype(xp.float32)


def _dynamic_blend_masks(
    tile_shape: tuple[int, int],
    all_edge_overlaps: list[dict[str, float]],
    *,
    overlap_fraction: float,
    xp: Any,
) -> Any:
    """Create batched overlap-proportional blend masks using endpoint=False ramps."""
    height, width = tile_shape
    num_tiles = len(all_edge_overlaps)
    y_weights = xp.ones((num_tiles, height), dtype=xp.float32)
    x_weights = xp.ones((num_tiles, width), dtype=xp.float32)
    for i, edge_overlaps in enumerate(all_edge_overlaps):
        decode_dynamic_blend_edge_overlaps(edge_overlaps).apply_to_weights(
            y_weights[i], x_weights[i], overlap_fraction
        )
    return (y_weights[:, :, xp.newaxis] * x_weights[:, xp.newaxis, :]).astype(xp.float32)


def assemble_tile_stack(
    image_tiles: Any,
    positions: Any,
    *,
    xp: Any,
    affine_sampler: Callable,
    backend_name: str,
    blend_method: TileBlendMethod = TileBlendMethod.FIXED,
    fixed_margin_ratio: float = 0.1,
    overlap_blend_fraction: float = 1.0,
    as_cpu: Callable[[Any], Any] = _identity,
    normalize_positions: Callable[[Any], Any] | None = None,
) -> Any:
    """Assemble overlapping 2D image tiles into one blended canvas on ``xp``."""
    if not isinstance(image_tiles, xp.ndarray) or image_tiles.ndim != 3:
        shape = image_tiles.shape if isinstance(image_tiles, xp.ndarray) else None
        raise TypeError(
            f"image_tiles must be a 3D {backend_name} ndarray of shape (N, H, W); "
            f"got {type(image_tiles).__name__} with shape {shape!r}."
        )
    if image_tiles.shape[0] == 0:
        logger.warning("image_tiles array is empty (0 tiles).")
        return xp.empty((0, 0), dtype=image_tiles.dtype)

    if isinstance(positions, list):
        if not positions:
            raise TypeError("positions must be a list of (x, y) tuples.")
        first_position = positions[0]
        if not isinstance(first_position, tuple) or len(first_position) != 2:
            raise TypeError("positions must be a list of (x, y) tuples.")
        positions_array = xp.array(positions, dtype=xp.float64)
    else:
        converted = (
            normalize_positions(positions)
            if normalize_positions is not None
            else positions
        )
        try:
            ndim = converted.ndim
            shape = converted.shape
        except AttributeError as exc:
            raise TypeError(
                "positions must be an array of shape [N, 2] or list of (x, y) tuples."
            ) from exc
        if ndim != 2 or shape[1] != 2:
            raise TypeError("positions must be an array of shape [N, 2].")
        positions_array = xp.asarray(converted, dtype=xp.float64)

    if not bool(xp.isfinite(positions_array).all()):
        raise ValueError("positions must contain finite XY pixel coordinates.")
    if image_tiles.shape[0] != positions_array.shape[0]:
        raise ValueError(
            f"Mismatch: {image_tiles.shape[0]} tiles vs {positions_array.shape[0]} positions."
        )

    num_tiles, tile_h, tile_w = image_tiles.shape
    tile_shape = (tile_h, tile_w)
    input_dtype = image_tiles.dtype

    min_x = int(xp.floor(xp.min(positions_array[:, 0])))
    min_y = int(xp.floor(xp.min(positions_array[:, 1])))
    max_x = int(xp.ceil(xp.max(positions_array[:, 0]) + tile_w))
    max_y = int(xp.ceil(xp.max(positions_array[:, 1]) + tile_h))
    canvas_width = max_x - min_x
    canvas_height = max_y - min_y
    if canvas_width <= 0 or canvas_height <= 0:
        logger.warning("Invalid canvas size: %dx%d", canvas_height, canvas_width)
        return xp.array([], dtype=xp.uint16)

    composite_accum = xp.zeros((canvas_height, canvas_width), dtype=xp.float32)
    weight_accum = xp.zeros((canvas_height, canvas_width), dtype=xp.float32)

    blend_masks = blend_method.build_masks(
        build_none=lambda: xp.ones((num_tiles, tile_h, tile_w), dtype=xp.float32),
        build_overlaps=lambda: max_tile_overlaps(
            num_tiles,
            overlapping_tile_pairs(positions_array, tile_shape, xp=xp, as_cpu=as_cpu),
        ),
        build_fixed=lambda tile_overlaps: _fixed_blend_masks(
            tile_shape, tile_overlaps, margin_ratio=fixed_margin_ratio, xp=xp
        ),
        build_dynamic=lambda tile_overlaps: _dynamic_blend_masks(
            tile_shape, tile_overlaps, overlap_fraction=overlap_blend_fraction, xp=xp
        ),
    )

    image_tiles_float = image_tiles.astype(xp.float32)
    positions_cpu = as_cpu(positions_array)
    for i in range(num_tiles):
        placement = SubpixelTilePlacement(
            (float(positions_cpu[i, 0]) - min_x, float(positions_cpu[i, 1]) - min_y),
            tile_shape,
        )
        y_start, x_start = placement.origin_yx
        placed_h, placed_w = placement.output_shape_yx
        blended_tile, placed_mask = placement.weighted_samples(
            image_tiles_float[i], blend_masks[i], affine_sampler
        )

        y_end = y_start + placed_h
        x_end = x_start + placed_w
        tile_y_start = 0
        tile_y_end = placed_h
        tile_x_start = 0
        tile_x_end = placed_w

        if y_start < 0:
            tile_y_start = -y_start
            y_start = 0
        if x_start < 0:
            tile_x_start = -x_start
            x_start = 0
        if y_end > canvas_height:
            tile_y_end -= y_end - canvas_height
            y_end = canvas_height
        if x_end > canvas_width:
            tile_x_end -= x_end - canvas_width
            x_end = canvas_width

        if any(
            start >= end
            for start, end in (
                (tile_y_start, tile_y_end),
                (tile_x_start, tile_x_end),
                (y_start, y_end),
                (x_start, x_end),
            )
        ):
            continue

        composite_accum[y_start:y_end, x_start:x_end] += blended_tile[
            tile_y_start:tile_y_end, tile_x_start:tile_x_end
        ]
        weight_accum[y_start:y_end, x_start:x_end] += placed_mask[
            tile_y_start:tile_y_end, tile_x_start:tile_x_end
        ]

    stitched = composite_accum / xp.where(weight_accum > 0, weight_accum, 1)
    if xp.issubdtype(input_dtype, xp.integer):
        dtype_info = xp.iinfo(input_dtype)
        return xp.clip(xp.rint(stitched), dtype_info.min, dtype_info.max).astype(
            input_dtype
        )
    return stitched.astype(input_dtype)
