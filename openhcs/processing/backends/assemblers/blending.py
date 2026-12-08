"""Nominal image-tile blending contract shared by assembly backends."""

from collections.abc import Callable, Iterable, Mapping
from dataclasses import dataclass
from enum import Enum
from math import floor, isfinite
from typing import TypeVar

from arraybridge import MemoryType, detect_memory_type

BlendMasksT = TypeVar("BlendMasksT")


@dataclass(frozen=True, slots=True)
class DynamicBlendEdgeOverlaps:
    """Pixel overlap extents for one tile's four blendable edges."""

    top: int | None = None
    bottom: int | None = None
    left: int | None = None
    right: int | None = None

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
    edge_overlaps: Mapping[str, int],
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
    edge_pairs: Iterable[tuple[int, int, str, int]],
) -> list[dict[str, int]]:
    """Collapse pairwise tile edge overlaps into maximum overlap per tile direction."""
    tile_overlaps: list[dict[str, int]] = [{} for _ in range(num_tiles)]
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
        build_overlaps: Callable[[], list[dict[str, int]]],
        build_fixed: Callable[[list[dict[str, int]]], BlendMasksT],
        build_dynamic: Callable[[list[dict[str, int]]], BlendMasksT],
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
