"""Mask-handling policy for CellProfiler ImageMath."""

from __future__ import annotations

from dataclasses import dataclass
from typing import TypeAlias

import numpy as np
from arraypipe.payload.runtime_array_values import RuntimeArrayData
from arraypipe.payload.runtime_image_values import (
    ImagePayloadMetadata,
    project_image_mask_to_data_domain,
)

ImageMathMask: TypeAlias = RuntimeArrayData | None


def meaningful_image_math_mask(mask: ImageMathMask) -> ImageMathMask:
    """Return ``None`` when an ImageMath mask excludes no output pixels."""
    if mask is None:
        return None
    mask_array = np.asarray(mask, dtype=bool)
    if bool(np.all(mask_array)):
        return None
    return mask


@dataclass(frozen=True)
class ImageMathMaskPolicy:
    """CellProfiler ImageMath mask projection and output-composition policy."""

    ignore_masks: bool

    def operand_masks(
        self, operands: tuple[RuntimeArrayData, ...]
    ) -> tuple[ImageMathMask, ...]:
        return tuple((operand.mask for operand in operands))

    def output_mask(self, operand_masks: tuple[ImageMathMask, ...]) -> ImageMathMask:
        if self.ignore_masks:
            return None
        if not operand_masks:
            return None
        output_mask = operand_masks[0]
        for mask in operand_masks[1:]:
            output_mask = self.combine_output_masks(output_mask, mask)
        return meaningful_image_math_mask(output_mask)

    @staticmethod
    def combine_output_masks(
        current_mask: ImageMathMask, next_mask: ImageMathMask
    ) -> ImageMathMask:
        if current_mask is None:
            return next_mask
        if next_mask is None:
            return current_mask
        return np.asarray(current_mask, dtype=bool) & np.asarray(next_mask, dtype=bool)

    def apply_output_mask(
        self,
        pixel_data: np.ndarray,
        output_mask: ImageMathMask,
        *,
        metadata: ImagePayloadMetadata,
    ) -> np.ndarray:
        if output_mask is None:
            return pixel_data
        projected_mask = project_image_mask_to_data_domain(
            output_mask,
            pixel_data,
            metadata=metadata,
        )
        if projected_mask is None:
            return pixel_data
        return pixel_data * metadata.mask_domain(pixel_data).broadcast_to_data(
            projected_mask
        )
