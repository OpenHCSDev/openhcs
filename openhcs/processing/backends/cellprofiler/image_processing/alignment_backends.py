from __future__ import annotations

from abc import abstractmethod
from dataclasses import dataclass

import numpy as np
from arraypipe.payload.runtime_image_values import (
    ImagePayloadMetadata,
    MaskedImagePayload,
)
from metaclass_registry import AutoRegisterMeta
from scipy.fftpack import fft2, ifft2

from openhcs.processing.backends.cellprofiler.image_processing.alignment_mutual_information_offset import (
    mutual_information_offset_numba,
    mutual_information_offset_unmasked_numba,
)
from openhcs.processing.backends.cellprofiler.shared._backend import (
    CellProfilerBackendStrategyMixin,
    NumbaNumpyDefaultBackend,
)
from openhcs.processing.backends.cellprofiler.shared.field_mixins import (
    ImageOptionalMaskFieldsMixin,
)


class AlignmentBackendStrategy(
    CellProfilerBackendStrategyMixin,
    metaclass=AutoRegisterMeta,
):
    """Alignment operations keyed by OpenHCS memory type/provider."""


    @abstractmethod
    def mutual_information_offset(
        self,
        reference_pixels: np.ndarray,
        moving_pixels: np.ndarray,
        reference_mask: np.ndarray,
        moving_mask: np.ndarray,
    ) -> tuple[int, int]:
        """Return column/row offset maximizing mutual information."""


class NumbaNumpyAlignmentBackendStrategy(NumbaNumpyDefaultBackend, AlignmentBackendStrategy):
    """Numba-accelerated NumPy alignment primitives."""
    def prepare_backend(self) -> None:
        pixels = np.arange(16, dtype=np.float64).reshape((4, 4))
        mask = np.ones(pixels.shape, dtype=np.bool_)
        self.mutual_information_offset(pixels, pixels, mask, mask)
        partial_mask = mask.copy()
        partial_mask[0, 0] = False
        self.mutual_information_offset(pixels, pixels, partial_mask, mask)

    def mutual_information_offset(
        self,
        reference_pixels: np.ndarray,
        moving_pixels: np.ndarray,
        reference_mask: np.ndarray,
        moving_mask: np.ndarray,
    ) -> tuple[int, int]:
        max_shape = np.maximum(reference_pixels.shape, moving_pixels.shape)
        reshaped_reference_pixels = _reshape_image(reference_pixels, max_shape)
        reshaped_moving_pixels = _reshape_image(moving_pixels, max_shape)
        reshaped_reference_mask = _reshape_image(reference_mask, max_shape)
        reshaped_moving_mask = _reshape_image(moving_mask, max_shape)
        if bool(np.all(reshaped_reference_mask)) and bool(np.all(reshaped_moving_mask)):
            return mutual_information_offset_unmasked_numba(
                np.asarray(reshaped_reference_pixels, dtype=np.float64),
                np.asarray(reshaped_moving_pixels, dtype=np.float64),
            )
        return mutual_information_offset_numba(
            np.asarray(reshaped_reference_pixels, dtype=np.float64),
            np.asarray(reshaped_moving_pixels, dtype=np.float64),
            np.asarray(reshaped_reference_mask, dtype=np.bool_),
            np.asarray(reshaped_moving_mask, dtype=np.bool_),
        )


@dataclass(frozen=True)
class AlignOutputRequest(ImageOptionalMaskFieldsMixin):
    """Nominal request for applying one Align output geometry."""

    metadata: ImagePayloadMetadata
    offset: tuple[int, int]
    shape: tuple[int, int]

    @classmethod
    def payload_for(
        cls,
        *,
        image: np.ndarray,
        mask: np.ndarray | None,
        metadata: ImagePayloadMetadata,
        offset: tuple[int, int],
        shape: tuple[int, int],
    ) -> np.ndarray | MaskedImagePayload:
        return cls(
            image=image,
            mask=mask,
            metadata=metadata,
            offset=offset,
            shape=shape,
        ).aligned_payload()

    def aligned_payload(self) -> np.ndarray | MaskedImagePayload:
        output_shape = tuple(self.shape) + tuple(np.asarray(self.image).shape[2:])
        output = np.zeros(output_shape, dtype=np.asarray(self.image).dtype)
        source_view, output_view = offset_slice(
            np.asarray(self.image), output, *self.offset
        )
        output_view[...] = source_view
        source_mask = (
            np.ones(np.asarray(self.image).shape[:2], dtype=bool)
            if self.mask is None
            else np.asarray(self.mask, dtype=bool)
        )
        output_mask = np.zeros(tuple(self.shape), dtype=bool)
        source_mask_view, output_mask_view = offset_slice(
            source_mask, output_mask, *self.offset
        )
        output_mask_view[...] = source_mask_view
        return self.metadata.payload_with(
            output, None if np.all(output_mask) else output_mask
        )


def cross_correlation_offset(
    reference_pixels: np.ndarray, moving_pixels: np.ndarray
) -> tuple[int, int]:
    shape = np.maximum(reference_pixels.shape, moving_pixels.shape)
    fft_shape = shape * 2
    row_grid, column_grid = np.mgrid[-shape[0] : shape[0], -shape[1] : shape[1]]
    overlap_count = np.abs(row_grid * column_grid).astype(float)
    overlap_count[overlap_count < 1] = 1
    reference_pixels = reference_pixels - np.mean(reference_pixels)
    moving_pixels = moving_pixels - np.mean(moving_pixels)
    reference_fft = fft2(reference_pixels, fft_shape.tolist())
    moving_fft = fft2(moving_pixels, fft_shape.tolist())
    correlation = ifft2(reference_fft * moving_fft.conj()).real
    ref_rows, ref_columns = reference_pixels.shape
    ref_sum = np.zeros(fft_shape)
    ref_sum[:ref_rows, :ref_columns] = cumsum_quadrant(
        reference_pixels, row_forwards=False, column_forwards=False
    )
    ref_sum[:ref_rows, -ref_columns:] = cumsum_quadrant(
        reference_pixels, row_forwards=False, column_forwards=True
    )
    ref_sum[-ref_rows:, :ref_columns] = cumsum_quadrant(
        reference_pixels, row_forwards=True, column_forwards=False
    )
    ref_sum[-ref_rows:, -ref_columns:] = cumsum_quadrant(
        reference_pixels, row_forwards=True, column_forwards=True
    )
    ref_mean = ref_sum / overlap_count
    moving_rows, moving_columns = moving_pixels.shape
    moving_sum = np.zeros(fft_shape)
    moving_sum[:moving_rows, :moving_columns] = cumsum_quadrant(
        moving_pixels, row_forwards=False, column_forwards=False
    )
    moving_sum[:moving_rows, -moving_columns:] = cumsum_quadrant(
        moving_pixels, row_forwards=False, column_forwards=True
    )
    moving_sum[-moving_rows:, :moving_columns] = cumsum_quadrant(
        moving_pixels, row_forwards=True, column_forwards=False
    )
    moving_sum[-moving_rows:, -moving_columns:] = cumsum_quadrant(
        moving_pixels, row_forwards=True, column_forwards=True
    )
    moving_mean = np.fliplr(np.flipud(moving_sum)) / overlap_count
    ref_sd = np.sum(reference_pixels**2) - ref_mean**2 * np.prod(shape)
    moving_sd = np.sum(moving_pixels**2) - moving_mean**2 * np.prod(shape)
    sd = np.sqrt(np.maximum(ref_sd * moving_sd, 0))
    normalized = np.divide(
        correlation, sd, out=np.zeros_like(correlation), where=sd != 0
    )
    normalized[(overlap_count < np.prod(shape) / 2) & (sd < np.mean(sd) / 100)] = 0
    row_offset, column_offset = np.unravel_index(np.argmax(normalized), fft_shape)
    if row_offset > reference_pixels.shape[0]:
        row_offset -= int(fft_shape[0])
    if column_offset > reference_pixels.shape[1]:
        column_offset -= int(fft_shape[1])
    return (int(column_offset), int(row_offset))


def cumsum_quadrant(
    values: np.ndarray, *, row_forwards: bool, column_forwards: bool
) -> np.ndarray:
    if row_forwards:
        values = values.cumsum(0)
    else:
        values = np.flipud(np.flipud(values).cumsum(0))
    if column_forwards:
        return values.cumsum(1)
    return np.fliplr(np.fliplr(values).cumsum(1))


def offset_slice(
    source: np.ndarray, target: np.ndarray, row_offset: int, column_offset: int
) -> tuple[np.ndarray, np.ndarray]:
    if row_offset < 0:
        height = min(source.shape[0] + row_offset, target.shape[0])
        source_row_start = -row_offset
        target_row_start = 0
    else:
        height = min(source.shape[0], target.shape[0] - row_offset)
        source_row_start = 0
        target_row_start = row_offset
    if column_offset < 0:
        width = min(source.shape[1] + column_offset, target.shape[1])
        source_column_start = -column_offset
        target_column_start = 0
    else:
        width = min(source.shape[1], target.shape[1] - column_offset)
        source_column_start = 0
        target_column_start = column_offset
    if height <= 0 or width <= 0:
        empty = (slice(0, 0), slice(0, 0))
        return (source[empty], target[empty])
    source_slices = (
        slice(source_row_start, source_row_start + height),
        slice(source_column_start, source_column_start + width),
        *(slice(None),) * max(0, source.ndim - 2),
    )
    target_slices = (
        slice(target_row_start, target_row_start + height),
        slice(target_column_start, target_column_start + width),
        *(slice(None),) * max(0, target.ndim - 2),
    )
    return (source[source_slices], target[target_slices])


def _reshape_image(source: np.ndarray, new_shape: tuple[int, int]) -> np.ndarray:
    if tuple(source.shape) == tuple(new_shape):
        return source
    result = np.zeros(new_shape, source.dtype)
    result[: source.shape[0], : source.shape[1]] = source
    return result
