"""Morphology footprint offset tables and shrink pattern algebra."""

from __future__ import annotations

from dataclasses import dataclass

import numpy as np
from scipy.ndimage import maximum_filter1d
from scipy.ndimage import minimum_filter1d


@dataclass(frozen=True, slots=True)
class BinaryShrinkPattern:
    """One 3x3 bit-pattern in the binary shrink lookup-table algebra."""

    index: int

    @property
    def has_center(self) -> bool:
        return bool(self.index & 16)

    def without_center(self) -> BinaryShrinkPattern:
        return BinaryShrinkPattern(self.index & ~16)

    def pattern(self) -> np.ndarray:
        pattern = np.zeros((3, 3), dtype=bool)
        bit = 1
        for row in range(3):
            for col in range(3):
                pattern[row, col] = bool(self.index & bit)
                bit <<= 1
        return pattern

    def component_count(self) -> int:
        pattern = self.pattern()
        visited = np.zeros((3, 3), dtype=bool)
        components = 0
        for row in range(3):
            for col in range(3):
                if not pattern[row, col] or visited[row, col]:
                    continue
                components += 1
                stack: list[tuple[int, int]] = [(row, col)]
                visited[row, col] = True
                while stack:
                    current_row, current_col = stack.pop()
                    for delta_row, delta_col in ((-1, 0), (1, 0), (0, -1), (0, 1)):
                        next_row = current_row + delta_row
                        next_col = current_col + delta_col
                        if not (0 <= next_row < 3 and 0 <= next_col < 3):
                            continue
                        if (
                            visited[next_row, next_col]
                            or not pattern[next_row, next_col]
                        ):
                            continue
                        visited[next_row, next_col] = True
                        stack.append((next_row, next_col))
        return components

    @classmethod
    def from_pattern(cls, pattern: np.ndarray) -> BinaryShrinkPattern:
        index = 0
        bit = 1
        for row in range(3):
            for col in range(3):
                if pattern[row, col]:
                    index += bit
                bit <<= 1
        return cls(index)

    @staticmethod
    def make_table(value: bool, pattern: np.ndarray, care: np.ndarray) -> np.ndarray:
        table = np.empty(512, dtype=np.bool_)
        for index in range(512):
            matches = True
            bit = 1
            for row in range(3):
                for col in range(3):
                    if care[row, col] and bool(index & bit) != bool(pattern[row, col]):
                        matches = False
                        break
                    bit <<= 1
                if not matches:
                    break
            table[index] = value if matches else not value
        return table


@dataclass(frozen=True)
class FootprintOffsetDimensionPolicy:
    """Allowed footprint dimensionality and failure message for offset tables."""

    supported_dimensions: tuple[int, ...]
    message: str

    def validate(self, footprint: np.ndarray) -> None:
        if footprint.ndim not in self.supported_dimensions:
            raise NotImplementedError(self.message)


FOOTPRINT_OFFSET_2D_POLICY = FootprintOffsetDimensionPolicy(
    supported_dimensions=(2,),
    message="CellProfiler-compatible morphology currently supports 2-D footprints.",
)


FOOTPRINT_OFFSET_2D_OR_3D_POLICY = FootprintOffsetDimensionPolicy(
    supported_dimensions=(2, 3),
    message="CellProfiler-compatible morphology currently supports 2-D and 3-D footprints.",
)


@dataclass(frozen=True)
class FootprintOffsetTable:
    """Centered footprint geometry for native and Numba morphology kernels."""

    offsets: np.ndarray

    @classmethod
    def from_footprint(
        cls, footprint: np.ndarray, *, dimension_policy: FootprintOffsetDimensionPolicy
    ) -> FootprintOffsetTable:
        footprint_array = np.asarray(footprint, dtype=bool)
        dimension_policy.validate(footprint_array)
        center = np.asarray(footprint_array.shape, dtype=np.int64) // 2
        coords = np.argwhere(footprint_array).astype(np.int64)
        return cls(np.ascontiguousarray(coords - center))

    @property
    def y_offsets(self) -> np.ndarray:
        return self.offsets[:, 0]

    @property
    def x_offsets(self) -> np.ndarray:
        return self.offsets[:, 1]

    def horizontal_spans(self) -> tuple[tuple[int, int, int], ...]:
        """Group adjacent offsets into exact inclusive horizontal intervals."""
        spans: list[tuple[int, int, int]] = []
        for y, x in self.offsets:
            y, x = int(y), int(x)
            if spans and spans[-1][0] == y and spans[-1][2] + 1 == x:
                row, first, _ = spans[-1]
                spans[-1] = (row, first, x)
            else:
                spans.append((y, x, x))
        return tuple(spans)

    def grayscale_extremum(
        self, image: np.ndarray, *, maximum: bool
    ) -> np.ndarray:
        """Reduce the exact union of spans, sharing each horizontal window."""

        spans = self.horizontal_spans()
        left = max(0, -min(first for _, first, _ in spans))
        right = max(0, max(last for _, _, last in spans))
        padding = [(0, 0)] * image.ndim
        padding[-1] = (left, right)
        # All selected windows lie within this native half-sample reflected
        # extension, including interval centers outside the original image.
        padded = np.pad(image, padding, mode="symmetric")
        filter_operation = maximum_filter1d if maximum else minimum_filter1d
        lengths = sorted({last - first + 1 for _, first, last in spans})
        horizontal = np.empty_like(padded)
        height, width = image.shape[-2:]
        combine = np.maximum if maximum else np.minimum
        output = None
        for length in lengths:
            filter_operation(
                padded, size=length, axis=-1, mode="reflect", output=horizontal
            )
            for row_offset, first, last in spans:
                if last - first + 1 != length:
                    continue
                rows = (np.arange(height) + row_offset) % (2 * height)
                rows = np.where(rows < height, rows, 2 * height - rows - 1)
                center = left + first + length // 2
                values = np.take(
                    horizontal[..., center : center + width], rows, axis=-2
                )
                if output is None:
                    output = values
                else:
                    combine(output, values, out=output)
        return output
