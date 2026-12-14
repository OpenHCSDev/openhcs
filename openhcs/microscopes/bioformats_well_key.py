"""Bio-Formats well keys projected onto plate wells."""

from __future__ import annotations

from dataclasses import dataclass

from openhcs.domains.microscopy.geometry import GridIndexFields


@dataclass(frozen=True, slots=True, kw_only=True)
class BioFormatsWellKey(GridIndexFields):
    """One 1-based plate well coordinate projected to its OpenHCS well key."""

    def __post_init__(self) -> None:
        if self.row < 1:
            raise ValueError(f"Well row must be 1-based, got {self.row}.")
        if self.column < 1:
            raise ValueError(f"Well column must be 1-based, got {self.column}.")

    @property
    def row_label(self) -> str:
        letters = []
        current = self.row
        while current:
            current, remainder = divmod(current - 1, 26)
            letters.append(chr(ord("A") + remainder))
        return "".join(reversed(letters))

    @property
    def key(self) -> str:
        return f"{self.row_label}{self.column:02d}"
