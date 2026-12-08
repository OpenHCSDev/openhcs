"""Lightweight plate file inventory declarations."""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass
from enum import Enum
from typing import Final, Literal, TypeAlias, TypeVar

from openhcs.core.axes.component_filters import ComponentFilters

InventoryResultT = TypeVar("InventoryResultT")


class PlateFileKind(str, Enum):
    """Kind of file exposed by a plate inventory."""

    IMAGE = "image"
    RESULT = "result"

    @property
    def is_image(self) -> bool:
        return self is PlateFileKind.IMAGE

    @property
    def is_result(self) -> bool:
        return self is PlateFileKind.RESULT

    def streamable_image_path(
        self,
        *,
        key: str,
        full_path: str | None,
        is_image_path: Callable[[str], bool],
        require_image_path: Callable[[str], object],
    ) -> str | None:
        """Resolve streamable image address for a record of this kind."""
        if self is PlateFileKind.IMAGE:
            return key
        path = full_path or key
        if is_image_path(path):
            require_image_path(path)
            return path
        return None

    def streamable_roi_path(
        self,
        *,
        key: str,
        full_path: str | None,
        roi_stream_path: Callable[[str | None, str], str | None],
    ) -> str | None:
        """Resolve streamable ROI address for a record of this kind."""
        if self is PlateFileKind.RESULT:
            return roi_stream_path(full_path, key)
        return None

    def result_file_record(
        self,
        *,
        relative_path: str,
        full_path: str,
        file_format: object,
        metadata: object,
        record_cls: type[InventoryResultT],
    ) -> InventoryResultT | None:
        """Build a previewable result-file record when this kind is ``RESULT``."""
        if self is not PlateFileKind.RESULT:
            return None
        return record_cls(
            relative_path=relative_path,
            full_path=full_path,
            file_format=file_format,
            metadata=metadata,
        )

    @staticmethod
    def dispatch_inventory(
        kind: PlateFileKind | None,
        *,
        on_image: Callable[[], InventoryResultT],
        on_result: Callable[[], InventoryResultT],
        on_all: Callable[[], InventoryResultT],
    ) -> InventoryResultT:
        """Dispatch inventory collection on an optional kind selection."""
        if kind is PlateFileKind.IMAGE:
            return on_image()
        if kind is PlateFileKind.RESULT:
            return on_result()
        return on_all()


ALL_PLATE_FILE_KINDS: Final[Literal["all"]] = "all"
PlateFileKindSelection: TypeAlias = PlateFileKind | Literal["all"]


@dataclass(frozen=True, kw_only=True)
class PlateFileQueryPaginationFields:
    """Shared substring filter and pagination bounds for plate file queries."""

    path_contains: str | None = None
    offset: int = 0
    limit: int = 50


@dataclass(frozen=True, slots=True)
class PlateFileInventoryQuery(PlateFileQueryPaginationFields):
    """Bounded filter over unified plate file records."""

    kinds: tuple[PlateFileKind, ...] = ()
    component_filters: ComponentFilters = ComponentFilters()

    @staticmethod
    def kinds_for(
        kind: PlateFileKind | None,
    ) -> tuple[PlateFileKind, ...]:
        return () if kind is None else (kind,)

    @classmethod
    def kind_choices(cls) -> tuple[str, ...]:
        return (ALL_PLATE_FILE_KINDS, *(kind.value for kind in PlateFileKind))

    @classmethod
    def kind_from_value(
        cls,
        value: PlateFileKindSelection,
    ) -> PlateFileKind | None:
        if value == ALL_PLATE_FILE_KINDS:
            return None
        try:
            return PlateFileKind(value)
        except ValueError as exc:
            choices = ", ".join(repr(choice) for choice in cls.kind_choices())
            raise ValueError(
                f"Plate file kind must be one of: {choices}; received {value!r}."
            ) from exc

    @staticmethod
    def kind_value(kind: PlateFileKind | None) -> str:
        """Return the public query value for one normalized kind selection."""
        return ALL_PLATE_FILE_KINDS if kind is None else kind.value

    def normalized(self) -> PlateFileInventoryQuery:
        return PlateFileInventoryQuery(
            kinds=self.kinds,
            path_contains=self.path_contains,
            component_filters=self.component_filters,
            offset=max(0, int(self.offset)),
            limit=max(0, int(self.limit)),
        )

    def matches_paths(self, paths) -> bool:
        """Whether any candidate path matches this query's substring filter."""
        if not self.path_contains:
            return True
        needle = self.path_contains.lower()
        haystack = " ".join(path.lower() for path in paths if path is not None)
        return needle in haystack
