"""Nominal relative-path scopes for materialized artifacts."""

from __future__ import annotations

from abc import ABC, abstractmethod
from dataclasses import dataclass
from pathlib import PurePosixPath

from openhcs.core.source.open_hcs_plane_address import OpenHCSPlaneAddress


class ContextPresence3(ABC):
    """Presence family for context in ExecutionAxisMaterializationRelativePathScope.scoped_path."""

    @abstractmethod
    def for_context_scoped_path(self, relative_path: PurePosixPath) -> PurePosixPath:
        """Apply context presence in ExecutionAxisMaterializationRelativePathScope.scoped_path."""
        ...

    @classmethod
    def from_optional(cls, value: ExecutingContext | None) -> ContextPresence3:
        return AbsentContextPresence3() if value is None else HeldContextPresence3(value)


@dataclass(frozen=True)
class AbsentContextPresence3(ContextPresence3):
    """Absent `ContextPresence3` carrying no value."""

    def for_context_scoped_path(self, relative_path: PurePosixPath) -> PurePosixPath:
        return relative_path


@dataclass(frozen=True)
class HeldContextPresence3(ContextPresence3):
    """Held `ContextPresence3` carrying its present value."""

    value: ExecutingContext

    def for_context_scoped_path(self, relative_path: PurePosixPath) -> PurePosixPath:
        if self.value.execution_axis_count() <= 1:
            return relative_path
        axis_token = OpenHCSPlaneAddress.component_token(self.value.require_axis_id())
        return PurePosixPath(axis_token) / relative_path


class MaterializationRelativePathScope(ABC):
    """Scope a writer-declared relative path to its runtime execution."""

    @abstractmethod
    def scoped_path(
        self,
        relative_path: PurePosixPath,
        context: ContextPresence3,
    ) -> PurePosixPath:
        """Return the relative path owned by one runtime execution context."""


@dataclass(frozen=True, slots=True)
class SharedMaterializationRelativePathScope(MaterializationRelativePathScope):
    """Keep a relative output path shared across execution axes."""

    def scoped_path(
        self,
        relative_path: PurePosixPath,
        context: ContextPresence3,
    ) -> PurePosixPath:
        del context
        return relative_path


@dataclass(frozen=True, slots=True)
class ExecutionAxisMaterializationRelativePathScope(MaterializationRelativePathScope):
    """Isolate relative outputs when one execution contains multiple axes."""

    def scoped_path(
        self,
        relative_path: PurePosixPath,
        context: ContextPresence3,
    ) -> PurePosixPath:
        return context.for_context_scoped_path(relative_path)
