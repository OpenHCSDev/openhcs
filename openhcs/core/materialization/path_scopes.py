"""Nominal relative-path scopes for materialized artifacts."""

from __future__ import annotations

from abc import ABC, abstractmethod
from dataclasses import dataclass
from pathlib import PurePosixPath

from openhcs._presence import OptionalPresence
from openhcs.core.source.open_hcs_plane_address import OpenHCSPlaneAddress


class MaterializationRelativePathScope(ABC):
    """Scope a writer-declared relative path to its runtime execution."""

    @abstractmethod
    def scoped_path(
        self,
        relative_path: PurePosixPath,
        context: object | None,
    ) -> PurePosixPath:
        """Return the relative path owned by one runtime execution context."""


@dataclass(frozen=True, slots=True)
class SharedMaterializationRelativePathScope(MaterializationRelativePathScope):
    """Keep a relative output path shared across execution axes."""

    def scoped_path(
        self,
        relative_path: PurePosixPath,
        context: object | None,
    ) -> PurePosixPath:
        del context
        return relative_path


@dataclass(frozen=True, slots=True)
class ExecutionAxisMaterializationRelativePathScope(MaterializationRelativePathScope):
    """Isolate relative outputs when one execution contains multiple axes."""

    def scoped_path(
        self,
        relative_path: PurePosixPath,
        context: object | None,
    ) -> PurePosixPath:
        for present_context in OptionalPresence.from_optional(context):
            if present_context.execution_axis_count() <= 1:
                return relative_path
            axis_token = OpenHCSPlaneAddress.component_token(
                present_context.require_axis_id()
            )
            return PurePosixPath(axis_token) / relative_path
        return relative_path
