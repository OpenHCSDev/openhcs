"""CellProfiler executable discovery for benchmark adapters."""

from __future__ import annotations

import os
import shutil
import sys
from collections.abc import Mapping
from dataclasses import dataclass
from enum import StrEnum
from pathlib import Path

from benchmark.contracts.tool_adapter import ToolNotInstalledError

CELLPROFILER_EXECUTABLE_ENV = "CELLPROFILER_EXECUTABLE"
OPENHCS_BENCHMARK_TOOL_ROOTS_ENV = "OPENHCS_BENCHMARK_TOOL_ROOTS"


class CellProfilerExecutableSource(StrEnum):
    """Ordered sources for resolving the native CellProfiler executable."""

    def __new__(
        cls,
        value: str,
        trusts_declared_path: bool,
    ) -> "CellProfilerExecutableSource":
        member = str.__new__(cls, value)
        member._value_ = value
        member.trusts_declared_path = trusts_declared_path
        return member

    CONFIGURED = ("configured", True)
    ENVIRONMENT = ("environment", True)
    PATH = ("path", True)
    CURRENT_PYTHON_ENVIRONMENT = ("current_python_environment", False)
    DECLARED_TOOL_ROOT = ("declared_tool_root", False)
    LOCAL_WORKSPACE_TOOL_ROOT = ("local_workspace_tool_root", False)


@dataclass(frozen=True, slots=True)
class CellProfilerExecutableCandidate:
    """One candidate executable path from a named discovery source."""

    source: CellProfilerExecutableSource
    path: Path

    def discovered_path(self) -> Path | None:
        """Return the path when this candidate is usable without subprocess probing."""
        if self.source.trusts_declared_path:
            return self.path
        if self.path.is_file():
            return self.path
        return None


