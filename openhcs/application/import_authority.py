"""Authoritative Python import provenance for OpenHCS child processes."""

from __future__ import annotations

from dataclasses import dataclass
from typing import ClassVar

from arraypipe.util.import_authority import RuntimeImportAuthority


@dataclass(frozen=True, slots=True)
class OpenHCSRuntimeImportAuthority(RuntimeImportAuthority):
    """OpenHCS package import authority for spawned child processes."""

    package_name: ClassVar[str] = "openhcs"
