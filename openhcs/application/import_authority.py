"""Authoritative Python import provenance for OpenHCS child processes."""

from __future__ import annotations

from dataclasses import dataclass
from typing import ClassVar

from arraypipe.util.import_authority import (
    ImportRootEndpoint as _ArrayPipeImportRootEndpoint,
    RuntimeImportAuthority,
)


@dataclass(frozen=True, slots=True)
class OpenHCSRuntimeImportAuthority(RuntimeImportAuthority):
    """OpenHCS package import authority for spawned child processes."""

    package_name: ClassVar[str] = "openhcs"


class ImportRootEndpoint(_ArrayPipeImportRootEndpoint):
    """A ZMQ client or server whose code root is OpenHCS's import root."""

    authority_cls: ClassVar[type[RuntimeImportAuthority]] = (
        OpenHCSRuntimeImportAuthority
    )
