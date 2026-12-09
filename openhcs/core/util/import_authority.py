"""Authoritative Python import provenance for child processes."""

from __future__ import annotations

import importlib.util
from dataclasses import dataclass
from pathlib import Path
from typing import ClassVar, Self


@dataclass(frozen=True, slots=True)
class RuntimeImportAuthority:
    """Own the exact import root inherited by child processes of one package.

    The root is derived from the already-loaded target package rather than
    from a working directory or environment search path. Child interpreters
    therefore import the same checkout or installation as their parent even
    when a runtime-specific working directory is required.
    """

    import_root: Path

    package_name: ClassVar[str] = "openhcs"

    def __post_init__(self) -> None:
        resolved_root = self.import_root.resolve(strict=False)
        package_init = resolved_root / self.package_name / "__init__.py"
        if not package_init.is_file():
            raise RuntimeError(
                f"Runtime import root does not contain package {self.package_name!r}: "
                f"{resolved_root}"
            )
        object.__setattr__(self, "import_root", resolved_root)

    @classmethod
    def current(cls) -> Self:
        """Derive the import root from the loaded target package spec."""

        spec = importlib.util.find_spec(cls.package_name)
        if spec is None or spec.origin is None:
            raise RuntimeError(
                f"Cannot resolve loaded package origin for {cls.package_name!r}."
            )
        package_root = Path(spec.origin).resolve().parent
        return cls(package_root.parent)

    def module_bootstrap_code(self, module_name: str) -> str:
        """Return code that runs one owned package module from this exact root."""

        if module_name != self.package_name and not module_name.startswith(
            f"{self.package_name}."
        ):
            raise RuntimeError(
                f"Runtime import authority only launches {self.package_name!r} "
                f"modules, got {module_name!r}."
            )
        return (
            "import runpy, sys; "
            f"sys.path.insert(0, {str(self.import_root)!r}); "
            f"runpy.run_module({module_name!r}, run_name='__main__', alter_sys=True)"
        )

    def module_process_arguments(self, module_name: str) -> tuple[str, str]:
        """Project one module launch to interpreter arguments."""

        return "-c", self.module_bootstrap_code(module_name)


@dataclass(frozen=True, slots=True)
class OpenHCSRuntimeImportAuthority(RuntimeImportAuthority):
    """OpenHCS package import authority for spawned child processes."""

    package_name: ClassVar[str] = "openhcs"


class ImportRootEndpoint:
    """A ZMQ client or server whose code root is the active package import root.

    Both sides of an execution endpoint inherit this, so the root a server
    reports and the root a client expects are one declaration: the root every
    child process is launched from.
    """

    import_authority: ClassVar[type[RuntimeImportAuthority]] = (
        OpenHCSRuntimeImportAuthority
    )

    @classmethod
    def code_root(cls) -> str:
        return str(cls.import_authority.current().import_root)
