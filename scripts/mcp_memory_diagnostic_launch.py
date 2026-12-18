"""Diagnostic client launch projection from the selected checkout root."""

from dataclasses import dataclass
from pathlib import Path

from external.arraypipe.src.arraypipe.mcp.dev_client_wire_models import McpDevServerSpec
from openhcs.application.import_authority import OpenHCSRuntimeImportAuthority
from scripts.mcp_memory_diagnostic import DIAGNOSTIC_MODULE


@dataclass(frozen=True, slots=True)
class DiagnosticServerSpec(McpDevServerSpec):
    """Instrumented server launched from the parent's exact import root."""

    module_name: str = DIAGNOSTIC_MODULE
    data_directory: str = ""

    def process_args(self) -> tuple[str, ...]:
        import_root = OpenHCSRuntimeImportAuthority.current().import_root
        script_root = Path(__file__).resolve().parents[1]
        roots = list(dict.fromkeys((str(import_root), str(script_root))))
        return (
            "-c",
            "import runpy, sys; "
            f"sys.path[:0] = {roots!r}; "
            f"runpy.run_module({self.module_name!r}, run_name='__main__', "
            "alter_sys=True)",
            "--surface",
            self.surface_profile.name,
            "--server",
        )

    def environment(self) -> dict[str, str]:
        return {
            **McpDevServerSpec.environment(self),
            "XDG_DATA_HOME": self.data_directory,
            "XDG_CACHE_HOME": self.data_directory,
            "XDG_CONFIG_HOME": self.data_directory,
        }
