"""OpenHCS as an application of the arraypipe kernel.

The kernel asks the active :class:`~arraypipe.application.Application` for its
user directories, execution transport and child-process import identity;
``openhcs/__init__.py`` activates :class:`OpenHCS` before any kernel module runs.
"""

from __future__ import annotations

from pathlib import Path

from arraypipe.application import Application, InstalledDistribution
from formbridge.core.log_utils import LogFileInfo, LogType

from openhcs import __version__

from openhcs.application.knowledge_layout import OPENHCS_KNOWLEDGE_LAYOUT
from openhcs.application.knowledge_paths import AGENT_PLUGIN_MANIFEST_PATH
from openhcs.application.zmq_config import OPENHCS_ZMQ_CONFIG


class OpenHCS(Application):
    """OpenHCS: XDG directories under ``openhcs``, its ZMQ transport names."""

    name = "openhcs"
    display_name = "OpenHCS"
    version = __version__
    distribution = InstalledDistribution("openhcs")
    zmq_config = OPENHCS_ZMQ_CONFIG
    function_library_package = "openhcs.processing.backends.lib_registry"
    native_function_package = "openhcs.processing.backends"
    execution_launcher_module = "openhcs.runtime.execution_server_main"
    agent_profile_module = "openhcs.agent.profile"
    knowledge_layout = OPENHCS_KNOWLEDGE_LAYOUT
    agent_plugin_manifest_path = AGENT_PLUGIN_MANIFEST_PATH
    extra_log_prefixes = ("napari_detached_",)

    @classmethod
    def classify_extra_log_file(cls, log_path: Path) -> LogFileInfo | None:
        file_name = log_path.name
        if file_name.startswith("napari_detached_port_"):
            port = file_name.removeprefix("napari_detached_port_").removesuffix(".log")
            return LogFileInfo(
                log_path,
                LogType.NAPARI,
                display_name=f"Napari Viewer (port {port})",
            )
        return None
