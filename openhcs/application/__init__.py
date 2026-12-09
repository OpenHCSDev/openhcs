"""OpenHCS as an application of the arraypipe kernel.

The kernel asks the active :class:`~arraypipe.application.Application` for its
user directories, execution transport and child-process import identity;
``openhcs/__init__.py`` activates :class:`OpenHCS` before any kernel module runs.
"""

from __future__ import annotations

from arraypipe.application import Application, InstalledDistribution

from openhcs import __version__

from openhcs.application.knowledge_layout import OPENHCS_KNOWLEDGE_LAYOUT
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
    function_registry_module = "openhcs.processing.func_registry"
    execution_launcher_module = "openhcs.runtime.execution_server_main"
    agent_profile_module = "openhcs.agent.profile"
    knowledge_layout = OPENHCS_KNOWLEDGE_LAYOUT
