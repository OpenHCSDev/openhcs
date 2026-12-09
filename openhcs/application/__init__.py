"""OpenHCS as an application of the arraypipe kernel.

The kernel asks the active :class:`~arraypipe.application.Application` for its
user directories, execution transport and child-process import identity;
``openhcs/__init__.py`` activates :class:`OpenHCS` before any kernel module runs.
"""

from __future__ import annotations

from arraypipe.application import Application

from openhcs import __version__

from openhcs.application.zmq_config import OPENHCS_ZMQ_CONFIG


class OpenHCS(Application):
    """OpenHCS: XDG directories under ``openhcs``, its ZMQ transport names."""

    name = "openhcs"
    version = __version__
    zmq_config = OPENHCS_ZMQ_CONFIG
    function_library_package = "openhcs.processing.backends.lib_registry"
    function_registry_module = "openhcs.processing.func_registry"
    execution_launcher_module = "openhcs.runtime.zmq.zmq_execution_server_launcher"
