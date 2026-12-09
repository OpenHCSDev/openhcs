"""OpenHCS as an application of the arraypipe kernel.

The kernel asks the active :class:`~arraypipe.application.Application` for its
user directories, execution transport and child-process import identity;
``openhcs/__init__.py`` activates :class:`OpenHCS` before any kernel module runs.
"""

from __future__ import annotations

from arraypipe.application import Application

from openhcs.application.zmq_config import OPENHCS_ZMQ_CONFIG


class OpenHCS(Application):
    """OpenHCS: XDG directories under ``openhcs``, its ZMQ transport names."""

    name = "openhcs"
    zmq_config = OPENHCS_ZMQ_CONFIG
