"""OpenHCS ZMQ execution transport configuration built on ArrayPipe's CheckoutZMQConfig."""

from __future__ import annotations

from dataclasses import dataclass
from typing import ClassVar

from arraypipe.config.zmq_config import CheckoutZMQConfig
from arraypipe.util.import_authority import RuntimeImportAuthority
from zmqruntime.config import NonBlankString

from openhcs.application.import_authority import OpenHCSRuntimeImportAuthority

SOCKET_ROOT_ENV = "OPENHCS_SOCKET_ROOT"
"""Directory that replaces the socket root for one process tree.

Child processes inherit it, so a test run or a script and every server and
viewer it starts share one namespace that nothing else on the machine sees.
"""


@dataclass(frozen=True, slots=True)
class OpenHCSZMQConfig(CheckoutZMQConfig):
    """zmqruntime's execution transport under OpenHCS's application names."""

    ipc_socket_prefix: NonBlankString = "openhcs-zmq"
    """OpenHCS namespace prefix for generated IPC data and control sockets."""

    app_name: NonBlankString = "openhcs"
    """OpenHCS application namespace used in transport identities and runtime paths."""

    socket_root_env: ClassVar[str] = SOCKET_ROOT_ENV
    socket_root_dir_name: ClassVar[str] = ".openhcs"
    import_authority: ClassVar[type[RuntimeImportAuthority]] = (
        OpenHCSRuntimeImportAuthority
    )


OPENHCS_ZMQ_CONFIG = OpenHCSZMQConfig()
