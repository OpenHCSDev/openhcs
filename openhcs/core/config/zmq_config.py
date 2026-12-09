"""OpenHCS ZMQ execution transport configuration built on ArrayPipe's CheckoutZMQConfig."""

from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path
from typing import ClassVar

from arraypipe.config.zmq_config import CheckoutZMQConfig
from arraypipe.util.import_authority import RuntimeImportAuthority
from zmqruntime.config import NonBlankString

from openhcs.core.util.import_authority import OpenHCSRuntimeImportAuthority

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


def checkout_socket_root() -> Path:
    """Socket root of this OpenHCS checkout or installation."""
    return OpenHCSZMQConfig.checkout_socket_root()


def use_private_socket_root() -> Path:
    """Give this process and its children a socket root of their own."""
    return OpenHCSZMQConfig.use_private_socket_root()


def require_bindable_address(url: str) -> None:
    """Refuse an IPC address the operating system cannot bind."""
    OpenHCSZMQConfig.require_bindable_address(url)


OPENHCS_ZMQ_CONFIG = OpenHCSZMQConfig()
