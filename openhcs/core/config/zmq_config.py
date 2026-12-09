"""Execution transport configuration parameterized by checkout import authority."""

from __future__ import annotations

import atexit
import hashlib
import os
import shutil
import tempfile
from dataclasses import dataclass
from pathlib import Path
from typing import ClassVar

import zmq
from zmqruntime.config import NonBlankString
from zmqruntime.execution.config import ExecutionTransportConfig

from openhcs.core.util.import_authority import (
    OpenHCSRuntimeImportAuthority,
    RuntimeImportAuthority,
)

SOCKET_ROOT_ENV = "OPENHCS_SOCKET_ROOT"
"""Directory that replaces the socket root for one process tree.

Child processes inherit it, so a test run or a script and every server and
viewer it starts share one namespace that nothing else on the machine sees.
"""


@dataclass(frozen=True, slots=True)
class CheckoutZMQConfig(ExecutionTransportConfig):
    """Execution transport config deriving a checkout-scoped IPC socket root."""

    socket_root_env: ClassVar[str] = SOCKET_ROOT_ENV
    socket_root_dir_name: ClassVar[str] = ".openhcs"
    import_authority: ClassVar[type[RuntimeImportAuthority]] = (
        OpenHCSRuntimeImportAuthority
    )

    @classmethod
    def checkout_socket_root(cls) -> Path:
        """Socket root of this checkout or installation."""
        import_root = cls.import_authority.current().import_root
        digest = hashlib.sha256(str(import_root).encode("utf-8")).hexdigest()[:8]
        return Path.home() / cls.socket_root_dir_name / digest

    @classmethod
    def use_private_socket_root(cls) -> Path:
        """Give this process and its children a socket root of their own."""
        parent = cls.checkout_socket_root()
        parent.mkdir(parents=True, exist_ok=True)
        root = Path(tempfile.mkdtemp(prefix="run-", dir=parent))
        os.environ[cls.socket_root_env] = str(root)
        atexit.register(shutil.rmtree, root, ignore_errors=True)
        return root

    @classmethod
    def require_bindable_address(cls, url: str) -> None:
        """Refuse an IPC address the operating system cannot bind."""
        scheme, _, path = url.partition("://")
        if scheme == "ipc" and len(os.fsencode(path)) > zmq.IPC_PATH_MAX_LEN:
            raise ValueError(
                f"Socket path {path} is {len(os.fsencode(path))} bytes; the limit "
                f"is {zmq.IPC_PATH_MAX_LEN}. Set {cls.socket_root_env} to a shorter "
                "directory (a private server takes its directory from TMPDIR)."
            )

    def socket_root(self) -> Path:
        declared = os.environ.get(self.socket_root_env)
        return Path(declared) if declared else self.checkout_socket_root()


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
