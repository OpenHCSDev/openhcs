from __future__ import annotations

from dataclasses import dataclass
from typing import Annotated

from python_introspect import EnvironmentVariable
from zmqruntime.config import NonBlankString, PositiveInteger, SocketPort, TransportMode

from formbridge.bridge.dto import UiBridgeConnectionFields


@dataclass(frozen=True, slots=True)
class UiBridgeEnvironment(UiBridgeConnectionFields):
    """The environment variables that override a UI bridge client's connection."""

    host: Annotated[
        NonBlankString | None,
        EnvironmentVariable("OPENHCS_UI_BRIDGE_HOST"),
    ] = None
    port: Annotated[
        SocketPort | None,
        EnvironmentVariable("OPENHCS_UI_BRIDGE_PORT"),
    ] = None
    transport_mode: Annotated[
        TransportMode | None,
        EnvironmentVariable("OPENHCS_UI_BRIDGE_TRANSPORT_MODE"),
    ] = None
    timeout_ms: Annotated[
        PositiveInteger | None,
        EnvironmentVariable("OPENHCS_UI_BRIDGE_TIMEOUT_MS"),
    ] = None
    auth_token: Annotated[
        NonBlankString | None,
        EnvironmentVariable("OPENHCS_UI_BRIDGE_AUTH_TOKEN"),
    ] = None
