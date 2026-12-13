"""OpenHCS-specific PyQt GUI configuration declarations."""

from __future__ import annotations

import logging
from dataclasses import dataclass, field
from pathlib import Path
from typing import Annotated

from arraypipe.agent.ui_bridge_environment import UIConfigCacheEnvironment
from arraypipe.config.config_cache import ConfigCacheSpec
from arraypipe.qt.config import (
    BaseShortcutConfig,
    BaseUIConfig,
    load_cached_ui_config_sync_for,
    load_cached_ui_execution_endpoint_sync_for,
    save_ui_config_sync_for,
    ui_config_cache_spec_for,
)
from arraypipe.util.stated_types import require_stated_field_types
from formbridge.bridge.server import UiBridgeServerConfig
from pyqt_reactive.qt_types import QtKeySequenceText
from python_introspect import EnvironmentVariable
from zmqruntime.config import NonBlankString, SocketPort, TransportMode
from zmqruntime.transport import get_default_transport_mode

from openhcs.agent.ui_bridge_application import OpenHCSUiBridgeApplication
from openhcs.application.zmq_config import OpenHCSZMQConfig

logger = logging.getLogger(__name__)

__all__ = ["UIConfigCacheEnvironment"]


@dataclass(frozen=True)
class ShortcutConfig(BaseShortcutConfig):
    """OpenHCS application-wide key sequences extending ArrayPipe defaults."""

    show_plate_manager: QtKeySequenceText = "Ctrl+P"
    """Show the Plate Manager."""

    show_image_browser: QtKeySequenceText = "Ctrl+I"
    """Show the Image Browser."""

    show_synthetic_plate_generator: QtKeySequenceText = "Ctrl+Shift+G"
    """Show the synthetic plate generator."""


@dataclass(frozen=True, slots=True)
class AgentUiBridgeConfig(UiBridgeServerConfig):
    """Publish an authenticated local endpoint for inspecting the live PyQt UI."""

    host: Annotated[
        NonBlankString,
        EnvironmentVariable("OPENHCS_UI_BRIDGE_HOST"),
    ] = "127.0.0.1"
    """Network interface or host published to UI bridge clients in TCP mode."""

    port: Annotated[
        SocketPort | None,
        EnvironmentVariable("OPENHCS_UI_BRIDGE_PORT"),
    ] = 7888
    """UI bridge data endpoint port."""

    transport_mode: Annotated[
        TransportMode | None,
        EnvironmentVariable("OPENHCS_UI_BRIDGE_TRANSPORT_MODE"),
    ] = field(default_factory=get_default_transport_mode)
    """Transport for authenticated UI bridge requests and browser control."""

    enabled: Annotated[
        bool,
        EnvironmentVariable("OPENHCS_ENABLE_UI_BRIDGE"),
    ] = True
    """Start the authenticated UI bridge and publish its descriptor with the GUI."""

    descriptor_directory_path: Annotated[
        Path | None,
        EnvironmentVariable(
            OpenHCSUiBridgeApplication.descriptor_directory_variable,
            clear_on_empty=True,
        ),
    ] = None
    """Directory for generated bridge descriptor files."""

    descriptor_file_path: Annotated[
        Path | None,
        EnvironmentVariable(
            OpenHCSUiBridgeApplication.descriptor_file_variable,
            clear_on_empty=True,
        ),
    ] = None
    """Exact path for the live bridge descriptor."""


@dataclass(frozen=True)
class UIConfig(BaseUIConfig):
    """Immutable process-level policy for one OpenHCS desktop session."""

    shortcuts: ShortcutConfig = field(default_factory=ShortcutConfig)
    """Application-wide key sequences for declared main-window actions."""

    zmq: OpenHCSZMQConfig = field(default_factory=OpenHCSZMQConfig)
    """Execution-server transport topology, discovery deadlines, and connection policy."""

    agent_bridge: AgentUiBridgeConfig = field(default_factory=AgentUiBridgeConfig)
    """Authenticated local endpoint through which MCP clients inspect and edit the live UI."""


require_stated_field_types(UIConfig)


def get_default_ui_config() -> UIConfig:
    """Provide a default instance of UIConfig with environment overrides."""
    logger.debug("Initializing with default UIConfig.")
    return UIConfig(agent_bridge=AgentUiBridgeConfig.from_environment())


def ui_config_cache_spec() -> ConfigCacheSpec[UIConfig]:
    """Return the typed persistence identity for the process UI config."""
    return ui_config_cache_spec_for(UIConfig)


def load_cached_ui_config_sync() -> UIConfig:
    """Load persisted UI settings and apply authoritative environment overrides."""
    return load_cached_ui_config_sync_for(
        UIConfig,
        agent_bridge_type=AgentUiBridgeConfig,
        default_factory=get_default_ui_config,
    )


def load_cached_ui_execution_endpoint_sync() -> OpenHCSZMQConfig:
    """Project the execution endpoint directly from the canonical UI document."""
    return load_cached_ui_execution_endpoint_sync_for(UIConfig, OpenHCSZMQConfig)


def save_ui_config_sync(config: UIConfig) -> bool:
    """Persist the exact process UI configuration."""
    return save_ui_config_sync_for(config, UIConfig)
