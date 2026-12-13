"""OpenHCS-specific PyQt GUI configuration declarations."""

from __future__ import annotations

import logging
from dataclasses import dataclass, field

from arraypipe.config.config_cache import ConfigCacheSpec
from arraypipe.qt.config import (
    ArrayPipeUiBridgeServerConfig,
    BaseShortcutConfig,
    BaseUIConfig,
    load_cached_ui_config_sync_for,
    load_cached_ui_execution_endpoint_sync_for,
    save_ui_config_sync_for,
    ui_config_cache_spec_for,
)
from arraypipe.util.stated_types import require_stated_field_types
from pyqt_reactive.qt_types import QtKeySequenceText

import openhcs.agent.ui_bridge_application  # noqa: F401  (registers OpenHCSUiBridgeApplication)
from openhcs.application.zmq_config import OpenHCSZMQConfig

logger = logging.getLogger(__name__)


@dataclass(frozen=True)
class ShortcutConfig(BaseShortcutConfig):
    """OpenHCS application-wide key sequences extending ArrayPipe defaults."""

    show_image_browser: QtKeySequenceText = "Ctrl+I"
    """Show the Image Browser."""

    show_synthetic_plate_generator: QtKeySequenceText = "Ctrl+Shift+G"
    """Show the synthetic plate generator."""


@dataclass(frozen=True)
class UIConfig(BaseUIConfig):
    """Immutable process-level policy for one OpenHCS desktop session."""

    shortcuts: ShortcutConfig = field(default_factory=ShortcutConfig)
    """Application-wide key sequences for declared main-window actions."""

    zmq: OpenHCSZMQConfig = field(default_factory=OpenHCSZMQConfig)
    """Execution-server transport topology, discovery deadlines, and connection policy."""


require_stated_field_types(UIConfig)


def get_default_ui_config() -> UIConfig:
    """Provide a default instance of UIConfig with environment overrides."""
    logger.debug("Initializing with default UIConfig.")
    return UIConfig(agent_bridge=ArrayPipeUiBridgeServerConfig.from_environment())


def ui_config_cache_spec() -> ConfigCacheSpec[UIConfig]:
    """Return the typed persistence identity for the process UI config."""
    return ui_config_cache_spec_for(UIConfig)


def load_cached_ui_config_sync() -> UIConfig:
    """Load persisted UI settings and apply authoritative environment overrides."""
    return load_cached_ui_config_sync_for(
        UIConfig,
        default_factory=get_default_ui_config,
    )


def load_cached_ui_execution_endpoint_sync() -> OpenHCSZMQConfig:
    """Project the execution endpoint directly from the canonical UI document."""
    return load_cached_ui_execution_endpoint_sync_for(UIConfig, OpenHCSZMQConfig)


def save_ui_config_sync(config: UIConfig) -> bool:
    """Persist the exact process UI configuration."""
    return save_ui_config_sync_for(config, UIConfig)
