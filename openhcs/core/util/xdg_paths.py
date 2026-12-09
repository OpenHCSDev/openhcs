"""XDG Base Directory Specification utilities for OpenHCS."""

from __future__ import annotations

from pathlib import Path

from arraypipe.util.xdg_paths import XdgAppPaths

OPENHCS_XDG_PATHS = XdgAppPaths("openhcs")


def get_openhcs_data_dir(*, create: bool = True) -> Path:
    """Return the OpenHCS XDG data directory."""
    return OPENHCS_XDG_PATHS.data_dir(create=create)


def get_openhcs_cache_dir() -> Path:
    """Return the OpenHCS XDG cache directory."""
    return OPENHCS_XDG_PATHS.cache_dir()


def get_openhcs_config_dir() -> Path:
    """Return the OpenHCS XDG config directory."""
    return OPENHCS_XDG_PATHS.config_dir()


def get_openhcs_log_dir(*, create: bool = True) -> Path:
    """Return the shared OpenHCS log directory."""
    return OPENHCS_XDG_PATHS.log_dir(create=create)


def get_cache_file_path(filename: str) -> Path:
    """Return the path of a cache file under the OpenHCS cache directory."""
    return OPENHCS_XDG_PATHS.cache_file(filename)


def get_config_file_path(filename: str) -> Path:
    """Return the path of a config file under the OpenHCS config directory."""
    return OPENHCS_XDG_PATHS.config_file(filename)


def get_data_file_path(filename: str, *, create: bool = True) -> Path:
    """Return the path of a data file under the OpenHCS data directory."""
    return OPENHCS_XDG_PATHS.data_file(filename, create=create)
