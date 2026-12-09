"""
Environment detection utilities for OpenHCS.

Provides functions for detecting runtime environment characteristics
like headless mode, CI environments, and other context-specific settings.
"""

from __future__ import annotations

import os
from collections.abc import Mapping, MutableMapping
from pathlib import Path
from typing import TYPE_CHECKING

from openhcs.resources.brand import BRAND_PRODUCT_NAME

if TYPE_CHECKING:
    from formbridge.runtime_platform import AgentRuntimePlatform


BOOL_TRUE_STRINGS = frozenset({"1", "true", "yes", "on"})
BOOL_FALSE_STRINGS = frozenset({"0", "false", "no", "off"})


def parse_bool_string(value: str) -> bool | None:
    """Parse a human-written boolean string, returning None for unrecognized values."""
    normalized = value.strip().lower()
    if normalized in BOOL_TRUE_STRINGS:
        return True
    if normalized in BOOL_FALSE_STRINGS:
        return False
    return None


class OpenHCSProcessEnvironment:
    """Own process-mode environment variables that child processes inherit."""

    cpu_only_key = "OPENHCS_CPU_ONLY"
    headless_key = "OPENHCS_HEADLESS"
    numba_cache_key = "NUMBA_CACHE_DIR"
    worker_profile_directory_key = "OPENHCS_WORKER_PROFILE_DIR"
    numba_sys_monitoring_key = "NUMBA_ENABLE_SYS_MONITORING"
    numpy_hugepage_advice_key = "NUMPY_MADVISE_HUGEPAGE"
    subprocess_no_gpu_key = "OPENHCS_SUBPROCESS_NO_GPU"
    polystore_subprocess_no_gpu_key = "POLYSTORE_SUBPROCESS_NO_GPU"
    jax_platforms_key = "JAX_PLATFORMS"
    use_threading_key = "OPENHCS_USE_THREADING"

    @staticmethod
    def numba_cache_path(
        platform_authority: AgentRuntimePlatform,
    ) -> Path:
        """Return the user-local cache path for compiled Numba artifacts."""

        return (
            platform_authority.application_data_root(BRAND_PRODUCT_NAME) / "numba"
        ).resolve(strict=False)

    @classmethod
    def current_numba_cache_path(cls) -> Path:
        """Return the compiled-code cache for the current host platform."""

        from formbridge.runtime_platform import AgentRuntimePlatform

        return cls.numba_cache_path(AgentRuntimePlatform.current())

    @classmethod
    def child_process_environment_keys(cls) -> tuple[str, ...]:
        """Return mode selectors required for semantic parity in child processes."""

        from polystore.imagej_distribution import (
            FijiArchiveDistribution,
            ImageJArchiveDownloadPolicy,
        )

        return (
            cls.cpu_only_key,
            cls.headless_key,
            cls.numba_cache_key,
            cls.use_threading_key,
            cls.worker_profile_directory_key,
            cls.numba_sys_monitoring_key,
            cls.numpy_hugepage_advice_key,
            FijiArchiveDistribution.cache_root_environment_key,
            ImageJArchiveDownloadPolicy.allow_download_environment_key,
        )

    @staticmethod
    def flag_enabled(
        key: str,
        environment: Mapping[str, str] | None = None,
    ) -> bool:
        """Return whether one owned boolean process flag is enabled."""

        values = os.environ if environment is None else environment
        return values.get(key, "").strip().lower() in BOOL_TRUE_STRINGS

    @classmethod
    def cpu_only_mode(
        cls,
        environment: Mapping[str, str] | None = None,
    ) -> bool:
        """Return whether OpenHCS should exclude GPU-backed declarations."""

        return cls.flag_enabled(cls.cpu_only_key, environment)

    @classmethod
    def gpu_imports_disabled(
        cls,
        environment: Mapping[str, str] | None = None,
    ) -> bool:
        """Return whether this process must avoid GPU-library imports."""

        return cls.cpu_only_mode(environment) or cls.flag_enabled(
            cls.subprocess_no_gpu_key,
            environment,
        )

    @classmethod
    def enable_cpu_only_mode(
        cls,
        environment: MutableMapping[str, str] | None = None,
    ) -> None:
        """Enable CPU-only execution and project it to dependency imports."""

        values = os.environ if environment is None else environment
        values[cls.cpu_only_key] = "true"
        cls.project_dependency_import_policy(values)

    @classmethod
    def project_dependency_import_policy(
        cls,
        environment: MutableMapping[str, str] | None = None,
    ) -> None:
        """Project process defaults before dependencies import their runtimes."""

        values = os.environ if environment is None else environment
        if cls.gpu_imports_disabled(values):
            values[cls.subprocess_no_gpu_key] = "1"
            values[cls.polystore_subprocess_no_gpu_key] = "1"
        if cls.cpu_only_mode(values):
            values[cls.jax_platforms_key] = "cpu"
        if cls.worker_profile_directory(values) is not None:
            values[cls.numba_sys_monitoring_key] = "1"
        # Transient image buffers otherwise repeatedly pay for huge-page setup
        # in parallel workers. Preserve an explicit NumPy startup preference.
        values.setdefault(cls.numpy_hugepage_advice_key, "0")
        # Numba caches next to each kernel's source unless told otherwise. A
        # read-only install (an MSIX package, a system site-packages) cannot hold
        # that cache, and on Windows tempfile retries the refused write until it
        # hangs, so the per-user cache is the default. An explicit setting wins.
        values.setdefault(cls.numba_cache_key, str(cls.current_numba_cache_path()))

    @classmethod
    def worker_profile_directory(
        cls,
        environment: Mapping[str, str] | None = None,
    ) -> Path | None:
        """Return the activated worker-profile output directory."""
        values = os.environ if environment is None else environment
        profile_directory = values.get(cls.worker_profile_directory_key)
        return Path(profile_directory) if profile_directory else None

    @classmethod
    def headless_mode(
        cls,
        environment: Mapping[str, str] | None = None,
    ) -> bool:
        """Return whether OpenHCS should avoid interactive display dependencies."""

        return cls.flag_enabled(cls.headless_key, environment)

    @classmethod
    def use_threading_mode(
        cls,
        environment: Mapping[str, str] | None = None,
    ) -> bool:
        """Return whether OpenHCS should use thread-backed worker execution."""

        return cls.flag_enabled(cls.use_threading_key, environment)


def is_headless_mode() -> bool:
    """
    Detect headless/CI contexts where viz deps should not be required at import time.

    CPU-only mode does NOT imply headless - you can run CPU mode with napari.
    Only CI or explicit OPENHCS_HEADLESS flag triggers headless mode.

    Returns:
        True if running in headless mode (CI or explicitly set), False otherwise
    """
    try:
        if os.getenv("CI", "").lower() == "true":
            return True
        if OpenHCSProcessEnvironment.headless_mode():
            return True
    except Exception:
        pass
    return False
