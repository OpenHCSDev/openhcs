"""Domain-agnostic process-mode environment policy and boolean string parsing."""

from __future__ import annotations

import os
from collections.abc import Mapping, MutableMapping
from pathlib import Path
from typing import ClassVar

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


class ProcessEnvironment:
    """Own process-mode environment variables inherited by child processes."""

    app_name: ClassVar[str] = "arraypipe"
    env_prefix: ClassVar[str] = "ARRAYPIPE"

    cpu_only_key: ClassVar[str] = "ARRAYPIPE_CPU_ONLY"
    headless_key: ClassVar[str] = "ARRAYPIPE_HEADLESS"
    numba_cache_key: ClassVar[str] = "NUMBA_CACHE_DIR"
    worker_profile_directory_key: ClassVar[str] = "ARRAYPIPE_WORKER_PROFILE_DIR"
    numba_sys_monitoring_key: ClassVar[str] = "NUMBA_ENABLE_SYS_MONITORING"
    numpy_hugepage_advice_key: ClassVar[str] = "NUMPY_MADVISE_HUGEPAGE"
    subprocess_no_gpu_key: ClassVar[str] = "ARRAYPIPE_SUBPROCESS_NO_GPU"
    polystore_subprocess_no_gpu_key: ClassVar[str] = "POLYSTORE_SUBPROCESS_NO_GPU"
    jax_platforms_key: ClassVar[str] = "JAX_PLATFORMS"
    use_threading_key: ClassVar[str] = "ARRAYPIPE_USE_THREADING"

    _active_environment: ClassVar[type[ProcessEnvironment]]

    def __init_subclass__(cls, **kwargs: object) -> None:
        super().__init_subclass__(**kwargs)
        prefix = cls.env_prefix
        cls.cpu_only_key = f"{prefix}_CPU_ONLY"
        cls.headless_key = f"{prefix}_HEADLESS"
        cls.worker_profile_directory_key = f"{prefix}_WORKER_PROFILE_DIR"
        cls.subprocess_no_gpu_key = f"{prefix}_SUBPROCESS_NO_GPU"
        cls.use_threading_key = f"{prefix}_USE_THREADING"
        cls._active_environment = cls

    @classmethod
    def activate(cls) -> type[ProcessEnvironment]:
        """Select this subclass as the active process environment."""
        ProcessEnvironment._active_environment = cls
        return cls

    @classmethod
    def active(cls) -> type[ProcessEnvironment]:
        """Return the active process-environment class for this call target."""
        return cls._active_environment

    @classmethod
    def extra_child_process_environment_keys(cls) -> tuple[str, ...]:
        """Return domain-specific environment keys propagated to child processes."""
        return ()

    @classmethod
    def numba_cache_path(
        cls,
        platform_authority: AgentRuntimePlatform,
    ) -> Path:
        """Return the user-local cache path for compiled Numba artifacts."""
        active = cls.active()
        return (
            platform_authority.application_data_root(active.app_name) / "numba"
        ).resolve(strict=False)

    @classmethod
    def current_numba_cache_path(cls) -> Path:
        """Return the compiled-code cache for the current host platform."""
        return cls.numba_cache_path(AgentRuntimePlatform.current())

    @classmethod
    def child_process_environment_keys(cls) -> tuple[str, ...]:
        """Return mode selectors required for semantic parity in child processes."""
        active = cls.active()
        return (
            active.cpu_only_key,
            active.headless_key,
            active.numba_cache_key,
            active.use_threading_key,
            active.worker_profile_directory_key,
            active.numba_sys_monitoring_key,
            active.numpy_hugepage_advice_key,
            *active.extra_child_process_environment_keys(),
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
        """Return whether execution should exclude GPU-backed declarations."""
        active = cls.active()
        return cls.flag_enabled(active.cpu_only_key, environment)

    @classmethod
    def gpu_imports_disabled(
        cls,
        environment: Mapping[str, str] | None = None,
    ) -> bool:
        """Return whether this process must avoid GPU-library imports."""
        active = cls.active()
        return active.cpu_only_mode(environment) or cls.flag_enabled(
            active.subprocess_no_gpu_key,
            environment,
        )

    @classmethod
    def enable_cpu_only_mode(
        cls,
        environment: MutableMapping[str, str] | None = None,
    ) -> None:
        """Enable CPU-only execution and project it to dependency imports."""
        active = cls.active()
        values = os.environ if environment is None else environment
        values[active.cpu_only_key] = "true"
        active.project_dependency_import_policy(values)

    @classmethod
    def project_dependency_import_policy(
        cls,
        environment: MutableMapping[str, str] | None = None,
    ) -> None:
        """Project process defaults before dependencies import their runtimes."""
        active = cls.active()
        values = os.environ if environment is None else environment
        if active.gpu_imports_disabled(values):
            values[active.subprocess_no_gpu_key] = "1"
            values[active.polystore_subprocess_no_gpu_key] = "1"
        if active.cpu_only_mode(values):
            values[active.jax_platforms_key] = "cpu"
        if active.worker_profile_directory(values) is not None:
            values[active.numba_sys_monitoring_key] = "1"
        # Transient array buffers otherwise repeatedly pay for huge-page setup
        # in parallel workers. Preserve an explicit NumPy startup preference.
        values.setdefault(active.numpy_hugepage_advice_key, "0")

    @classmethod
    def worker_profile_directory(
        cls,
        environment: Mapping[str, str] | None = None,
    ) -> Path | None:
        """Return the activated worker-profile output directory."""
        active = cls.active()
        values = os.environ if environment is None else environment
        profile_directory = values.get(active.worker_profile_directory_key)
        return Path(profile_directory) if profile_directory else None

    @classmethod
    def headless_mode(
        cls,
        environment: Mapping[str, str] | None = None,
    ) -> bool:
        """Return whether this process should avoid interactive display dependencies."""
        active = cls.active()
        return cls.flag_enabled(active.headless_key, environment)

    @classmethod
    def use_threading_mode(
        cls,
        environment: Mapping[str, str] | None = None,
    ) -> bool:
        """Return whether execution should use thread-backed workers."""
        active = cls.active()
        return cls.flag_enabled(active.use_threading_key, environment)


ProcessEnvironment._active_environment = ProcessEnvironment
