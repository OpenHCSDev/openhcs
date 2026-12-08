"""Declared processing preparation and its process-local readiness."""

from __future__ import annotations

import sys
from abc import ABC, abstractmethod
from collections.abc import Callable, Hashable, Iterable
from dataclasses import dataclass
from functools import lru_cache
from threading import Lock
from types import ModuleType
from typing import ClassVar

from openhcs.core.util.stated_types import is_auto_register_family

AUTO_REGISTER_REGISTRY_ATTRIBUTE = "__registry__"


def is_loaded_module(value: object) -> bool:
    """Return whether ``value`` is an imported Python module object."""
    return isinstance(value, ModuleType)


class AutoRegisterRegistryPreparation:
    """Prepare AutoRegisterMeta registries at compiler/runtime boundaries."""

    @classmethod
    def prepare_module_registered_families(
        cls,
        modules: Iterable[ModuleType | None],
    ) -> tuple[type, ...]:
        """Run the preparation hook of each compiler-prepared family a module uses.

        Preparing one callable must not complete a lazy registry: reading a
        registry's members imports its whole discovery package. A family whose
        hook needs every member asks its own registry.
        """
        families = cls.module_registry_owners(
            modules,
            required_base=CompilerPreparedAutoRegisterFamily,
        )
        for family in families:
            family.prepare_registered_family()
        return families

    @classmethod
    def discover_module_registries(
        cls,
        modules: Iterable[ModuleType | None],
    ) -> tuple[type, ...]:
        """Complete every lazy registry the modules use, without family warmups.

        Serving readiness calls this once for the whole catalog so that no
        registry is first discovered during compilation or execution.
        """
        families = cls.module_registry_owners(modules)
        for family in families:
            tuple(family.__registry__.values())
        return families

    @classmethod
    def module_registry_owners(
        cls,
        modules: Iterable[ModuleType | None],
        *,
        required_base: type = object,
    ) -> tuple[type, ...]:
        """Derive registry owners once for both discovery and preparation."""
        registry_ids: set[int] = set()
        families: list[type] = []
        for module in modules:
            if not is_loaded_module(module):
                continue
            for candidate in cls.module_registry_families(module):
                if not issubclass(candidate, required_base):
                    continue
                registry = candidate.__registry__
                registry_id = id(registry)
                if registry_id in registry_ids:
                    continue
                families.append(candidate)
                registry_ids.add(registry_id)
        return tuple(families)

    @staticmethod
    def module_registry_families(
        module: ModuleType,
    ) -> tuple[type, ...]:
        """Return AutoRegisterMeta classes in a module that own registries."""
        return AutoRegisterRegistryPreparation.cached_module_registry_families(
            module.__name__
        )

    @staticmethod
    @lru_cache(maxsize=None)
    def cached_module_registry_families(
        module_name: str,
    ) -> tuple[type, ...]:
        """Return cached AutoRegisterMeta registry families for one loaded module."""
        module = sys.modules.get(module_name)
        if module is None:
            return ()
        families: list[type] = []
        for candidate in vars(module).values():
            if not isinstance(candidate, type):
                continue
            if not is_auto_register_family(candidate):
                continue
            if AUTO_REGISTER_REGISTRY_ATTRIBUTE not in vars(candidate):
                continue
            families.append(candidate)
        return tuple(families)


class CompilerPreparedAutoRegisterFamily(ABC):
    """AutoRegisterMeta family that can prepare runtime compiler substrates."""

    @classmethod
    @abstractmethod
    def prepare_registered_family(cls) -> None:
        """Prepare registered implementations before timed callable execution."""

    @classmethod
    def cache_preparation_operations(cls) -> tuple[PreparationOperation, ...]:
        """Project cache work independently of process-local readiness."""
        return (RegistryFamilyPreparation(cls),)

    @classmethod
    def can_prepare_in_child(cls) -> bool:
        """Whether preparation populates a persistent cache the parent can load."""
        return False


class PreparationOperation(ABC):
    """Share successful completion while retaining each obligation's identity."""

    _completed: ClassVar[set[Hashable]] = set()
    _lock: ClassVar[Lock] = Lock()

    @property
    @abstractmethod
    def identity(self) -> Hashable:
        """Return the process-local obligation, independent of runtime adapters."""

    @abstractmethod
    def execute(self) -> None:
        """Perform this operation in the current process."""

    def cache_operations(self) -> tuple[PreparationOperation, ...]:
        """Project cache work without claiming parent readiness."""
        return (self,)

    def can_prepare_in_child(self) -> bool:
        """Opt out unless this operation declares persistent child-safe work."""
        return False

    def prepare(self) -> None:
        """Skip completed work and leave failed operations eligible for retry."""
        identity = self.identity
        with self._lock:
            if identity in self._completed:
                return
        self.execute()
        with self._lock:
            self._completed.add(identity)

    @classmethod
    def from_bound_hook(
        cls,
        hook: Callable[..., object],
    ) -> PreparationOperation | None:
        operation: object = getattr(hook, "__self__", None)
        return operation if isinstance(operation, cls) else None

    @classmethod
    def reset(cls) -> None:
        """Clear core readiness, preserving independently owned kernel caches."""
        with cls._lock:
            cls._completed.clear()
        AutoRegisterRegistryPreparation.cached_module_registry_families.cache_clear()


@dataclass(frozen=True, slots=True)
class RegistryFamilyPreparation(PreparationOperation):
    """Execute a family's declared warmup and project its admitted child work."""

    family: type[CompilerPreparedAutoRegisterFamily]

    @property
    def identity(self) -> Hashable:
        return ("registry-family", id(self.family.__registry__))

    def execute(self) -> None:
        self.family.prepare_registered_family()

    def can_prepare_in_child(self) -> bool:
        return self.family.can_prepare_in_child()
