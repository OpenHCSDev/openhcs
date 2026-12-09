"""Callable and registry preparation declarations for cache prewarming."""

from __future__ import annotations

import importlib
from collections.abc import Callable, Hashable, Iterable, Iterator
from dataclasses import dataclass
from typing import Any, ClassVar

from openhcs.core.callable.callable_contract import (
    CallableContract,
    CallableProjection,
)
from openhcs.core.callable.callable_declared_fields import DeclaredCallable
from openhcs.core.callable.function_contract_metadata import FunctionContractAttribute
from openhcs.core.callable.processing_preparation import (
    AutoRegisterRegistryPreparation,
    CompilerPreparedAutoRegisterFamily,
    PreparationOperation,
)
from openhcs.core.util.numba_runtime import NUMBA_RUNTIME
from openhcs.utils.environment import OpenHCSProcessEnvironment


class PrepareRegisteredFamilyCompilerPreparedAutoRegisterFamily(CompilerPreparedAutoRegisterFamily):
    """Shared prepare_registered_family override beneath CompilerPreparedAutoRegisterFamily."""

    @classmethod
    def prepare_registered_family(cls) -> None:
        for operation in cls.cache_preparation_operations():
            operation.prepare()


class PersistentNumbaKernelPreparation(CompilerPreparedAutoRegisterFamily):
    """Isolate declared persistent CPU kernel cache preparation."""

    @classmethod
    def requires_persistent_kernel_cache(cls) -> bool:
        """Declared pure kernel operations require a persistent Numba cache."""
        return True

    @classmethod
    def can_prepare_in_child(cls) -> bool:
        """A forked child compiles for the server wherever Numba persists.

        Numba always has a cache for a ``cache=True`` kernel: ``NUMBA_CACHE_DIR``,
        else ``__pycache__`` beside the source, else its per-user directory. It
        refuses to define the kernel otherwise.
        """
        return (
            NUMBA_RUNTIME.is_available
            and OpenHCSProcessEnvironment.cpu_only_mode()
            and cls.requires_persistent_kernel_cache()
        )


class RegisteredNumbaKernelPreparation(
    PrepareRegisteredFamilyCompilerPreparedAutoRegisterFamily,
    PersistentNumbaKernelPreparation,
    PreparationOperation,
):
    """Derive independent pure-kernel obligations from each declared registry.

    This abstract parent has no registry. Concrete AutoRegisterMeta declarations
    own their registries; the common parent owns identity, operation derivation
    and successful parent preparation.
    """

    __registry_key__ = "__name__"
    __registry__: ClassVar[dict[str, type[RegisteredNumbaKernelPreparation]]]

    @property
    def identity(self) -> Hashable:
        return type(self)

    @classmethod
    def cache_preparation_operations(cls) -> tuple[PreparationOperation, ...]:
        return tuple(declaration() for declaration in cls.__registry__.values())


@dataclass(frozen=True, slots=True)
class ModuleRegistryPreparation(PreparationOperation):
    """Derive the same registry owners for parent preparation and child caches."""

    module_name: str

    @property
    def identity(self) -> Hashable:
        return ("module-registry", self.module_name)

    def execute(self) -> None:
        AutoRegisterRegistryPreparation.prepare_module_registered_families(
            (importlib.import_module(self.module_name),)
        )

    def cache_operations(self) -> tuple[PreparationOperation, ...]:
        return tuple(
            operation
            for family in AutoRegisterRegistryPreparation.module_registry_owners(
                (importlib.import_module(self.module_name),),
                required_base=CompilerPreparedAutoRegisterFamily,
            )
            for operation in family.cache_preparation_operations()
        )


@dataclass(frozen=True, slots=True)
class DeclaredHookPreparation(PreparationOperation):
    """Own hook execution once; contextual leaves supply only identity policy."""

    hook: Callable[..., object]

    def execute(self) -> None:
        self.hook()

    def cache_operations(self) -> tuple[PreparationOperation, ...]:
        """A hook bound to a declared operation is that operation's cache work."""
        operation = PreparationOperation.from_bound_hook(self.hook)
        return (self,) if operation is None else operation.cache_operations()

    def can_prepare_in_child(self) -> bool:
        """A hook's kernels reach the server through the persistent Numba cache."""
        return PersistentNumbaKernelPreparation.can_prepare_in_child()


@dataclass(frozen=True, slots=True)
class ModuleHookPreparation(DeclaredHookPreparation):
    module_name: str

    @property
    def identity(self) -> Hashable:
        return ("module", self.module_name, id(self.hook))


@dataclass(frozen=True, slots=True)
class CallableHookPreparation(DeclaredHookPreparation):
    module_name: str | None
    function_name: str

    @property
    def identity(self) -> Hashable:
        module_label = "<unknown>" if self.module_name is None else self.module_name
        return (
            "callable",
            f"{module_label}.{self.function_name}",
            (str(self.hook.__module__), str(self.hook.__qualname__)),
        )


@dataclass(frozen=True, slots=True)
class CallablePreparation:
    """Project declared operations lazily in their original effect order."""

    projection: CallableProjection

    @classmethod
    def from_callable(cls, func: Callable[..., object]) -> CallablePreparation:
        return cls(CallableProjection.from_callable(func))

    def operations(self) -> Iterator[PreparationOperation]:
        """Read later hook declarations only after preceding operations finish."""
        module_name = self.projection.module_name
        if module_name is not None:
            yield ModuleRegistryPreparation(module_name)
            module = importlib.import_module(module_name)
            hook = DeclaredCallable().read(
                vars(module).get(FunctionContractAttribute.processing_prepare),
                owner=f"Module {module_name}.{FunctionContractAttribute.processing_prepare}",
            )
            if hook is not None:
                yield ModuleHookPreparation(hook, module_name)
        hook = DeclaredCallable().read(
            self.projection.namespace.get(FunctionContractAttribute.processing_prepare),
            owner=f"{self.projection.name!r}.{FunctionContractAttribute.processing_prepare}",
        )
        if hook is not None:
            yield CallableHookPreparation(hook, module_name, self.projection.name)

    def prepare(self) -> None:
        for operation in self.operations():
            operation.prepare()

    def prepared_callable(self) -> Any:
        """Keep ready library references or prepare live authored targets before validation."""
        resolved = self.projection.declared_callable()
        if self.projection.has_published_signature():
            return resolved
        for target in CallableProjection.from_callable(resolved).prepare_targets():
            CallablePreparation.from_callable(target).prepare()
        return resolved

    def prepared_contract(self) -> CallableContract:
        """The declared contract, read after this callable's targets are prepared."""
        return self.projection.contract_of(self.prepared_callable())

    @classmethod
    def prepare_for_serving(
        cls,
        callables: Iterable[Callable[..., object]],
        status_callback: Callable[[str], None],
    ) -> None:
        """Prepare every callable, then complete the registries their modules use.

        Only this step completes lazy registries, so none is first discovered
        during compilation or execution. Preparing one callable does not.
        """
        preparations = tuple(cls.from_callable(func) for func in callables)
        for preparation in preparations:
            preparation.prepare()
            status_callback(
                f"Prepared callable {preparation.projection.module_name}.{preparation.projection.name}"
            )
        status_callback("Completing the registries prepared callables use")
        AutoRegisterRegistryPreparation.discover_module_registries(
            importlib.import_module(module_name)
            for module_name in dict.fromkeys(
                preparation.projection.module_name for preparation in preparations
            )
            if module_name is not None
        )

    def cache_sources(self) -> Iterator[PreparationOperation]:
        module_name = self.projection.module_name
        if module_name is not None:
            yield ModuleRegistryPreparation(module_name)

    def hooks(self) -> tuple[DeclaredHookPreparation, ...]:
        """The declared hooks, which load the kernels the registries cached."""
        return tuple(
            operation
            for operation in self.operations()
            if isinstance(operation, DeclaredHookPreparation)
        )
