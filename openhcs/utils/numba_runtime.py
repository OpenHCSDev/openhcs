"""Single runtime owner for optional/degradable Numba JIT compilation.

Windows 11 Smart App Control blocks unsigned native DLLs downloaded from PyPI,
including ``llvmlite.dll``, which causes ``import numba`` to raise ``OSError``
instead of ``ModuleNotFoundError``. Every OpenHCS module that defines ``@njit``
kernels imports ``njit`` and ``NUMBA_RUNTIME`` from here so a blocked or absent
LLVM runtime degrades cleanly to pure-Python/NumPy execution instead of breaking
startup or catalog discovery.
"""
from __future__ import annotations

import logging
from abc import ABC, abstractmethod
from collections.abc import Callable
from types import ModuleType
from typing import ClassVar, TypeVar, overload

import numpy as np

NUMBA_FLOAT_DTYPES: tuple[type[np.floating], ...] = (np.float32, np.float64)

logger = logging.getLogger(__name__)

_CallableT = TypeVar("_CallableT", bound=Callable[..., object])
_ResultT = TypeVar("_ResultT")


class NumbaRuntime(ABC):
    """Nominal runtime state of the local Numba / llvmlite compiler."""

    is_available: ClassVar[bool]
    unavailable_reason: str | None = None

    @overload
    def njit(self, func: _CallableT) -> _CallableT: ...

    @overload
    def njit(
        self, func: None = None, **kwargs: object
    ) -> Callable[[_CallableT], _CallableT]: ...

    @abstractmethod
    def njit(self, func: _CallableT | None = None, **kwargs: object) -> object:
        """Decorate a numerical kernel for JIT compilation when available."""

    @abstractmethod
    def intrinsic_types_ir(self) -> tuple[Callable[..., object], ModuleType, ModuleType]:
        """Return ``(numba.extending.intrinsic, numba.types, llvmlite.ir)``."""

    @abstractmethod
    def when_available(
        self,
        on_available: Callable[[], _ResultT],
        *,
        on_unavailable: Callable[[str], _ResultT],
    ) -> _ResultT:
        """Dispatch dependent runtime setup without callers polling flags."""


class AvailableNumbaRuntime(NumbaRuntime):
    """Live Numba + llvmlite compiler runtime."""

    is_available: ClassVar[bool] = True

    def __init__(
        self,
        *,
        njit_decorator: Callable[..., object],
        types_module: ModuleType,
        intrinsic_decorator: Callable[..., object],
        ir_module: ModuleType,
    ) -> None:
        self._njit = njit_decorator
        self._types = types_module
        self._intrinsic = intrinsic_decorator
        self._ir = ir_module

    def njit(self, func: _CallableT | None = None, **kwargs: object) -> object:
        if func is not None and not kwargs:
            return self._njit(func)
        if func is not None:
            return self._njit(func, **kwargs)
        return self._njit(**kwargs)

    def intrinsic_types_ir(self) -> tuple[Callable[..., object], ModuleType, ModuleType]:
        return (self._intrinsic, self._types, self._ir)

    def when_available(
        self,
        on_available: Callable[[], _ResultT],
        *,
        on_unavailable: Callable[[str], _ResultT],
    ) -> _ResultT:
        del on_unavailable
        return on_available()


class UnavailableNumbaRuntime(NumbaRuntime):
    """Passthrough runtime used when Numba or llvmlite cannot load."""

    is_available: ClassVar[bool] = False

    def __init__(self, reason: str) -> None:
        self.unavailable_reason = reason

    def njit(self, func: _CallableT | None = None, **kwargs: object) -> object:
        del kwargs
        if func is not None:
            return func

        def _passthrough(target: _CallableT) -> _CallableT:
            return target

        return _passthrough

    def intrinsic_types_ir(self) -> tuple[Callable[..., object], ModuleType, ModuleType]:
        raise RuntimeError(
            "Numba/llvmlite intrinsics are unavailable in this runtime: "
            f"{self.unavailable_reason}"
        )

    def when_available(
        self,
        on_available: Callable[[], _ResultT],
        *,
        on_unavailable: Callable[[str], _ResultT],
    ) -> _ResultT:
        del on_available
        return on_unavailable(self.unavailable_reason or "unavailable")


def _probe_numba_runtime() -> NumbaRuntime:
    """Probe Numba and llvmlite once per process."""
    try:
        from llvmlite import ir
        from numba import njit as real_njit, types
        from numba.extending import intrinsic
    except (ModuleNotFoundError, OSError) as exc:
        reason = f"{type(exc).__name__}: {exc}"
        logger.warning(
            "Numba/llvmlite runtime unavailable (%s); running numerical kernels "
            "without JIT compilation.",
            reason,
        )
        return UnavailableNumbaRuntime(reason)
    return AvailableNumbaRuntime(
        njit_decorator=real_njit,
        types_module=types,
        intrinsic_decorator=intrinsic,
        ir_module=ir,
    )


NUMBA_RUNTIME: NumbaRuntime = _probe_numba_runtime()
njit = NUMBA_RUNTIME.njit
