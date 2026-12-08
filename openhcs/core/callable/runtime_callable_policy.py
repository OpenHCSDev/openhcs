from __future__ import annotations

import inspect
from abc import ABC, abstractmethod
from collections.abc import Callable, Mapping
from dataclasses import dataclass, field
from typing import Any

from openhcs.core.callable.callable_contract import CallableContract
from openhcs.core.callable.callable_declaration_values import CallableDeclaration


class RuntimeCallableView(ABC):
    """Which callable object a runtime invocation calls."""

    @classmethod
    @abstractmethod
    def resolve(cls, func: Callable[..., Any]) -> Callable[..., Any]:
        """Return the callable object selected by this view."""


class DecoratedCallableView(RuntimeCallableView):
    """Call the decorated callable as given."""

    @classmethod
    def resolve(cls, func: Callable[..., Any]) -> Callable[..., Any]:
        return func


class RawCallableView(RuntimeCallableView):
    """Call the raw runtime callable behind the decorated one."""

    @classmethod
    def resolve(cls, func: Callable[..., Any]) -> Callable[..., Any]:

        return CallableContract.from_callable(func).resolve_raw_runtime_callable()


class RuntimeInvocationKwargPolicy(ABC):
    """Which keyword arguments a runtime invocation passes."""

    @classmethod
    @abstractmethod
    def accepted_kwargs(
        cls,
        func: Callable[..., Any],
        kwargs: Mapping[str, Any],
        *,
        signature: inspect.Signature | None = None,
    ) -> dict[str, Any]:
        """Return kwargs accepted by ``func`` under this policy."""


class PassThroughKwargs(RuntimeInvocationKwargPolicy):
    """Pass every keyword argument."""

    @classmethod
    def accepted_kwargs(
        cls,
        func: Callable[..., Any],
        kwargs: Mapping[str, Any],
        *,
        signature: inspect.Signature | None = None,
    ) -> dict[str, Any]:
        del func, signature
        return dict(kwargs)


class SignatureFilteredKwargs(RuntimeInvocationKwargPolicy):
    """Pass only the keyword arguments the callable's signature declares."""

    @classmethod
    def accepted_kwargs(
        cls,
        func: Callable[..., Any],
        kwargs: Mapping[str, Any],
        *,
        signature: inspect.Signature | None = None,
    ) -> dict[str, Any]:

        parameters = (
            CallableDeclaration.callable_signature(func) if signature is None else signature
        ).parameters
        if any(
            parameter.kind is inspect.Parameter.VAR_KEYWORD
            for parameter in parameters.values()
        ):
            return dict(kwargs)
        return {name: value for name, value in kwargs.items() if name in parameters}


@dataclass(frozen=True)
class RuntimeCallableInvocation:
    """Typed runtime invocation boundary for processing-contract callables."""

    func: Callable[..., Any]
    args: tuple[Any, ...] = ()
    kwargs: Mapping[str, Any] = field(default_factory=dict)
    callable_view: type[RuntimeCallableView] = DecoratedCallableView
    kwarg_policy: type[RuntimeInvocationKwargPolicy] = PassThroughKwargs
    signature: inspect.Signature | None = None

    def call(self) -> Any:
        target = self.callable_view.resolve(self.func)
        return target(
            *self.args,
            **self.kwarg_policy.accepted_kwargs(
                target, self.kwargs, signature=self.signature
            ),
        )


@dataclass(frozen=True)
class RuntimeCallablePolicy:
    """Reusable runtime callable invocation semantics."""

    callable_view: type[RuntimeCallableView] = DecoratedCallableView
    kwarg_policy: type[RuntimeInvocationKwargPolicy] = PassThroughKwargs

    def contract_invocation(
        self,
        contract: CallableContract,
        func: Callable[..., Any],
        image: Any,
        kwargs: Mapping[str, Any],
    ) -> RuntimeCallableInvocation:
        """Bind the prepared main-image carrier and actual raw execution ABI."""
        return self.invocation(
            func,
            (contract.raw_main_flow_call_argument(image),),
            kwargs,
            signature=contract.raw_runtime_signature,
        )

    def invocation(
        self,
        func: Callable[..., Any],
        args: tuple[Any, ...],
        kwargs: Mapping[str, Any],
        *,
        signature: inspect.Signature | None = None,
    ) -> RuntimeCallableInvocation:
        return RuntimeCallableInvocation(
            func=func,
            args=args,
            kwargs=kwargs,
            callable_view=self.callable_view,
            kwarg_policy=self.kwarg_policy,
            signature=signature,
        )
