from __future__ import annotations

from abc import ABC, abstractmethod
from collections.abc import Callable, Hashable, Mapping
from dataclasses import dataclass
from pathlib import Path
from typing import TypeAlias


from openhcs.core.artifacts.specs import ArtifactSpec
from openhcs.core.callable.callable_contract import CallableContract
from openhcs.core.callable.function_reference import FunctionReference


class DeclaredPathResolver(ABC):
    """Resolve or validate callable-declared public path arguments at compile time."""

    @abstractmethod
    def resolve_contract_paths(
        self,
        contract: CallableContract,
        kwargs: Mapping[str, object],
    ) -> dict[str, object]:
        """Return public kwargs with declared paths validated or resolved."""


class AbsoluteOnlyPathResolver(DeclaredPathResolver):
    """Reject relative declared paths when compilation supplies no plate root."""

    def resolve_contract_paths(
        self,
        contract: CallableContract,
        kwargs: Mapping[str, object],
    ) -> dict[str, object]:
        public_kwargs = dict(kwargs)
        relative_parameters = tuple(
            parameter_name
            for parameter_name, (_declaration, value) in contract.declared_path_values(
                public_kwargs
            ).items()
            if isinstance(value, (str, Path)) and not Path(value).is_absolute()
        )
        if relative_parameters:
            raise ValueError(
                f"Callable {contract.function_name!r} has relative declared paths "
                f"{relative_parameters!r} but compilation supplied no CompilationPathResolver."
            )
        return public_kwargs


ABSOLUTE_ONLY_PATH_RESOLVER = AbsoluteOnlyPathResolver()


FunctionPatternCallable: TypeAlias = Callable | FunctionReference


FunctionPatternSyntax: TypeAlias = Callable | tuple | list | dict


FunctionGroupKey: TypeAlias = Hashable


RuntimeKwargMap: TypeAlias = Mapping


RuntimeKwargItems: TypeAlias = tuple[tuple, ...]


JsonScalar: TypeAlias = str | int | float | bool | None


RuntimeComponentValue: TypeAlias = JsonScalar


DEFAULT_GROUP_KEY = "default"


@dataclass(frozen=True, kw_only=True)
class FunctionNameGroupKeyMixin:
    """Shared function_name, group_key, position declarations."""

    __slots__ = ()

    function_name: str
    group_key: str
    position: int


@dataclass(frozen=True, kw_only=True)
class FunctionInvocationKey(FunctionNameGroupKeyMixin):
    """Stable identity for one callable position inside a function pattern."""

    def runtime_group_key(self, component_value: RuntimeComponentValue) -> str | None:
        """Return runtime artifact group identity for this invocation."""

        if self.group_key == DEFAULT_GROUP_KEY:
            if component_value is None:
                return None
            return str(component_value)
        return self.group_key

    @classmethod
    def from_contract(
        cls, contract: CallableContract, group_key: FunctionGroupKey, position: int
    ) -> FunctionInvocationKey:
        return cls(
            function_name=contract.function_name,
            group_key=str(group_key),
            position=position,
        )


@dataclass(frozen=True)
class InvocationArtifactInputProjectionKey:
    """Stable identity for one invocation-to-artifact input edge."""

    invocation_key: FunctionInvocationKey
    input_index: int

    def __post_init__(self) -> None:
        if isinstance(self.input_index, bool) or self.input_index < 0:
            raise ValueError(
                "Invocation artifact input projection input_index must be a "
                f"non-negative integer, got {self.input_index!r}."
            )

    @classmethod
    def for_input_count(
        cls,
        invocation_key: FunctionInvocationKey,
        input_count: int,
    ) -> tuple[InvocationArtifactInputProjectionKey, ...]:
        """Return exact edge identities in compiled input order."""

        if type(input_count) is not int or input_count < 0:
            raise ValueError("Compiled input count must be a non-negative integer.")
        return tuple(
            cls(invocation_key=invocation_key, input_index=input_index)
            for input_index in range(input_count)
        )


@dataclass(frozen=True)
class NormalizedFunctionItem:
    """Compiler-normalized callable item with stable invocation identity."""

    key: FunctionInvocationKey
    contract: CallableContract
    kwargs: RuntimeKwargItems = ()

    @property
    def func(self) -> FunctionPatternCallable:
        """Callable reference used by the runtime invocation."""
        return self.contract.func

    @property
    def kwargs_dict(self) -> dict:
        """Return invocation kwargs as a runtime dict."""
        return dict(self.kwargs)

    def artifact_parameter_value(self, spec: ArtifactSpec) -> object:
        """Read one compiled artifact argument without a second value carrier."""
        for parameter_name, value in self.kwargs:
            if parameter_name == spec.parameter_name:
                if value is None and spec.required:
                    raise ValueError(f"Required metadata artifact {spec.ref()!r} has no value.")
                return value
        raise ValueError(f"Metadata artifact {spec.ref()!r} has no compiled parameter value.")


class AuthoredFunctionPattern:
    """The authored ``FunctionStep.func`` shape, walked in one place.

    A pattern is a leaf, a list of leaves (one chain), or a dict of either
    keyed by group. A leaf is a callable or ``(callable, kwargs)``.
    """

    @staticmethod
    def is_callable_leaf(value: object) -> bool:
        return isinstance(value, FunctionReference) or (
            callable(value) and not isinstance(value, type)
        )

    @classmethod
    def split_leaf(
        cls, leaf: FunctionPatternSyntax,
    ) -> tuple[FunctionPatternCallable, RuntimeKwargMap | None]:
        """Return ``(callable, kwargs)``; kwargs is None for a bare callable."""
        if isinstance(leaf, tuple):
            if len(leaf) != 2:
                raise TypeError(
                    "Function-pattern tuple leaves must contain exactly two members: "
                    "(callable, kwargs)."
                )
            func, kwargs = leaf
            if not isinstance(kwargs, Mapping):
                raise TypeError(f"Function kwargs must be a mapping, got {type(kwargs)}")
            return func, kwargs
        if cls.is_callable_leaf(leaf):
            return leaf, None
        raise TypeError(
            "Invalid function-pattern item: expected a callable or (callable, kwargs), "
            f"got a {type(leaf).__name__} object {leaf!r}."
        )

    @staticmethod
    def chain(value: FunctionPatternSyntax) -> tuple:
        return tuple(value) if isinstance(value, list) else (value,)

    @classmethod
    def groups(
        cls, pattern: FunctionPatternSyntax,
    ) -> tuple[tuple[FunctionGroupKey, tuple], ...]:
        """Return ``(group key, chain of leaves)`` in authored order."""
        if isinstance(pattern, dict):
            return tuple((key, cls.chain(value)) for key, value in pattern.items())
        return ((DEFAULT_GROUP_KEY, cls.chain(pattern)),)

    @classmethod
    def first_callable(
        cls, pattern: FunctionPatternSyntax,
    ) -> FunctionPatternCallable | None:
        """Return the first authored callable, enabled or not."""
        for _group_key, chain in cls.groups(pattern):
            for leaf in chain:
                return cls.split_leaf(leaf)[0]
        return None

    @classmethod
    def map_leaves(
        cls,
        pattern: FunctionPatternSyntax,
        rewrite: Callable[
            [FunctionPatternSyntax, FunctionPatternCallable, RuntimeKwargMap | None],
            FunctionPatternSyntax | None,
        ],
    ) -> FunctionPatternSyntax | None:
        """Rebuild ``pattern`` with each leaf rewritten; None drops the leaf.

        A container whose leaves all come back unchanged is returned as is.
        """
        if isinstance(pattern, dict):
            mapped = {
                key: cls._map_chain(value, rewrite) for key, value in pattern.items()
            }
            if all(mapped[key] is value for key, value in pattern.items()):
                return pattern
            return {key: value for key, value in mapped.items() if value is not None}
        return cls._map_chain(pattern, rewrite)

    @classmethod
    def _map_chain(cls, value, rewrite):
        if not isinstance(value, list):
            return rewrite(value, *cls.split_leaf(value))
        mapped = [rewrite(leaf, *cls.split_leaf(leaf)) for leaf in value]
        if all(new is old for new, old in zip(mapped, value)):
            return value
        return [leaf for leaf in mapped if leaf is not None]
