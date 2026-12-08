"""Runtime kwarg freezing and function-pattern normalization."""

from __future__ import annotations

from collections.abc import Callable, Iterator, Sequence
from dataclasses import dataclass, replace
from typing import Any

from python_introspect import Enableable

from formbridge.pattern_metadata import PatternScopeToken
from openhcs.core.callable.callable_contract import CallableProjection
from openhcs.core.callable.function_pattern_syntax import (
    AuthoredFunctionPattern,
    FunctionGroupKey,
    FunctionInvocationKey,
    FunctionPatternSyntax,
    NormalizedFunctionItem,
    RuntimeKwargItems,
    RuntimeKwargMap,
)
from openhcs.core.callable.preparation_cache_batch import CallablePreparation


@dataclass(frozen=True)
class RuntimeCallableKwargPolicy:
    """Classify FunctionStep item kwargs before runtime invocation."""

    enableable_type: type[Enableable] = Enableable
    scope_token_type: type[PatternScopeToken] = PatternScopeToken

    def item_is_disabled(self, kwargs: RuntimeKwargMap) -> bool:
        """Return whether an item should be removed from the function pattern."""
        return self.enableable_type.disabled_in(kwargs)

    def invocation_items(
        self,
        kwargs: RuntimeKwargMap,
    ) -> RuntimeKwargItems:
        """Return kwargs that are passed to the user callable."""
        return tuple(
            (key, value)
            for key, value in kwargs.items()
            if not self._is_control_key(key)
        )

    def _is_control_key(self, key: object) -> bool:
        return self.enableable_type.is_parameter_key(
            key
        ) or self.scope_token_type.is_key(key)


RUNTIME_CALLABLE_KWARG_POLICY = RuntimeCallableKwargPolicy()


@dataclass(frozen=True)
class NormalizedFunctionGroup:
    """Compiler-normalized callable chain for one pattern group."""

    source_group_key: FunctionGroupKey
    items: tuple[NormalizedFunctionItem, ...]

    @property
    def group_key(self) -> str:
        """Return the canonical runtime group identity."""

        return str(self.source_group_key)

    @classmethod
    def from_chain(
        cls,
        group_key: FunctionGroupKey,
        chain: Sequence[FunctionPatternSyntax],
    ) -> NormalizedFunctionGroup:
        normalized_items: list[NormalizedFunctionItem] = []
        for leaf in chain:
            func, kwargs = AuthoredFunctionPattern.split_leaf(leaf)
            kwargs = {} if kwargs is None else kwargs
            if RUNTIME_CALLABLE_KWARG_POLICY.item_is_disabled(kwargs):
                continue
            contract = CallableProjection.from_callable(func).declared_contract()
            normalized_items.append(
                NormalizedFunctionItem(
                    key=FunctionInvocationKey.from_contract(
                        contract, group_key, len(normalized_items),
                    ),
                    contract=contract,
                    kwargs=_freeze_runtime_kwargs(kwargs),
                )
            )
        return cls(source_group_key=group_key, items=tuple(normalized_items))


@dataclass(frozen=True)
class NormalizedFunctionPattern:
    """Raw FunctionStep.func syntax lowered into typed compiler input."""

    groups: tuple[NormalizedFunctionGroup, ...]
    is_grouped: bool

    def __post_init__(self) -> None:
        source_key_by_invocation: dict[
            FunctionInvocationKey,
            FunctionGroupKey,
        ] = {}
        for group in self.groups:
            for item in group.items:
                if item.key in source_key_by_invocation:
                    prior_source_key = source_key_by_invocation[item.key]
                    raise ValueError(
                        f"Original group keys {prior_source_key!r} and "
                        f"{group.source_group_key!r} normalize to duplicate "
                        f"{item.key!r}."
                    )
                source_key_by_invocation[item.key] = group.source_group_key

    def __bool__(self) -> bool:
        return any(group.items for group in self.groups)

    @classmethod
    def map_or_authored(
        cls,
        func_spec: Any,
        *,
        on_normalized: Callable[[NormalizedFunctionPattern], Any],
        on_authored: Callable[[Any], Any],
    ) -> Any:
        """Dispatch transport normalization on whether ``func_spec`` is already normalized."""
        if isinstance(func_spec, cls):
            return on_normalized(func_spec)
        return on_authored(func_spec)

    @classmethod
    def group_keys_of(cls, func_pattern: Any) -> tuple[Any, ...]:
        """Return source group keys for a normalized pattern or raw dict pattern."""
        if isinstance(func_pattern, cls):
            return func_pattern.source_group_keys
        return tuple(func_pattern)

    @property
    def source_group_keys(self) -> tuple[FunctionGroupKey, ...]:
        return tuple(group.source_group_key for group in self.groups)

    def with_artifact_input_values(
        self, values_by_key: RuntimeKwargMap
    ) -> NormalizedFunctionPattern:
        """Inject this axis's metadata without rebuilding captured declarations."""
        return replace(
            self,
            groups=tuple(
                replace(
                    group,
                    items=tuple(
                        replace(
                            item,
                            kwargs=_freeze_runtime_kwargs(
                                {
                                    **item.kwargs_dict,
                                    **{
                                        param_name: values_by_key[spec.name]
                                        for spec in item.contract.artifact_inputs
                                        for param_name in spec.as_parameter_binding_tuple()
                                        if spec.name in values_by_key
                                    },
                                }
                            ),
                        )
                        for item in group.items
                    ),
                )
                for group in self.groups
            ),
        )

    def iter_items(self) -> Iterator[NormalizedFunctionItem]:
        """Yield normalized callable items in runtime order."""
        for group in self.groups:
            yield from group.items


def normalize_function_pattern(
    pattern: FunctionPatternSyntax | NormalizedFunctionPattern,
) -> NormalizedFunctionPattern:
    """Lower authored FunctionStep.func syntax into typed grouped callable items.

    Disabled items are dropped; a dict group left without items is dropped.
    """
    if isinstance(pattern, NormalizedFunctionPattern):
        return pattern
    is_grouped = isinstance(pattern, dict)
    groups = tuple(
        NormalizedFunctionGroup.from_chain(group_key, chain)
        for group_key, chain in AuthoredFunctionPattern.groups(pattern)
    )
    return NormalizedFunctionPattern(
        groups=tuple(group for group in groups if group.items or not is_grouped),
        is_grouped=is_grouped,
    )


def normalize_prepared_function_pattern(
    pattern: FunctionPatternSyntax | NormalizedFunctionPattern,
) -> NormalizedFunctionPattern:
    """Prepare every enabled callable, then lower the syntax: the compiler's entry.

    Lowering alone prepares nothing, so authoring and validation never compile a
    kernel. A pipeline about to be compiled for execution prepares first, and the
    contracts are read afterwards. A process that ran catalog preparation has
    nothing left to prepare here.
    """
    if isinstance(pattern, NormalizedFunctionPattern):
        for item in pattern.iter_items():
            CallablePreparation.from_callable(item.func).prepared_callable()
        return pattern
    for _, chain in AuthoredFunctionPattern.groups(pattern):
        for leaf in chain:
            func, kwargs = AuthoredFunctionPattern.split_leaf(leaf)
            if not RUNTIME_CALLABLE_KWARG_POLICY.item_is_disabled(kwargs or {}):
                CallablePreparation.from_callable(func).prepared_callable()
    return normalize_function_pattern(pattern)


def _freeze_runtime_kwargs(kwargs: RuntimeKwargMap) -> RuntimeKwargItems:
    return RUNTIME_CALLABLE_KWARG_POLICY.invocation_items(kwargs)
