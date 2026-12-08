"""Pipeline invocation contract provider hierarchy and authority."""

from __future__ import annotations

from abc import ABC, abstractmethod
from collections.abc import Callable, Mapping
from dataclasses import dataclass, replace
from typing import TypeVar

from metaclass_registry import AutoRegisterMeta

from openhcs.core.artifacts.plans import ArtifactInputPlan
from openhcs.core.artifacts.specs import ArtifactSpecCollection
from openhcs.core.callable.callable_contract import CallableContract
from openhcs.core.callable.invocation_artifacts import (
    ArtifactDeclarationStepContext,
    InvocationContractPlan,
)
from openhcs.core.util.artifact_key_selection import ArtifactPlanKeySelector

_ClaimValue = TypeVar("_ClaimValue")


def callable_contract_artifact_declarations(
    invocation: NormalizedFunctionItem,
    step_context: ArtifactDeclarationStepContext,
) -> ArtifactPlanKeySelector:
    """Return the nominal artifact-plan selector for one invocation contract."""
    del step_context
    return invocation.contract


InvocationArtifactDeclarationProviderLike = Callable[
    ["NormalizedFunctionItem", ArtifactDeclarationStepContext],
    ArtifactPlanKeySelector,
]


class InvocationContractProvider(ABC):
    """Compile-time hook for replacing public callables with runtime contracts."""

    @abstractmethod
    def __call__(
        self,
        invocation: NormalizedFunctionItem,
        step_context: ArtifactDeclarationStepContext,
    ) -> InvocationContractPlan | None:
        """Return a compile-only callable contract plan for this invocation."""


class InvocationContractProviderFactory(ABC, metaclass=AutoRegisterMeta):
    """Registered owner for compile-time invocation contract providers."""

    __registry_key__ = "__name__"

    @classmethod
    def compile_time_parameter_names(cls, contract: CallableContract) -> tuple[str, ...]:
        """Declare authored parameters consumed outside the public callable ABI."""
        return ()

    @classmethod
    def normalize_authoring_kwargs(
        cls, contract: CallableContract, kwargs: Mapping[str, object],
    ) -> Mapping[str, object] | None:
        """Project declaration defaults, or leave an unowned callable unclaimed."""
        return None

    @classmethod
    @abstractmethod
    def provider_for_pipeline(
        cls,
        pipeline: ResolvedPipelineDefinition,
    ) -> InvocationContractProvider | None:
        """Admit contracts from the saved pipeline declaration."""


class MainFlowArtifactContractProvider(
    InvocationContractProviderFactory, InvocationContractProvider
):
    """Resolve stack lineage through output declarations, independently of callables."""

    def __call__(
        self,
        invocation: NormalizedFunctionItem,
        step_context: ArtifactDeclarationStepContext,
    ) -> InvocationContractPlan | None:
        contract = invocation.contract
        sources = step_context.main_flow_artifacts.for_plan_type(ArtifactInputPlan)
        outputs = tuple(
            output.bind_main_flow_source(sources)
            for output in contract.artifact_outputs
        )
        if all(
            bound is declared
            for bound, declared in zip(outputs, contract.artifact_outputs, strict=True)
        ):
            return None
        source_refs = frozenset(
            ref
            for output in outputs
            for ref in (
                *output.source_stack_scope_sources(),
                *output.group_scope_sources(),
            )
        )
        inputs = ArtifactSpecCollection(
            (
                *contract.artifact_inputs,
                *(source for source in sources if source.ref() in source_refs),
            )
        ).unique(conflict_context="main-flow artifact input")
        return InvocationContractPlan(
            contract=replace(
                contract, artifact_inputs=inputs, artifact_outputs=outputs
            )
        )

    @classmethod
    def provider_for_pipeline(
        cls, pipeline: ResolvedPipelineDefinition
    ) -> InvocationContractProvider:
        return cls()


@dataclass(frozen=True)
class CompositeInvocationContractProvider:
    """Require at most one compile-time invocation-contract provider claim."""

    providers: tuple[InvocationContractProvider, ...]

    def __post_init__(self) -> None:
        providers = tuple(self.providers)
        for provider in providers:
            if not isinstance(provider, InvocationContractProvider):
                raise TypeError(
                    "CompositeInvocationContractProvider requires nominal "
                    "InvocationContractProvider instances, got "
                    f"{type(provider).__name__}."
                )
        object.__setattr__(self, "providers", providers)

    @staticmethod
    def require_single_claim(
        claims: tuple[tuple[str, _ClaimValue], ...], *, subject: str,
    ) -> _ClaimValue | None:
        """Share exact owner admission across compile and authoring projections."""
        if len(claims) > 1:
            raise ValueError(
                f"Multiple invocation contract providers claimed {subject}: "
                f"{tuple(owner for owner, _value in claims)!r}."
            )
        return claims[0][1] if claims else None

    def __call__(
        self,
        invocation: NormalizedFunctionItem,
        step_context: ArtifactDeclarationStepContext,
    ) -> InvocationContractPlan | None:
        claims = tuple(
            (type(provider).__name__, plan)
            for provider in self.providers
            for plan in (provider(invocation, step_context),)
            if plan is not None
        )
        return self.require_single_claim(claims, subject="one callable")


class PipelineInvocationContractProviderAuthority:
    """Resolve all registered compile-time invocation-contract providers."""

    @classmethod
    def compile_time_parameter_names(cls, contract: CallableContract) -> tuple[str, ...]:
        """Derive admission from the original provider declarations, not a roster."""
        return tuple(dict.fromkeys(
            name
            for factory in InvocationContractProviderFactory.__registry__.values()
            for name in factory.compile_time_parameter_names(contract)
        ))

    @classmethod
    def normalize_authoring_kwargs(
        cls, contract: CallableContract, kwargs: Mapping[str, object],
    ) -> dict[str, object]:
        """Require one declaration owner for an authored invocation projection."""
        claims = tuple(
            (factory.__name__, values)
            for factory in InvocationContractProviderFactory.__registry__.values()
            for values in (factory.normalize_authoring_kwargs(contract, kwargs),)
            if values is not None
        )
        values = CompositeInvocationContractProvider.require_single_claim(
            claims, subject="authoring kwargs",
        )
        return dict(kwargs if values is None else values)

    @classmethod
    def provider_for_pipeline(
        cls,
        pipeline: ResolvedPipelineDefinition,
    ) -> InvocationContractProvider:
        providers: list[InvocationContractProvider] = []

        for provider_factory in InvocationContractProviderFactory.__registry__.values():
            provider = provider_factory.provider_for_pipeline(pipeline)
            if provider is not None:
                providers.append(provider)
        return CompositeInvocationContractProvider(tuple(providers))
