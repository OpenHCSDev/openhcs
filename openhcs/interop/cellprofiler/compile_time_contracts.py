"""Compiler-side contract derivation for generated CellProfiler steps."""

from __future__ import annotations

from collections.abc import Mapping
from dataclasses import dataclass
from types import MappingProxyType

from openhcs.core.callable.callable_contract import CallableContract
from openhcs.core.callable.function_patterns import (
    FunctionInvocationKey,
    NormalizedFunctionItem,
)
from openhcs.core.callable.invocation_artifacts import (
    ArtifactDeclarationStepContext,
    InvocationContractPlan,
    InvocationContractProvider,
    InvocationContractProviderFactory,
)
from openhcs.core.pipeline.artifact_planning import (
    extract_artifact_declarations,
)
from openhcs.core.pipeline.compilation_session import ResolvedPipelineDefinition


@dataclass(frozen=True, slots=True)
class CellProfilerInvocationContractProvider(InvocationContractProvider):
    """Saved-declaration-scoped exact CellProfiler invocation contracts."""

    plans: Mapping[
        tuple[int, FunctionInvocationKey],
        InvocationContractPlan,
    ]

    def __post_init__(self) -> None:
        normalized: dict[tuple[int, FunctionInvocationKey], InvocationContractPlan] = {}
        for key, plan in self.plans.items():
            if (
                not isinstance(key, tuple)
                or len(key) != 2
                or not isinstance(key[0], int)
                or not isinstance(key[1], FunctionInvocationKey)
            ):
                raise TypeError(
                    "CellProfilerInvocationContractProvider keys must be "
                    "(int, FunctionInvocationKey) tuples."
                )
            if not isinstance(plan, InvocationContractPlan):
                raise TypeError(
                    "CellProfilerInvocationContractProvider values must be "
                    f"InvocationContractPlan, got {type(plan).__name__}."
                )
            if key in normalized:
                raise ValueError(
                    f"Duplicate CellProfiler invocation contract key {key!r}."
                )
            normalized[key] = plan
        if not normalized:
            raise ValueError(
                "CellProfilerInvocationContractProvider requires at least one plan."
            )
        object.__setattr__(self, "plans", MappingProxyType(normalized))

    def __call__(
        self,
        invocation: NormalizedFunctionItem,
        step_context: ArtifactDeclarationStepContext,
    ) -> InvocationContractPlan | None:
        from openhcs.interop.cellprofiler.module_declarations import (
            CellProfilerModule,
        )

        try:
            module_type = CellProfilerModule.for_callable_contract(invocation.contract)
        except (TypeError, ValueError) as exc:
            raise type(exc)(
                f"CellProfiler contract lookup failed for step "
                f"{step_context.step_index!r} ({step_context.step_name!r}), "
                f"invocation {invocation.key!r}: {exc}"
            ) from exc
        if module_type is None:
            return None
        step_index = step_context.step_index
        if not isinstance(step_index, int):
            raise TypeError(
                "CellProfiler invocation contract lookup requires an integer "
                "step index."
            )
        key = (step_index, invocation.key)
        try:
            return self.plans[key]
        except KeyError as exc:
            raise ValueError(
                f"CellProfiler contract lookup failed for step {step_index} "
                f"({step_context.step_name!r}), invocation {invocation.key!r}, "
                f"module {module_type.__name__}: no exact contract was compiled "
                f"for key {key!r}."
            ) from exc


class CellProfilerInvocationContractProviderFactory(InvocationContractProviderFactory):
    """Compile exact CellProfiler invocation contracts from public snapshots."""

    @classmethod
    def compile_time_parameter_names(cls, contract: CallableContract) -> tuple[str, ...]:
        from openhcs.interop.cellprofiler.module_declarations import CellProfilerModule

        owner = CellProfilerModule.for_callable_contract(contract)
        return () if owner is None else owner.compile_time_parameter_names(contract)

    @classmethod
    def normalize_authoring_kwargs(
        cls, contract: CallableContract, kwargs: Mapping[str, object],
    ) -> Mapping[str, object] | None:
        from openhcs.interop.cellprofiler.module_declarations import CellProfilerModule

        owner = CellProfilerModule.for_callable_contract(contract)
        return None if owner is None else owner.normalize_authoring_kwargs(contract, kwargs)

    @classmethod
    def provider_for_pipeline(
        cls,
        pipeline: ResolvedPipelineDefinition,
    ) -> InvocationContractProvider | None:
        from openhcs.interop.cellprofiler.module_declarations import (
            CellProfilerModule,
        )
        from openhcs.interop.cellprofiler.runtime.adapter import (
            CellProfilerRuntimeAdapter,
        )

        plans: dict[
            tuple[int, FunctionInvocationKey],
            InvocationContractPlan,
        ] = {}
        forward_context = ArtifactDeclarationStepContext.empty()
        next_module_num = 1
        for step_index, step in enumerate(pipeline.steps):
            if not step.enabled:
                continue
            forward_context, next_module_num = step.handle_provider_for_pipeline(
                step_index,
                plans,
                forward_context,
                next_module_num,
                CellProfilerModule,
                CellProfilerRuntimeAdapter,
                CellProfilerInvocationContractProvider,
                extract_artifact_declarations,
            )
        return CellProfilerInvocationContractProvider(plans) if plans else None
