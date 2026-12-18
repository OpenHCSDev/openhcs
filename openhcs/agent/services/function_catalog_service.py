"""OpenHCS extension of the shared local function-catalog authority."""

from __future__ import annotations

from collections.abc import Callable

from arraypipe.agent.dto.function_parameter_dto import FunctionRuntimeContractSummary
from arraypipe.agent.services.local_function_catalog_service import (
    LocalFunctionCatalogService,
)
from arraypipe.array_callable.callable_contract import CallableContract

from arraypipe.agent.services.function_catalog_contract_summary import (
    artifact_specs,
    measurement_rule as shared_measurement_rule,
    pattern_compatibility_rule as shared_pattern_compatibility_rule,
    runtime_contract_summary as shared_runtime_contract_summary,
)
from openhcs.interop.cellprofiler.module_declarations import CellProfilerModule
from openhcs.interop.cellprofiler.setting_names import setting_names
from openhcs.interop.cellprofiler.settings_binder import (
    RepeatedRuntimeParameterBindingFields,
)
from dataclasses import dataclass


_CELLPROFILER_SOURCE_BINDING_RULE = (
    "CellProfiler exact artifact names are resolved from the module declaration, "
    "concrete FunctionStep groups, and compile-time setting identities. "
    "Callable-level artifact arrays can therefore be empty before compilation; "
    "inspect the module artifact_bindings here and the compiled artifact plan "
    "for exact names. Author selectors in FunctionStep func kwargs using each "
    "binding's parameter_name; for repeated bindings, use a tuple of exact "
    "artifact names (a one-element tuple selects one producer). These compile-time "
    "selectors are consumed by the declaration, not passed to the callable. "
    "runtime_parameter_name is runtime-owned: do not pass labels or other runtime "
    "payloads as function kwargs. When multiple label producers are available, "
    "select the exact intended output name; omission remains ambiguous and fails closed."
)

_CELLPROFILER_MATERIALIZATION_RULE = (
    "Concrete CellProfiler sidecars and materialized artifacts are derived from "
    "canonical callable artifact outputs and the runtime plan, not chosen by MCP."
)

_CELLPROFILER_MEASUREMENT_RULE = (
    "If this module emits measurements, row ownership and sharing are "
    "declaration/runtime-plan behavior rather than agent-authored wiring."
)

_CELLPROFILER_PATTERN_COMPATIBILITY_PREFIX = (
    "Generated CellProfiler lowering uses one CP module contract per FunctionStep "
    "by default. Do not mix multiple CP module callables in one generated step "
    "unless declarations and compile-time invocation contracts explicitly allow it."
)

@dataclass(frozen=True, slots=True)
class CellProfilerArtifactBindingSummary(RepeatedRuntimeParameterBindingFields):
    """One module-owned setting that declares a compile-time artifact term."""

    direction: str
    kind: str
    setting_names: tuple[str, ...]
    parameter_name: str

@dataclass(frozen=True, slots=True)
class CellProfilerModuleDeclarationSummary:
    module_name: str
    declaration_class: str
    validated: bool
    function_names: tuple[str, ...]
    aliases: tuple[str, ...] = ()
    artifact_bindings: tuple[CellProfilerArtifactBindingSummary, ...] = ()
    exact_artifact_contract_requires_compilation: bool = True

@dataclass(frozen=True, slots=True, kw_only=True)
class CellProfilerFunctionRuntimeContractSummary(FunctionRuntimeContractSummary):
    """Runtime contract summary specialized for CellProfiler-backed callables."""

    cellprofiler_module: CellProfilerModuleDeclarationSummary

def _runtime_contract_summary(
    func: Callable, contract: CallableContract | None = None
) -> FunctionRuntimeContractSummary:
    callable_contract = contract or CallableContract.from_callable(func)
    module_type = CellProfilerModule.for_callable_contract(callable_contract)
    if module_type is None:
        return shared_runtime_contract_summary(func, callable_contract)
    return CellProfilerFunctionRuntimeContractSummary(
        callable_kind="cellprofiler_module",
        processing_contract=callable_contract.for_contract_runtime_contract_summary(),
        runtime_bound_parameters=callable_contract.runtime_bound_parameter_names,
        required_axis_roles=tuple(
            role.__name__ for role in callable_contract.required_axis_roles
        ),
        artifact_inputs=artifact_specs(callable_contract.artifact_inputs),
        artifact_outputs=artifact_specs(callable_contract.artifact_outputs),
        cellprofiler_module=_cellprofiler_module_summary(module_type),
        source_binding_rule=_CELLPROFILER_SOURCE_BINDING_RULE,
        materialization_rule=_CELLPROFILER_MATERIALIZATION_RULE,
        measurement_rule=(
            shared_measurement_rule(callable_contract)
            or _CELLPROFILER_MEASUREMENT_RULE
        ),
        pattern_compatibility_rule=(
            f"{_CELLPROFILER_PATTERN_COMPATIBILITY_PREFIX} "
            f"{shared_pattern_compatibility_rule()}"
        ),
    )

def _cellprofiler_module_summary(
    module_type: type[CellProfilerModule],
) -> CellProfilerModuleDeclarationSummary:
    return CellProfilerModuleDeclarationSummary(
        module_name=module_type.require_module_name(),
        declaration_class=f"{module_type.__module__}.{module_type.__qualname__}",
        validated=bool(module_type.validated),
        function_names=module_type.declared_function_names(),
        aliases=tuple(module_type.aliases),
        artifact_bindings=tuple(
            _cellprofiler_artifact_binding_summary(binding)
            for binding in module_type.declared_artifact_bindings()
        ),
    )

def _cellprofiler_artifact_binding_summary(
    binding,
) -> CellProfilerArtifactBindingSummary:
    plan_type = binding.require_artifact_plan_type()
    return CellProfilerArtifactBindingSummary(
        direction=plan_type.plan_role,
        kind=binding.require_artifact_type().value,
        setting_names=setting_names(binding.setting_name),
        parameter_name=binding.require_parameter_name(),
        runtime_parameter_name=binding.runtime_parameter_name,
        repeated=binding.repeated,
    )



class FunctionCatalogService(LocalFunctionCatalogService):
    """Add OpenHCS CellProfiler declarations to the shared local catalog."""

    def _runtime_contract_summary(
        self,
        func: Callable,
        contract: CallableContract,
    ) -> FunctionRuntimeContractSummary:
        return _runtime_contract_summary(func, contract)
