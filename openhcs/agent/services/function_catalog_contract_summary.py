"""Function catalog service ABC and runtime contract summary helpers."""

from __future__ import annotations

from collections.abc import Callable

from arraypipe.agent.dto.function_parameter_dto import (
    CellProfilerArtifactBindingSummary,
    CellProfilerModuleDeclarationSummary,
    FunctionRuntimeContractSummary,
)
from arraypipe.agent.services.function_catalog_contract_summary import (
    artifact_specs,
)
from arraypipe.agent.services.function_catalog_contract_summary import (
    materialization_rule as shared_materialization_rule,
)
from arraypipe.agent.services.function_catalog_contract_summary import (
    measurement_rule as shared_measurement_rule,
)
from arraypipe.agent.services.function_catalog_contract_summary import (
    pattern_compatibility_rule as shared_pattern_compatibility_rule,
)
from arraypipe.agent.services.function_catalog_contract_summary import (
    source_binding_rule as shared_source_binding_rule,
)
from arraypipe.callable.callable_contract import CallableContract

from openhcs.interop.cellprofiler.module_declarations import CellProfilerModule
from openhcs.interop.cellprofiler.setting_names import setting_names


def _runtime_contract_summary(
    func: Callable, contract: CallableContract | None = None
) -> FunctionRuntimeContractSummary:
    contract = contract or CallableContract.from_callable(func)
    artifact_inputs = artifact_specs(contract.artifact_inputs)
    artifact_outputs = artifact_specs(contract.artifact_outputs)
    cellprofiler_module = _cellprofiler_module_summary(contract)
    is_cellprofiler_module = cellprofiler_module is not None
    callable_kind = "cellprofiler_module" if is_cellprofiler_module else "regular"
    return FunctionRuntimeContractSummary(
        callable_kind=callable_kind,
        processing_contract=(contract.for_contract_runtime_contract_summary()),
        runtime_bound_parameters=contract.runtime_bound_parameter_names,
        required_axis_roles=tuple(
            role.__name__ for role in contract.required_axis_roles
        ),
        artifact_inputs=artifact_inputs,
        artifact_outputs=artifact_outputs,
        cellprofiler_module=cellprofiler_module,
        source_binding_rule=_source_binding_rule(is_cellprofiler_module, contract),
        materialization_rule=_materialization_rule(is_cellprofiler_module, contract),
        measurement_rule=_measurement_rule(is_cellprofiler_module, contract),
        pattern_compatibility_rule=_pattern_compatibility_rule(is_cellprofiler_module),
    )


def _cellprofiler_module_summary(
    contract: CallableContract,
) -> CellProfilerModuleDeclarationSummary | None:
    module_type = _cellprofiler_module_type(contract)
    if module_type is None:
        return None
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


def _cellprofiler_module_type(contract: CallableContract):

    return CellProfilerModule.for_callable_contract(contract)


def _source_binding_rule(
    is_cellprofiler_module: bool,
    contract: CallableContract,
) -> str | None:
    if is_cellprofiler_module:
        return (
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
    return shared_source_binding_rule(contract)


def _materialization_rule(
    is_cellprofiler_module: bool,
    contract: CallableContract,
) -> str | None:
    if is_cellprofiler_module:
        return "Concrete CellProfiler sidecars and materialized artifacts are derived from canonical callable artifact outputs and the runtime plan, not chosen by MCP."
    return shared_materialization_rule(contract)


def _measurement_rule(
    is_cellprofiler_module: bool,
    contract: CallableContract,
) -> str | None:
    shared_rule = shared_measurement_rule(contract)
    if shared_rule is not None:
        return shared_rule
    if is_cellprofiler_module:
        return "If this module emits measurements, row ownership and sharing are declaration/runtime-plan behavior rather than agent-authored wiring."
    return None


def _pattern_compatibility_rule(
    is_cellprofiler_module: bool,
) -> str:
    if is_cellprofiler_module:
        return (
            "Generated CellProfiler lowering uses one CP module contract per FunctionStep "
            "by default. Do not mix multiple CP module callables in one generated step "
            "unless declarations and compile-time invocation contracts explicitly allow it. "
            f"{shared_pattern_compatibility_rule()}"
        )
    return shared_pattern_compatibility_rule()
