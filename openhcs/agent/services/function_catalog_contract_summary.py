"""Function catalog service ABC and runtime contract summary helpers."""

from __future__ import annotations

from collections.abc import Callable


from openhcs.agent.dto.function_parameter_dto import (
    CellProfilerArtifactBindingSummary,
    CellProfilerModuleDeclarationSummary,
    FunctionArtifactSpec,
    FunctionRuntimeContractSummary,
)
from openhcs.core.artifacts.kinds import (
    MeasurementsArtifactType,
    RelationshipsArtifactType,
)
from openhcs.core.artifacts.specs import ArtifactSpec
from openhcs.core.callable.callable_contract import CallableContract
from openhcs.interop.cellprofiler.module_declarations import CellProfilerModule
from openhcs.interop.cellprofiler.setting_names import setting_names
from openhcs.processing.backends.lib_registry.unified_registry import FunctionMetadata

MAX_FUNCTION_DETAIL_DOC_CHARS = 50000


def _noop_status_callback(_message: str) -> None:
    """Default status callback when no caller progress listener is attached."""


def _import_path(module: str, name: str) -> str:
    if not module:
        return name
    return f"{module}.{name}"


def _import_path_candidates(
    function_id: str, metadata: FunctionMetadata
) -> frozenset[str]:
    func = metadata.func
    module = _metadata_module(metadata)
    return frozenset(
        (
            candidate
            for candidate in (
                _import_path(module, _metadata_display_name(function_id, metadata)),
                _import_path(func.__module__, func.__name__),
                _import_path(func.__module__, func.__qualname__),
                _import_path(module, func.__name__),
                _import_path(module, func.__qualname__),
            )
            if candidate
        )
    )


def _metadata_display_name(function_id: str, metadata: FunctionMetadata) -> str:
    if metadata.display_name:
        return metadata.display_name
    return function_id.rsplit(":", 1)[-1]


def _metadata_module(metadata: FunctionMetadata) -> str:
    if metadata.module:
        return metadata.module
    return metadata.func.__module__


def _runtime_contract_summary(
    func: Callable, contract: CallableContract | None = None
) -> FunctionRuntimeContractSummary:
    contract = contract or CallableContract.from_callable(func)
    artifact_inputs = _artifact_specs(contract.artifact_inputs)
    artifact_outputs = _artifact_specs(contract.artifact_outputs)
    cellprofiler_module = _cellprofiler_module_summary(contract)
    is_cellprofiler_module = cellprofiler_module is not None
    callable_kind = (
        "cellprofiler_module" if is_cellprofiler_module else "regular"
    )
    return FunctionRuntimeContractSummary(
        callable_kind=callable_kind,
        processing_contract=(
            contract.for_contract_runtime_contract_summary()
        ),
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


def _artifact_specs(specs) -> tuple[FunctionArtifactSpec, ...]:
    return tuple((_artifact_spec(spec) for spec in specs))


def _artifact_spec(spec: ArtifactSpec) -> FunctionArtifactSpec:
    return FunctionArtifactSpec(
        name=spec.name,
        kind=spec.artifact_type.value,
        required=spec.required,
        sidecar_role=spec.for_spec_artifact_spec(),
        materialization_uses_source_identity_filename=spec.materialization_uses_source_identity_filename(),
        viewer_streaming=spec.viewer_streaming.name,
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
    if contract.artifact_inputs:
        return "Artifact input bindings are resolved from canonical CallableContract artifact_inputs during compilation."
    return None


def _materialization_rule(
    is_cellprofiler_module: bool,
    contract: CallableContract,
) -> str | None:
    if is_cellprofiler_module:
        return "Concrete CellProfiler sidecars and materialized artifacts are derived from canonical callable artifact outputs and the runtime plan, not chosen by MCP."
    if contract.artifact_outputs:
        return "Artifact output materialization is derived from output artifact kinds and compile/runtime materialization policy."
    return None


def _measurement_rule(
    is_cellprofiler_module: bool,
    contract: CallableContract,
) -> str | None:
    measurement_kinds = {MeasurementsArtifactType, RelationshipsArtifactType}
    if any(
        spec.artifact_type in measurement_kinds
        for spec in (*contract.artifact_inputs, *contract.artifact_outputs)
    ):
        return "Measurement and relationship rows are projected by the selected runtime plan and materialized as declared artifacts."
    if is_cellprofiler_module:
        return "If this module emits measurements, row ownership and sharing are declaration/runtime-plan behavior rather than agent-authored wiring."
    return None


def _pattern_compatibility_rule(
    is_cellprofiler_module: bool,
) -> str:
    dict_rule = "Dictionary keys are normalized group identities selected by group_by, may intentionally cover only a subset of available component values, and omit groups that should not be invoked; compilation rejects keys absent from the available component domain."
    if is_cellprofiler_module:
        return f"Generated CellProfiler lowering uses one CP module contract per FunctionStep by default. Do not mix multiple CP module callables in one generated step unless declarations and compile-time invocation contracts explicitly allow it. {dict_rule}"
    return f"Regular OpenHCS callables may participate in standard FunctionStep callable, tuple, list, or dict patterns subject to compiler validation. {dict_rule}"


def _bounded_detail_doc(
    doc: str, *, max_doc_chars: int
) -> tuple[str, bool, int]:
    effective_max_doc_chars = max(0, min(max_doc_chars, MAX_FUNCTION_DETAIL_DOC_CHARS))
    if len(doc) <= effective_max_doc_chars:
        return (doc, False, effective_max_doc_chars)
    return (
        doc[:effective_max_doc_chars].rstrip(),
        True,
        effective_max_doc_chars,
    )
