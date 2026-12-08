"""Function catalog service ABC and runtime contract summary helpers."""

from __future__ import annotations

import threading
from abc import ABC, abstractmethod
from collections.abc import Callable
from concurrent.futures import CancelledError
from pathlib import Path

from zmqruntime import OperationCancellation

import openhcs.processing.custom_functions.manager as custom_function_manager
from openhcs.agent.dto.custom_function_registration_dto import (
    CustomFunctionRegistrationHandle,
    CustomFunctionRegistrationObservation,
    CustomFunctionRegistrationRequest,
    CustomFunctionRegistrationResult,
)
from openhcs.agent.dto.function_parameter_dto import (
    CellProfilerArtifactBindingSummary,
    CellProfilerModuleDeclarationSummary,
    FunctionArtifactSpec,
    FunctionRuntimeContractSummary,
)
from openhcs.agent.dto.functions import (
    DEFAULT_FUNCTION_DETAIL_DOC_CHARS,
    FunctionCatalogPage,
    FunctionDetail,
)
from openhcs.agent.exceptions import AgentFacingErrorMixin
from openhcs.agent.path_policy import AgentPathPolicy
from openhcs.core.artifacts.kinds import (
    MeasurementsArtifactType,
    RelationshipsArtifactType,
)
from openhcs.core.artifacts.specs import ArtifactSpec
from openhcs.core.callable.callable_contract import CallableContract
from openhcs.core.callable.function_reference import FunctionReference
from openhcs.interop.cellprofiler.module_declarations import CellProfilerModule
from openhcs.interop.cellprofiler.setting_names import setting_names
from openhcs.processing.backends.lib_registry.unified_registry import FunctionMetadata

MAX_FUNCTION_DETAIL_DOC_CHARS = 50000


class FunctionCatalogError(AgentFacingErrorMixin, ValueError):
    """Base class for function catalog failures intended for agents."""


class UnknownFunctionIdError(FunctionCatalogError):
    """Raised when an agent references a function id outside the registry."""

    agent_error_code = "unknown_function_id"
    agent_error_hint = "Call openhcs_search_functions with biology or method terms, then pass one returned function_id exactly."

    def __init__(self, function_id: str) -> None:
        self.function_id = function_id
        super().__init__(f"Unknown OpenHCS function_id: {function_id}")


class FunctionCatalogServiceABC(ABC):
    """Callable-catalog authority consumed by agent authoring services."""

    def __init__(self, path_policy: AgentPathPolicy | None = None) -> None:
        self._state_lock = threading.RLock()
        self._path_policy = path_policy or AgentPathPolicy.from_environment()

    def prepare(
        self,
        *,
        status_callback: Callable[[str], None] | None = None,
        cancellation: OperationCancellation | None = None,
    ) -> None:
        """Prepare the authoritative catalog through this service's transport."""

        self.prepare_projections(
            status_callback=status_callback, cancellation=cancellation
        )

    @abstractmethod
    def projections_current(self) -> bool:
        """Whether the owned public projections match their current authority."""

    def prepare_projections(
        self,
        *,
        status_callback: Callable[[str], None] | None = None,
        cancellation: OperationCancellation | None = None,
    ) -> None:
        """Prepare both public views against the implementation's authority."""
        while True:
            for compact_signatures in (False, True):
                if cancellation is not None and cancellation.requested():
                    raise CancelledError
                self.catalog(
                    compact_signatures=compact_signatures,
                    status_callback=status_callback,
                    cancellation=cancellation,
                )
            if cancellation is not None and cancellation.requested():
                raise CancelledError
            if self.projections_current():
                return

    def register_custom_function(
        self,
        request: CustomFunctionRegistrationRequest,
    ) -> CustomFunctionRegistrationResult:
        """Register one custom declaration through this catalog authority."""
        return self._register_custom_function_with_write_admission(
            request, self._path_policy.assert_writable
        )

    @abstractmethod
    def _register_custom_function_with_write_admission(
        self,
        request: CustomFunctionRegistrationRequest,
        assert_writable: Callable[[Path | str], Path],
    ) -> CustomFunctionRegistrationResult:
        """Execute custom-function registration using the base write-admission gate."""

    def _prepare_observation(
        self, handle: CustomFunctionRegistrationHandle
    ) -> None:
        del handle

    def _observation_storage_dir(
        self, handle: CustomFunctionRegistrationHandle
    ) -> Path:
        return handle.require_storage_dir()

    def observe_custom_function_registration(
        self, handle: CustomFunctionRegistrationHandle,
    ) -> CustomFunctionRegistrationObservation:
        """Observe exact existing publication/persistence without evaluating source."""
        self._prepare_observation(handle)
        if handle.persist:
            storage_dir = self._observation_storage_dir(handle)
            source = handle.require_named_source()
            self._path_policy.assert_readable_location(
                custom_function_manager.CustomFunctionManager.source_path_for_name(
                    storage_dir, source.function_name
                )
            )
        return self._observe_admitted_custom_function_registration(handle)

    @abstractmethod
    def _observe_admitted_custom_function_registration(
        self, handle: CustomFunctionRegistrationHandle
    ) -> CustomFunctionRegistrationObservation:
        """Complete custom-function registration observation after path admission."""

    @abstractmethod
    def search(
        self,
        *,
        query: str | None = None,
        library: str | None = None,
        limit: int = 50,
        compact_signatures: bool = False,
    ) -> FunctionCatalogPage:
        """Search the authoritative callable catalog."""

    @abstractmethod
    def catalog(
        self,
        *,
        compact_signatures: bool = False,
        status_callback: Callable[[str], None] | None = None,
        cancellation: OperationCancellation | None = None,
    ) -> FunctionCatalogPage:
        """Return the complete authoritative callable catalog."""

    @abstractmethod
    def get(
        self,
        function_id: str,
        *,
        max_doc_chars: int | None = DEFAULT_FUNCTION_DETAIL_DOC_CHARS,
        compact_signature: bool = True,
    ) -> FunctionDetail:
        """Return one callable detail."""

    def get_by_import_path(
        self,
        import_path: str,
        *,
        max_doc_chars: int | None = DEFAULT_FUNCTION_DETAIL_DOC_CHARS,
        compact_signature: bool = True,
    ) -> FunctionDetail | None:
        """Return the callable detail owned by one import path, when present."""
        requested_import_path = import_path.strip()
        if not requested_import_path:
            return None
        function_id = self._function_id_for_import_path(requested_import_path)
        if function_id is None:
            return None
        return self.get(
            function_id,
            max_doc_chars=max_doc_chars,
            compact_signature=compact_signature,
        )

    @abstractmethod
    def _function_id_for_import_path(self, requested_import_path: str) -> str | None:
        """Resolve a stripped import path to its registered function ID, if any."""

    @abstractmethod
    def resolve(self, function_id: str) -> Callable:
        """Resolve one selected callable without materializing another catalog."""

    @abstractmethod
    def reference(self, function_id: str) -> FunctionReference:
        """Return a compiler reference without importing the callable locally."""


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
