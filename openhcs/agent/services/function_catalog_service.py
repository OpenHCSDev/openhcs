"""Headless function registry projection for OpenHCS agents."""

from __future__ import annotations

import inspect
import threading
from abc import ABC, abstractmethod
from collections.abc import Callable
from concurrent.futures import CancelledError
from pathlib import Path

from zmqruntime import OperationCancellation

import openhcs.processing.custom_functions.manager as custom_function_manager
from openhcs.agent.dto.common import SCHEMA_VERSION
from openhcs.agent.dto.custom_function_registration_dto import (
    CustomFunctionRegistrationDestination,
    CustomFunctionRegistrationDestinationRequest,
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
    FunctionCatalogEntry,
    FailedCustomFunctionSource,
    FunctionCatalogPage,
    FunctionDetail,
    catalog_page,
)
from openhcs.agent.exceptions import AgentFacingErrorMixin
from openhcs.agent.path_policy import AgentPathPolicy
from openhcs.agent.services.function_catalog_search import (
    PARAMETER_DOCUMENTATION_POLICY,
    CatalogFilterText,
    CatalogSearchCandidate,
    CatalogSearchProjection,
    CompactSignature,
    CompactSummary,
    FullSignature,
    FullSummary,
    SignatureView,
    SummaryView,
)
from openhcs.core.artifacts.specs import ArtifactSpec
from openhcs.core.artifacts.kinds import (
    MeasurementsArtifactType,
    RelationshipsArtifactType,
)
from openhcs.core.callable.callable_contract import CallableContract
from openhcs.interop.cellprofiler.module_declarations import CellProfilerModule
from openhcs.interop.cellprofiler.setting_names import setting_names
from openhcs.processing.backends.lib_registry.registry_service import RegistryService
from openhcs.processing.backends.lib_registry.unified_registry import FunctionMetadata

from openhcs.core.callable.function_reference import (
    FunctionReference,
    FunctionReferenceTransportAuthority,
)
from openhcs.processing.backends.lib_registry.custom_function_runtime import (
    CustomFunctionRuntimeRegistry,
)
from openhcs.processing.func_registry import synchronize_custom_function_sources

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


class FunctionCatalogService(FunctionCatalogServiceABC):
    """Expose registered OpenHCS processing callables through stable IDs."""

    def prepare(
        self,
        *,
        status_callback: Callable[[str], None] | None = None,
        cancellation: OperationCancellation | None = None,
    ) -> None:
        """Prepare metadata in the owned registry child, including cached catalogs."""

        RegistryService.prepare_persistent_catalog(
            status_callback=status_callback,
            cancellation=cancellation,
        )
        self.prepare_projections(
            status_callback=status_callback, cancellation=cancellation
        )

    def projections_current(self) -> bool:
        """Derive readiness from the original registry and cached public views."""

        with self._state_lock:
            metadata = self._projection_metadata
            if metadata is None or self._projections is None:
                return False
        if metadata != RegistryService.cached_metadata_snapshot():
            return False
        manager = custom_function_manager.CustomFunctionManager(create_storage=False)
        return (
            manager.source_revision() == CustomFunctionRuntimeRegistry.source_revision()
        )

    def __init__(self, path_policy: AgentPathPolicy | None = None) -> None:
        super().__init__(path_policy=path_policy)
        self._projection_metadata: dict[str, FunctionMetadata] | None = None
        self._projections: tuple[CatalogSearchProjection, ...] | None = None

    def _register_custom_function_with_write_admission(
        self,
        request: CustomFunctionRegistrationRequest,
        assert_writable: Callable[[Path | str], Path],
    ) -> CustomFunctionRegistrationResult:
        request = request.admitted(request.admission_policy or self._path_policy)
        # Caller admission cannot enlarge this server's own policy.
        request.admitted(self._path_policy)
        server_identity = request.require_server_identity()
        manager = custom_function_manager.CustomFunctionManager(create_storage=False)
        if request.persist and manager.storage_dir.resolve(strict=False) != Path(request.storage_dir).resolve(strict=False):
            raise ValueError(
                f"Selected endpoint owns custom storage {manager.storage_dir}, "
                f"not requested {request.storage_dir}; no source was evaluated."
            )
        def admit_write(path: Path) -> Path:
            assert_writable(path)
            return request.admission_policy.assert_writable(path)

        registered_functions = manager.register_from_code(
            request.source_code, persist=request.persist,
            expected_function_name=request.function_name,
            write_admission=admit_write,
        )
        function_ids = self.function_ids_for_callables(tuple(registered_functions))
        entries = tuple(
            (
                self.get(
                    function_id,
                    max_doc_chars=0,
                    compact_signature=request.compact_signature,
                ).entry
                for function_id in function_ids
            )
        )
        source_file_paths = (
            tuple(
                (
                    str(manager.source_path_for_function(registered_function))
                    for registered_function in registered_functions
                )
            )
            if request.persist
            else ()
        )
        return CustomFunctionRegistrationResult(
            schema_version=SCHEMA_VERSION,
            registered_count=len(entries),
            persisted=request.persist,
            storage_dir=str(manager.storage_dir),
            source_file_paths=source_file_paths,
            functions=entries,
            next_steps=tuple(
                (
                    f"Call openhcs_describe_function(function_id={function_id!r}), then use openhcs_add_function_step or draft-pipeline-step."
                    for function_id in function_ids
                )
            ),
            connection=request.connection,
            server_identity=server_identity,
            observation_handle=CustomFunctionRegistrationHandle.from_request(request),
        )

    def _prepare_observation(
        self, handle: CustomFunctionRegistrationHandle
    ) -> None:
        handle.require_current_owner()

    def _observation_storage_dir(
        self, handle: CustomFunctionRegistrationHandle
    ) -> Path:
        manager = custom_function_manager.CustomFunctionManager(create_storage=False)
        if handle.require_storage_dir().resolve(strict=False) != manager.storage_dir.resolve(strict=False):
            raise ValueError("Registration observation reached a different native source store.")
        return manager.storage_dir

    def _observe_admitted_custom_function_registration(
        self, handle: CustomFunctionRegistrationHandle,
    ) -> CustomFunctionRegistrationObservation:
        from formbridge.contracts import AgentWarning

        published = CustomFunctionRuntimeRegistry.published_sources_for_content(
            handle.content_sha256, function_name=handle.function_name,
        )
        persisted = None
        warnings = ()
        if handle.persist:
            manager = custom_function_manager.CustomFunctionManager(create_storage=False)
            source = handle.require_named_source()
            try:
                manager.require_source(source)
            except (OSError, RuntimeError) as error:
                warnings = (AgentWarning("registration_source_not_observed", str(error),
                    "Missing/changed current source is not proof of no original mutation; do not replay."),)
            else:
                persisted = source
        return CustomFunctionRegistrationObservation(
            schema_version=SCHEMA_VERSION, handle=handle, published_sources=published,
            persisted_source=persisted, warnings=warnings,
        )

    def custom_function_registration_destination(
        self, request: CustomFunctionRegistrationDestinationRequest
    ) -> CustomFunctionRegistrationDestination:
        """Project the native store without construction, source execution or IO."""
        manager_type = custom_function_manager.CustomFunctionManager
        storage_dir = manager_type.default_storage_directory()
        return CustomFunctionRegistrationDestination(
            storage_dir=str(storage_dir),
            source_file_path=(
                request.for_request_custom_function_registration_destination(storage_dir, manager_type)
            ),
        )

    def search(
        self,
        *,
        query: str | None = None,
        library: str | None = None,
        limit: int = 50,
        compact_signatures: bool = False,
    ) -> FunctionCatalogPage:
        if limit < 1:
            raise ValueError("limit must be at least 1")
        catalog_entries, entries = self._matching_entries(
            query=query,
            library=library,
            compact_signatures=compact_signatures,
            status_callback=_noop_status_callback,
        )
        return catalog_page(
            items=entries[:limit],
            catalog_items=catalog_entries,
            total=len(entries),
            limit=limit,
            query=query,
            library=library,
            failed_custom_sources=self._failed_custom_sources(),
        )

    def catalog(
        self,
        *,
        compact_signatures: bool = False,
        status_callback: Callable[[str], None] | None = None,
        cancellation: OperationCancellation | None = None,
    ) -> FunctionCatalogPage:
        """Return the complete authoritative registered-function catalog."""
        catalog_entries, entries = self._matching_entries(
            query=None,
            library=None,
            compact_signatures=compact_signatures,
            status_callback=(
                _noop_status_callback if status_callback is None else status_callback
            ),
            cancellation=cancellation,
        )
        return catalog_page(
            items=entries,
            catalog_items=catalog_entries,
            total=len(entries),
            limit=len(entries),
            query=None,
            library=None,
            failed_custom_sources=self._failed_custom_sources(),
        )

    @staticmethod
    def _failed_custom_sources() -> tuple[FailedCustomFunctionSource, ...]:
        """The persisted custom sources this process could not load, with their errors."""
        manager = custom_function_manager.CustomFunctionManager(create_storage=False)
        return tuple(
            FailedCustomFunctionSource(
                name=failure.name,
                file_path=str(failure.file_path),
                error=failure.message,
                line_number=failure.line_number or None,
            )
            for failure in manager.load_failures()
        )

    def _matching_entries(
        self,
        *,
        query: str | None,
        library: str | None,
        compact_signatures: bool,
        status_callback: Callable[[str], None],
        cancellation: OperationCancellation | None = None,
    ) -> tuple[
        tuple[FunctionCatalogEntry, ...],
        tuple[FunctionCatalogEntry, ...],
    ]:
        """Return ranked entries selected from the authoritative registry."""
        query_filter = CatalogFilterText.from_request(query)
        library_filter = CatalogFilterText.from_request(library)
        metadata_by_id = self._all_metadata(
            status_callback=status_callback,
            cancellation=cancellation,
        )
        projections = self._search_projections(
            metadata_by_id,
            status_callback=status_callback,
            cancellation=cancellation,
        )
        candidates = []
        catalog_entries = []
        for projection in projections:
            entry = projection.compact_entry if compact_signatures else projection.entry
            catalog_entries.append(entry)
            if not library_filter.accepts_library_or_tag(
                entry.library,
                entry.backend_tags,
            ):
                continue
            match = query_filter.search_match(
                entry,
                projection.metadata,
                projection.parameters,
            )
            if not match.matched:
                continue
            candidates.append(CatalogSearchCandidate(match.rank, match.score, entry))
        matching_entries = tuple(
            (
                candidate.entry
                for candidate in sorted(
                    candidates, key=lambda candidate: candidate.sort_key
                )
            )
        )
        return tuple(catalog_entries), matching_entries

    def _search_projections(
        self,
        metadata_by_id: dict[str, FunctionMetadata],
        *,
        status_callback: Callable[[str], None],
        cancellation: OperationCancellation | None = None,
    ) -> tuple[CatalogSearchProjection, ...]:
        """Project a registry revision once and reuse it across text queries."""

        with self._state_lock:
            if metadata_by_id is not self._projection_metadata:
                self._projection_metadata = metadata_by_id
                self._projections = None
            cached = self._projections
            if cached is not None:
                return cached
        status_callback("Projecting function metadata for the execution endpoint")
        projections = []
        for function_id, metadata in sorted(metadata_by_id.items()):
            if cancellation is not None and cancellation.requested():
                raise CancelledError
            contract = CallableContract.from_callable(metadata.func)
            signature = PARAMETER_DOCUMENTATION_POLICY.visible_signature(
                metadata.func, contract
            )
            entry = self._entry(
                function_id, metadata, FullSignature, FullSummary,
                contract=contract, visible_signature=signature,
            )
            projections.append(
                CatalogSearchProjection(
                    metadata=metadata,
                    entry=entry,
                    parameters=PARAMETER_DOCUMENTATION_POLICY.parameter_specs(
                        metadata.func,
                        contract,
                    ),
                    compact_entry=entry.with_compact_presentation(
                        signature=CompactSignature.render(signature, entry.name),
                        summary_view=CompactSummary,
                    ),
                )
            )
        if cancellation is not None and cancellation.requested():
            raise CancelledError
        projected = tuple(projections)
        with self._state_lock:
            if metadata_by_id is self._projection_metadata:
                self._projections = projected
        return projected

    def get(
        self,
        function_id: str,
        *,
        max_doc_chars: int | None = DEFAULT_FUNCTION_DETAIL_DOC_CHARS,
        compact_signature: bool = True,
    ) -> FunctionDetail:
        metadata = self._metadata(function_id)
        func = metadata.func
        contract = CallableContract.from_callable(func)
        # Owner resolution completes any declaration-projected callable help
        # before this immutable detail snapshot is assembled.
        runtime_contract = _runtime_contract_summary(func, contract)
        doc = PARAMETER_DOCUMENTATION_POLICY.detail_doc(
            func, metadata.doc or "", contract
        )
        if doc is None:
            bounded_doc, doc_truncated, effective_max_doc_chars = (
                None,
                False,
                max_doc_chars,
            )
        elif max_doc_chars is None:
            bounded_doc, doc_truncated, effective_max_doc_chars = (doc, False, None)
        else:
            bounded_doc, doc_truncated, effective_max_doc_chars = _bounded_detail_doc(
                doc, max_doc_chars=max_doc_chars
            )
        return FunctionDetail(
            schema_version=SCHEMA_VERSION,
            entry=self._entry(
                function_id,
                metadata,
                signature_view=(
                    CompactSignature if compact_signature else FullSignature
                ),
                summary_view=CompactSummary,
                contract=contract,
            ),
            parameters=PARAMETER_DOCUMENTATION_POLICY.parameter_specs(func, contract),
            doc=bounded_doc,
            runtime_contract=runtime_contract,
            doc_truncated=doc_truncated,
            doc_chars=len(doc or ""),
            max_doc_chars=effective_max_doc_chars,
        )

    def _function_id_for_import_path(self, requested_import_path: str) -> str | None:
        for function_id, metadata in sorted(self._all_metadata().items()):
            if requested_import_path in _import_path_candidates(function_id, metadata):
                return function_id
        return None

    def resolve(self, function_id: str) -> Callable:
        return self._metadata(function_id).func

    def reference(self, function_id: str) -> FunctionReference:
        """Return the exact compiler reference owned by one catalog declaration."""


        return FunctionReferenceTransportAuthority.function_reference(
            self._metadata(function_id).func
        )

    def require_revision(self, revision: str) -> None:
        """Fail unless ``revision`` names current endpoint callable membership."""

        if revision != self.catalog(compact_signatures=True).revision:
            raise ValueError(
                "The execution server function catalog changed after it was read. "
                "Refresh the catalog before selecting a function."
            )

    def function_ids_for_callables(
        self, functions: tuple[Callable, ...]
    ) -> tuple[str, ...]:
        metadata_by_id = self._all_metadata()
        return tuple(
            (self._function_id_for_callable(func, metadata_by_id) for func in functions)
        )

    @classmethod
    def _function_id_for_callable(
        cls, func: Callable, metadata_by_id: dict[str, FunctionMetadata]
    ) -> str:
        identity_matches = tuple(
            (
                function_id
                for function_id, metadata in metadata_by_id.items()
                if metadata.func is func
            )
        )
        if len(identity_matches) == 1:
            return identity_matches[0]
        semantic_matches = tuple(
            (
                function_id
                for function_id, metadata in metadata_by_id.items()
                if cls._metadata_matches_callable(metadata, func)
            )
        )
        if len(semantic_matches) == 1:
            return semantic_matches[0]
        if not semantic_matches:
            raise UnknownFunctionIdError(func.__name__)
        raise ValueError(
            f"Registered callable {func.__module__}.{func.__name__} matched multiple function ids: {semantic_matches!r}"
        )

    @staticmethod
    def _metadata_matches_callable(metadata: FunctionMetadata, func: Callable) -> bool:
        if metadata.module != func.__module__:
            return False
        return metadata.name == func.__name__ or metadata.original_name == func.__name__

    def _all_metadata(
        self,
        *,
        status_callback: Callable[[str], None] | None = None,
        cancellation: OperationCancellation | None = None,
    ) -> dict[str, FunctionMetadata]:

        synchronize_custom_function_sources()
        return RegistryService.get_all_functions_with_metadata(
            status_callback=status_callback,
            cancellation=cancellation,
        )

    def _metadata(self, function_id: str) -> FunctionMetadata:
        try:
            return self._all_metadata()[function_id]
        except KeyError as exc:
            raise UnknownFunctionIdError(function_id) from exc

    def _entry(
        self,
        function_id: str,
        metadata: FunctionMetadata,
        signature_view: type[SignatureView] = FullSignature,
        summary_view: type[SummaryView] = FullSummary,
        contract: CallableContract | None = None,
        visible_signature: inspect.Signature | None = None,
    ) -> FunctionCatalogEntry:
        name = _metadata_display_name(function_id, metadata)
        module = _metadata_module(metadata)
        library = metadata.get_registry_name()
        callable_contract = contract or CallableContract.from_callable(metadata.func)
        if visible_signature is None:
            visible_signature = PARAMETER_DOCUMENTATION_POLICY.visible_signature(
                metadata.func, callable_contract
            )
        signature = signature_view.render(visible_signature, name)
        summary = PARAMETER_DOCUMENTATION_POLICY.summary(
            metadata.func, metadata.doc or "", summary_view, callable_contract
        )
        tags = metadata.tags
        backend_tags: tuple[str, ...]
        if tags is None:
            backend_tags = ()
        else:
            backend_tags = tuple((str(tag) for tag in tags))
        return FunctionCatalogEntry(
            function_id=function_id,
            name=name,
            module=module,
            library=library,
            import_path=_import_path(module, name),
            signature=signature,
            summary=summary,
            backend_tags=backend_tags,
        )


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
