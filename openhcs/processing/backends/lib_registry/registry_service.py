"""
Registry Service - Clean function discovery and metadata access.

Provides unified access to all registry implementations with automatic discovery.
Follows OpenHCS generic solution principle - automatically adapts to new registries.
"""

from __future__ import annotations

import gc
import inspect
import logging
import os
import subprocess
import sys
import tempfile
import threading
from collections.abc import Callable
from concurrent.futures import CancelledError
from typing import TYPE_CHECKING, Dict, Optional

from arraybridge.libraries import ArrayLibrary
from objectstate import LazyDataclassFactory
from python_introspect import SignatureAnalyzer
from zmqruntime.process_launch import BackgroundProcessLaunchPolicy
from zmqruntime import OperationCancellation
from zmqruntime.client import endpoint_process

from openhcs.core.callable.callable_contract import CallableProjection
from openhcs.core.callable.function_reference import ResolvedRegistryFunction
from openhcs.core.callable.processing_preparation import (
    CallablePreparation,
    PreparationCacheBatch,
)
from openhcs.runtime.runtime_util.import_authority import OpenHCSRuntimeImportAuthority
from openhcs.utils.environment import OpenHCSProcessEnvironment

from openhcs.processing.backends.lib_registry.unified_registry import (
    LIBRARY_REGISTRIES,
    FunctionMetadata,
    LibraryRegistryBase,
)

from openhcs.core.callable.callable_declarations import CallableImportIdentity
from openhcs.core.callable.function_reference import RegistryFunctionReference
logger = logging.getLogger(__name__)


RegistryPreparationCallback = Callable[[str], None]


class RegistryService:
    """
    Clean service for registry discovery and function metadata access.

    Automatically discovers all registry implementations and provides
    unified access to their functions with caching.
    """

    _metadata_cache: Optional[Dict[str, FunctionMetadata]] = None
    _registry_instances: tuple[LibraryRegistryBase, ...] | None = None
    _resolved_reference_callables: Dict[
        tuple[str, "CallableImportIdentity", str | None], ResolvedRegistryFunction
    ] = {}
    _registry_inventory_lock = threading.RLock()
    _startup_heap_prepared = False
    _startup_heap_frozen = False

    @classmethod
    def freeze_prepared_catalog_once(cls) -> None:
        """Exclude the prepared startup graph from later cyclic collections.

        Only endpoint startup calls this boundary. After declaration retirement
        or shutdown releases the graph, it must never capture subsequent jobs.
        Catalog and custom-source locks follow the existing inventory-first
        order; retirement needs only the source lifecycle lock.
        """
        from openhcs.processing.custom_functions.runtime_registry import (
            CustomFunctionRuntimeRegistry,
        )

        with cls._registry_inventory_lock, CustomFunctionRuntimeRegistry.lifecycle():
            if cls._startup_heap_prepared:
                return
            gc.collect()
            gc.freeze()
            cls._startup_heap_prepared = True
            cls._startup_heap_frozen = True

    @classmethod
    def release_prepared_catalog(cls) -> None:
        """Thaw before a captured source graph or endpoint is retired.

        Custom declaration mutations already hold this reentrant lifecycle
        lock. Do not acquire the inventory lock here and reverse its order.
        Ordinary GC remains enabled throughout both lifecycle operations.
        """
        from openhcs.processing.custom_functions.runtime_registry import (
            CustomFunctionRuntimeRegistry,
        )

        with CustomFunctionRuntimeRegistry.lifecycle():
            if cls._startup_heap_frozen:
                gc.unfreeze()
                cls._startup_heap_frozen = False

    @classmethod
    def _registry_type_for_name(cls, registry_name: str):
        """Resolve one library registry without importing unrelated backend registries."""

        registry_type = dict.get(LIBRARY_REGISTRIES, registry_name)
        if registry_type is not None:
            return registry_type

        import importlib.abc
        import importlib.util

        from openhcs.processing.backends.lib_registry.openhcs_registry import (
            _CatalogDeclarationSourceSelection,
            _parsed_source,
        )

        def eligible(module_name: str) -> bool:
            spec = importlib.util.find_spec(module_name)
            if spec is None or not isinstance(spec.loader, importlib.abc.InspectLoader):
                return True
            source = spec.loader.get_source(module_name)
            if source is None:
                return True
            selection = _CatalogDeclarationSourceSelection(
                frozenset((registry_name,)),
                ("_registry_name",),
                str,
            )
            selection.visit(_parsed_source(source, spec.origin or module_name))
            return selection.selected

        LIBRARY_REGISTRIES.discover_matching(eligible)
        registry_type = dict.get(LIBRARY_REGISTRIES, registry_name)
        if registry_type is not None:
            return registry_type
        return LIBRARY_REGISTRIES.get(registry_name)

    @classmethod
    def metadata_for_canonical_key(cls, function_id: str) -> FunctionMetadata:
        """Ask the original registry declaration to resolve one public identity."""

        registry_name, separator, name = function_id.partition(":")
        registry_type = (
            cls._registry_type_for_name(registry_name)
            if separator and name
            else None
        )
        claims = () if registry_type is None else tuple(
            registry_type._canonical_metadata_claims(function_id)
        )
        for metadata in claims:
            if metadata.composite_key != function_id:
                raise ValueError(
                    f"Canonical function {function_id!r} contradicts declaration "
                    f"{metadata.composite_key!r}."
                )
            metadata.require_current_declaration()
        if not claims:
            raise KeyError(f"Unknown canonical function ID {function_id!r}.")
        first = claims[0]
        if any(
            metadata.import_identity != first.import_identity
            or inspect.unwrap(metadata.func) is not inspect.unwrap(first.func)
            for metadata in claims[1:]
        ):
            raise ValueError(f"Canonical function {function_id!r} has ambiguous owners.")
        return first

    @classmethod
    def get_all_functions_with_metadata(
        cls,
        *,
        status_callback: RegistryPreparationCallback | None = None,
        cancellation: OperationCancellation | None = None,
    ) -> Dict[str, FunctionMetadata]:
        """Get unified metadata for all functions from all registries."""
        with cls._registry_inventory_lock:
            if cls._metadata_cache is not None:
                logger.debug(
                    f"🎯 REGISTRY SERVICE: Using cached metadata ({len(cls._metadata_cache)} functions)"
                )
                return cls._metadata_cache

            emit_status = status_callback or logger.debug
            emit_status("Loading cached function catalog")
            registry_instances = cls._available_registry_instances()
            cached_functions = cls._load_valid_persistent_catalog(registry_instances)
            if cached_functions is None:
                cls.prepare_persistent_catalog(
                    status_callback=emit_status,
                    cancellation=cancellation,
                )
                emit_status("Loading the prepared function catalog")
                cached_functions = cls._load_valid_persistent_catalog(
                    registry_instances
                )
            if cached_functions is None:
                raise RuntimeError(
                    "Function registry preparation completed without producing a valid "
                    "persistent catalog."
                )
            cls._metadata_cache = cached_functions
            emit_status(f"Function catalog ready ({len(cached_functions)} functions)")
            return cached_functions

    @classmethod
    def cached_metadata_snapshot(cls) -> Dict[str, FunctionMetadata]:
        """Return already-projected metadata without initiating preparation."""

        with cls._registry_inventory_lock:
            return {} if cls._metadata_cache is None else dict(cls._metadata_cache)

    @classmethod
    def prepare_in_current_process(
        cls, *, status_callback: RegistryPreparationCallback | None = None
    ) -> Dict[str, FunctionMetadata]:
        """Prepare registered declarations before publishing execution readiness."""

        emit_status = status_callback or logger.debug
        emit_status("Discovering registered callables")
        if cls._metadata_cache is None:
            cls._metadata_cache = cls._metadata_from_instances(
                cls._available_registry_instances()
            )
        callables = tuple(dict.fromkeys(
            target
            for metadata in cls._metadata_cache.values()
            for target in CallableProjection.from_callable(metadata.func).prepare_targets()
        ))
        emit_status("Preparing registered kernel caches")
        PreparationCacheBatch.from_callables(callables).populate_child_caches(
            max_workers=os.cpu_count() or 1,
            status_callback=emit_status,
        )
        CallablePreparation.prepare_for_serving(callables, emit_status)
        emit_status("Resolving prepared callable signatures")
        for func in callables:
            CallableProjection.from_callable(func).warm_canonical_signature()
        emit_status("Preparing registered configuration source declarations")
        SignatureAnalyzer.prepare_dataclass_declarations(
            declaration
            for pair in LazyDataclassFactory.registered_type_pairs()
            for declaration in pair
        )
        emit_status(f"Registered kernels ready ({len(callables)} callables)")
        emit_status(f"Function catalog ready ({len(cls._metadata_cache)} callables)")
        return cls._metadata_cache

    @classmethod
    def _load_valid_persistent_catalog(
        cls,
        registry_instances: list[LibraryRegistryBase] | None = None,
    ) -> Optional[Dict[str, FunctionMetadata]]:
        """Load every available registry only when all persistent caches are valid."""

        if registry_instances is None:
            registry_instances = cls._available_registry_instances()
        for registry_instance in registry_instances:
            if registry_instance.load_cached_functions() is None:
                return None
        return cls._metadata_from_instances(registry_instances)

    @classmethod
    def _available_registry_instances(cls) -> list[LibraryRegistryBase]:
        """Return the stable nominal registry inventory for this process."""

        with cls._registry_inventory_lock:
            if cls._registry_instances is not None:
                return list(cls._registry_instances)

            registry_instances = cls._discover_available_registry_instances()
            cls._registry_instances = tuple(registry_instances)
            return list(cls._registry_instances)

    @classmethod
    def _discover_available_registry_instances(cls) -> list[LibraryRegistryBase]:
        """Prove each registry once before admitting it to the catalog."""

        registry_instances: list[LibraryRegistryBase] = []
        registry_classes = list(LIBRARY_REGISTRIES.values())
        logger.debug(
            f"🎯 REGISTRY SERVICE: Found {len(registry_classes)} registered library registries"
        )

        for registry_class in registry_classes:
            if _cpu_only_mode_enabled() and not registry_class.supports_cpu_only():
                logger.info(
                    "CPU-only registry discovery skipping %s",
                    registry_class.__name__,
                )
                continue
            try:
                registry_instance = registry_class()
                if not registry_instance.is_available_for_catalog():
                    logger.warning(
                        "Library %s not available, skipping",
                        registry_instance.library_name,
                    )
                    continue
                registry_instances.append(registry_instance)
            except Exception as exc:
                logger.warning(
                    "Failed to load registry %s: %s",
                    registry_class.__name__,
                    exc,
                )
        return registry_instances

    @classmethod
    def _metadata_from_instances(
        cls,
        registry_instances: list[LibraryRegistryBase],
    ) -> Dict[str, FunctionMetadata]:
        """Project registry-owned declarations into the unified lookup."""

        all_functions = {}
        for registry_instance in registry_instances:
            logger.debug(
                "🎯 REGISTRY SERVICE: Calling load_or_discover_functions for %s",
                registry_instance.library_name,
            )
            functions = registry_instance.load_or_discover_functions()
            logger.debug(
                "🎯 REGISTRY SERVICE: Retrieved %d %s functions",
                len(functions),
                registry_instance.library_name,
            )

            # Use composite keys to prevent function name collisions between backends
            # Format: "backend:function_name" (e.g., "torch:stack_percentile_normalize")
            for metadata in functions.values():
                all_functions[metadata.composite_key] = metadata

        logger.info(f"Total functions discovered: {len(all_functions)}")
        return all_functions

    @classmethod
    def prepare_persistent_catalog(
        cls,
        *,
        status_callback: RegistryPreparationCallback | None = None,
        cancellation: OperationCancellation | None = None,
    ) -> None:
        """Prepare registered declarations in a dedicated interpreter main thread."""

        if cancellation is not None and cancellation.requested():
            raise CancelledError
        status_callback = status_callback or logger.debug
        status_callback("Preparing function catalog and declared kernels")

        policy = BackgroundProcessLaunchPolicy.current(detached=False)
        command = (
            policy.python_executable(sys.executable),
            *OpenHCSRuntimeImportAuthority.current().module_process_arguments(
                "openhcs.runtime.zmq.zmq_execution_server_launcher"
            ),
            "--prepare-capabilities",
            "--log-level",
            "WARNING",
        )
        with tempfile.TemporaryFile(mode="w+", encoding="utf-8") as output:
            process = subprocess.Popen(
                command,
                stdout=output,
                stderr=subprocess.STDOUT,
                text=True,
                env=ArrayLibrary.child_environment(),
                **policy.popen_arguments(),
            )
            owned_process = endpoint_process(process)
            try:
                process_exit = owned_process.wait_for_exit(0.1)
                while process_exit is None:
                    if cancellation is not None and cancellation.requested():
                        raise CancelledError
                    process_exit = owned_process.wait_for_exit(0.1)
            except BaseException:
                if owned_process.is_alive():
                    owned_process.stop()
                raise
            output.seek(0)
            detail = output.read().strip()
        if process_exit.returncode != 0:
            raise RuntimeError(
                "Function registry preparation process failed"
                + (f": {detail[-4000:]}" if detail else ".")
            )

    @classmethod
    def metadata_for_callable(
        cls,
        func: Callable,
    ) -> tuple[str, FunctionMetadata] | None:
        """Return a registry projection, preparing the catalog only as fallback."""

        local = cls.declared_metadata_for_callable(func)
        if local is not None:
            return local
        declared = inspect.unwrap(func)
        for composite_key, metadata in cls.get_all_functions_with_metadata().items():
            if inspect.unwrap(metadata.func) is declared:
                return composite_key, metadata
        return None

    @classmethod
    def declared_metadata_for_callable(
        cls,
        func: Callable,
    ) -> tuple[str, FunctionMetadata] | None:
        """Return cached or declaration-local metadata without catalog preparation.

        Registry wrappers preserve their declaration through ``__wrapped__``.
        Comparing that nominal callable identity keeps transport code blind to
        library names, generated registry keys, and module naming conventions.
        """

        declared = inspect.unwrap(func)
        cached_metadata = cls._metadata_cache
        if cached_metadata is not None:
            for composite_key, metadata in cached_metadata.items():
                if inspect.unwrap(metadata.func) is declared:
                    return composite_key, metadata

        local_metadata = cls._metadata_from_declared_owner(func)
        if local_metadata is not None:
            return local_metadata.composite_key, local_metadata

        return None

    @staticmethod
    def _metadata_from_declared_owner(func: Callable) -> FunctionMetadata | None:
        """Project one callable from a registry's declaration-local authority."""

        declared = inspect.unwrap(func)
        for registry_type in LibraryRegistryBase.loaded_registry_types():
            metadata = registry_type.metadata_for_declared_callable(func)
            if metadata is not None and inspect.unwrap(metadata.func) is declared:
                return metadata
        return None

    @classmethod
    def registered_callable(cls, func: Callable) -> Callable:
        """Project a declaration onto its registered runtime owner when present."""

        if cls.resolved_reference_for_callable(func) is not None:
            return func
        declared = inspect.unwrap(func)
        cached_metadata = cls._metadata_cache
        if cached_metadata is not None:
            for metadata in cached_metadata.values():
                if inspect.unwrap(metadata.func) is declared:
                    return metadata.func

        local_metadata = cls._metadata_from_declared_owner(func)
        if local_metadata is not None:
            return local_metadata.func

        return func

    @classmethod
    def resolved_reference_for_callable(
        cls, func: Callable
    ) -> RegistryFunctionReference | None:
        """Recover the exact owner of a locally reconstructed registry wrapper."""

        with cls._registry_inventory_lock:
            return next(
                (
                    projection.reference
                    for projection in cls._resolved_reference_callables.values()
                    if projection.func is func
                ),
                None,
            )

    @classmethod
    def resolve_function_reference(
        cls,
        reference: RegistryFunctionReference,
    ) -> Callable:
        """Resolve one transported callable without preparing the global catalogue."""

        cache_key = (
            reference.composite_key,
            reference.import_identity,
            reference.declaration_revision,
        )
        with cls._registry_inventory_lock:
            cached = cls._resolved_reference_callables.get(cache_key)
            if cached is not None:
                return reference.require_current_declaration(cached.func)
            catalog_metadata = (
                None
                if cls._metadata_cache is None
                else cls._metadata_cache.get(reference.composite_key)
            )
            if catalog_metadata is not None:
                cls._validate_reference_metadata(reference, catalog_metadata)
                resolved = reference.require_current_declaration(catalog_metadata.func)
                cls._resolved_reference_callables[cache_key] = ResolvedRegistryFunction(
                    reference, resolved
                )
                return resolved

        try:
            registry_type = LIBRARY_REGISTRIES[reference.registry_name]
        except KeyError as exc:
            raise RuntimeError(
                f"Function registry {reference.registry_name!r} is unavailable."
            ) from exc

        from openhcs.core.callable.function_reference import (
            FunctionReferenceTransportAuthority,
        )

        declared = FunctionReferenceTransportAuthority.importable_function(
            reference.original_module,
            reference.function_name,
        )
        if not callable(declared):
            raise RuntimeError(
                f"Function {reference.original_module}.{reference.function_name} "
                "is not importable in this process."
            )
        declared = reference.require_current_declaration(declared)

        registry = registry_type()
        cls._require_declared_callable_composite_key(
            registry,
            declared,
            reference.composite_key,
        )
        contract = reference.declaration.processing_contract
        if contract is None:
            metadata = registry.metadata_for_declared_callable(declared)
            if metadata is None:
                raise RuntimeError(
                    f"Function {reference.composite_key!r} has no transported "
                    "processing contract."
                )
            resolved = metadata.func
        else:
            resolved = registry.reconstruct_cached_callable(declared, contract)

        with cls._registry_inventory_lock:
            resolved = reference.require_current_declaration(resolved)
            cls._resolved_reference_callables[cache_key] = ResolvedRegistryFunction(
                reference, resolved
            )
        return resolved

    @staticmethod
    def _require_declared_callable_composite_key(
        registry: LibraryRegistryBase,
        func: Callable,
        composite_key: str,
    ) -> None:
        """Validate a transported key against its original declaration inventory."""

        declared_keys = registry.composite_keys_for_declared_callable(func)
        if composite_key not in declared_keys:
            raise RuntimeError(
                f"Function reference {composite_key!r} contradicts "
                f"declaration-owned identity candidates {declared_keys!r}."
            )

    @staticmethod
    def _validate_reference_metadata(
        reference: RegistryFunctionReference,
        metadata: FunctionMetadata,
    ) -> None:
        """Reject transported identity fields that contradict catalog authority."""

        if metadata.composite_key != reference.composite_key:
            raise RuntimeError(
                f"Catalog metadata {metadata.composite_key!r} does not match "
                f"reference {reference.composite_key!r}."
            )
        if metadata.import_identity != reference.import_identity:
            raise RuntimeError(
                f"Function reference import identity "
                f"{reference.import_identity.import_path!r} contradicts canonical "
                f"identity {metadata.import_identity.import_path!r}."
            )

    @classmethod
    def clear_metadata_cache(cls) -> None:
        """Clear cached metadata to force re-discovery."""
        with cls._registry_inventory_lock:
            cls.release_prepared_catalog()
            cls._metadata_cache = None
            cls._registry_instances = None
            cls._resolved_reference_callables.clear()
        logger.info("Registry metadata cache cleared")


def _cpu_only_mode_enabled() -> bool:
    return OpenHCSProcessEnvironment.cpu_only_mode()
