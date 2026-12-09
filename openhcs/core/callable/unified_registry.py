"""
Unified registry base class for external library function registration.

This module provides a common base class that eliminates ~70% of code duplication
across library registries (pyclesperanto, scikit-image, cupy, etc.) while enforcing
consistent behavior and making it impossible to skip dynamic testing or hardcode
function lists.

Key Benefits:
- Eliminates ~1000+ lines of duplicated code
- Enforces consistent testing and registration patterns
- Makes adding new libraries trivial (60-120 lines vs 350-400)
- Centralizes bug fixes and improvements
- Type-safe abstract interface prevents shortcuts

Architecture:
- LibraryRegistryBase: Abstract base class with common functionality
- Dimension error adapter factory for consistent error handling
- Integrated caching system using existing cache_utils.py patterns
"""

from __future__ import annotations

import hashlib
import importlib
import inspect
import json
import logging
import os
import time
import numpy as np
from abc import ABC, abstractmethod
from collections.abc import Iterator, Mapping
from dataclasses import dataclass, field
from enum import Enum
from pathlib import Path
from typing import (
    Any,
    Callable,
    Dict,
    List,
    Optional,
    Tuple,
)

from arraypipe.callable.function_contract_metadata import FunctionContractAttribute
from metaclass_registry import AutoRegisterMeta, LazyDiscoveryDict, RegistryConfig
from polystore import atomic_write_json

from arraybridge.types import MemoryType
from openhcs.core.callable.callable_contract import CallableContract
from openhcs.core.callable.callable_declarations import CallableImportIdentity
from openhcs.core.callable.callable_decorators import attach_callable_contract_metadata
from openhcs.core.callable.library_contract_call import LibraryContractCall
from openhcs.core.callable.processing_contracts import ProcessingContract
from openhcs.core.config.pipeline_config import runtime_config_parameter
from arraypipe.application import Application

logger = logging.getLogger(__name__)


def _registry_runtime_parameter_exclusions(
    signature: inspect.Signature,
    parameter_names: tuple[str, ...],
) -> tuple[str, ...]:
    """Return registry-owned injected parameter names present in a signature."""
    return tuple(
        parameter_name
        for parameter_name in parameter_names
        if parameter_name in signature.parameters
    )


def _set_registry_runtime_parameter_exclusions(
    target: object,
    signature: inspect.Signature,
    parameter_names: tuple[str, ...],
    *,
    source: object | None = None,
) -> None:
    """Merge registry-owned injected parameter names into analysis exclusions."""
    from python_introspect import add_parameter_exclusions, parameter_exclusions

    source_exclusions = () if source is None else parameter_exclusions(source)
    add_parameter_exclusions(
        target,
        (
            *source_exclusions,
            *_registry_runtime_parameter_exclusions(signature, parameter_names),
        ),
    )


# Enums for OpenHCS principle compliance (replace magic strings)
class ModuleFilterComponents(Enum):
    """Components to filter out when generating tags from module paths."""

    BACKENDS = "backends"
    PROCESSING = "processing"
    OPENHCS = "openhcs"

    @classmethod
    def should_skip(cls, component: str) -> bool:
        """Check if component should be skipped in tag generation."""
        return any(component == item.value for item in cls)


@dataclass(frozen=True)
class FunctionMetadata:
    """Clean metadata with no library-specific leakage."""

    # Core fields only
    name: str
    func: Callable
    contract: type[ProcessingContract]
    registry: LibraryRegistryBase  # Reference to the registry that registered this function - REQUIRED
    module: str = ""
    doc: str = ""
    tags: List[str] = field(default_factory=list)
    original_name: str = ""  # Original function name for cache reconstruction
    memory_type: str | None = None

    @property
    def composite_key(self) -> str:
        """Return this function's registry-owned transport identity."""

        return f"{self.registry.library_name}:{self.name}"

    def require_current_declaration(self) -> None:
        """Validate declaration lifetimes specialized by metadata owners."""

    @classmethod
    def from_cache_entry(
        cls,
        name: str,
        cached_data: dict,
        func: Callable,
        contract: type[ProcessingContract],
        registry: LibraryRegistryBase,
    ) -> FunctionMetadata:
        """Reconstruct from a cache entry, deriving fields from the dataclass."""
        return cls(
            name=name,
            func=func,
            contract=contract,
            registry=registry,
            module=cached_data.get("module", ""),
            doc=cached_data.get("doc", ""),
            tags=cached_data.get("tags", []),
            original_name=cached_data.get("original_name", name),
            memory_type=cached_data.get("memory_type", registry.get_memory_type()),
        )

    @property
    def display_name(self) -> str:
        """Human-readable function name for catalogs and selectors."""
        if self.original_name:
            return self.original_name
        return self.name

    @property
    def import_identity(self):
        """Return the registry-owned public import identity."""


        declared = inspect.unwrap(self.func)
        return CallableImportIdentity(
            module_name=self.module or declared.__module__,
            function_name=self.original_name or declared.__name__,
        )

    def get_memory_type(self) -> str | None:
        """
        Get the actual memory type (backend), if the function consumes arrays.

        Returns the memory type recorded at metadata creation time, otherwise
        the registry-level memory type for older cache entries.

        Returns:
            Memory type string (e.g., "cupy", "numpy", "torch",
            "pyclesperanto"), or ``None`` for dataset-scoped functions that do
            not consume image arrays.
        """
        if self.memory_type is not None:
            return self.memory_type
        return self.registry.get_memory_type()

    def get_registry_name(self) -> str:
        """
        Get the registry name that registered this function.

        Returns:
            Registry name string (e.g., "openhcs", "skimage", "cupy", "pyclesperanto")
        """
        return self.registry.library_name


@dataclass(frozen=True)
class _RegistryCacheFile:
    cache_version: str | None = None
    library_version: str = "unknown"
    discovery_signature: str | None = None
    timestamp: float = 0.0
    functions: dict[str, dict[str, Any]] = field(default_factory=dict)

    @classmethod
    def from_mapping(cls, cache_data: dict[str, Any]) -> _RegistryCacheFile:
        return cls(
            cache_version=cache_data.get("cache_version"),
            library_version=cache_data.get("library_version", "unknown"),
            discovery_signature=cache_data.get("discovery_signature"),
            timestamp=cache_data.get("timestamp", 0),
            functions=cache_data.get("functions", {}),
        )


class LibraryRegistryBase(ABC, metaclass=AutoRegisterMeta):
    """ABC for declared library registries.

    Catalog projection, cache identity and runtime contracts live on this owner.

    Registry auto-created and stored as LibraryRegistryBase.__registry__.
    Subclasses auto-register by setting _registry_name class attribute.
    """

    __registry_config__ = RegistryConfig(
        registry_dict=LazyDiscoveryDict(),
        key_attribute="_registry_name",
        skip_if_no_key=True,
        registry_name="library registry",
        discovery_package="openhcs.processing.backends.lib_registry",
        discovery_recursive=False,
    )

    _registry_name: Optional[str] = (
        None  # Override in subclasses (e.g., 'pyclesperanto', 'cupy')
    )

    # Common exclusions across all libraries
    COMMON_EXCLUSIONS = {
        "imread",
        "imsave",
        "load",
        "save",
        "read",
        "write",
        "show",
        "imshow",
        "plot",
        "display",
        "view",
        "visualize",
        "info",
        "help",
        "version",
        "test",
        "benchmark",
    }
    EXCLUSIONS = COMMON_EXCLUSIONS
    CACHE_FORMAT_VERSION = "1.2"

    # Abstract class attributes - each implementation must define these
    MODULES_TO_SCAN: List[str]
    MEMORY_TYPE: (
        str  # Memory type string value (e.g., "pyclesperanto", "cupy", "numpy")
    )
    FLOAT_DTYPE: Any = np.float32  # Library-specific float32 type (np.float32, cp.float32, etc.)

    @classmethod
    def loaded_registry_types(cls) -> tuple[type[LibraryRegistryBase], ...]:
        """Return registry owners already declared in this process."""

        return tuple(dict.values(cls.__registry__))

    @classmethod
    def supports_cpu_only(cls) -> bool:
        """Return whether this registry's declared memory type is CPU-safe."""

        return cls.MEMORY_TYPE in (None, MemoryType.NUMPY.value)

    def __init__(self, library_name: str):
        """
        Initialize registry for a specific library.

        Args:
            library_name: Name of the library (e.g., "pyclesperanto", "skimage")
        """
        self.library_name = library_name
        self._cache_path = Application.active().xdg_paths().cache_file(f"{library_name}_function_metadata.json")
        self._library_warmed = False
        self._function_metadata_cache: Optional[Dict[str, FunctionMetadata]] = None
        self._function_metadata_cache_signature: str | None = None

    # ===== ESSENTIAL ABC METHODS =====

    # ===== LIBRARY IDENTIFICATION =====
    @abstractmethod
    def get_library_version(self) -> str:
        """Get library version for cache validation."""

    @abstractmethod
    def is_library_available(self) -> bool:
        """Check if the library is available for import."""

    def is_available_for_catalog(self) -> bool:
        """Return whether this registry can participate in catalog discovery.

        Import presence alone is not sufficient for runtimes such as CUDA: an
        installed package can still be unusable when a catalog submodule's
        native libraries or device runtime are unavailable.  The registry
        declaration owns that proof so every catalog reader selects the same
        registry set.
        """

        if not self.is_library_available():
            return False
        self._ensure_library_warmed()
        self.get_modules_to_scan()
        return True

    # ===== FUNCTION DISCOVERY =====
    def discover_functions(self) -> Dict[str, FunctionMetadata]:
        """Discover and return function metadata for the modules selected by this registry."""
        return self._discover_functions_in_modules(self.get_modules_to_scan())

    @abstractmethod
    def _discover_functions_in_modules(
        self, modules: List[tuple[str, Any]]
    ) -> Dict[str, FunctionMetadata]:
        """Discover and return function metadata from ``modules``."""

    @classmethod
    def metadata_for_declared_callable(
        cls,
        func: Callable,
    ) -> FunctionMetadata | None:
        """Project one declaration without discovering the registry catalog.

        Registries whose declarations carry enough local metadata may override
        this hook. Runtime-tested libraries retain catalog discovery as their
        authority.
        """

        del func
        return None

    @classmethod
    def _canonical_metadata_claims(
        cls,
        function_id: str,
        *,
        catalog_provider: Callable[[bool], Mapping[str, FunctionMetadata]],
        prepare_catalog: bool = True,
    ) -> Iterator[FunctionMetadata]:
        """Supply catalog-owned claims; independent capabilities compose via super."""
        catalog = catalog_provider(prepare_catalog)
        metadata = catalog.get(function_id)
        if metadata is not None:
            yield metadata

    def owns_module(self, module_name: str) -> bool:
        """Whether ``module_name`` lies inside this registry's declared modules."""

        return any(
            module_name == module_pattern
            or module_name.startswith(f"{module_pattern}.")
            for module_pattern in self.get_module_patterns()
        )

    def composite_keys_for_declared_callable(
        self,
        func: Callable,
    ) -> tuple[str, ...]:
        """Derive every catalog key owned by one importable declaration."""

        metadata = type(self).metadata_for_declared_callable(func)
        if metadata is not None:
            return (metadata.composite_key,)

        declared = inspect.unwrap(func)
        if not self.owns_module(declared.__module__):
            return ()

        module_names = (
            "main" if module_name == "" else module_name
            for module_name in self.MODULES_TO_SCAN
        )
        return tuple(
            dict.fromkeys(
                f"{self.library_name}:"
                f"{self._generate_function_name(declared.__name__, module_name)}"
                for module_name in module_names
            )
        )

    # ===== CONTRACT HANDLING =====
    def apply_contract_wrapper(
        self, func: Callable, contract: type[ProcessingContract]
    ) -> Callable:
        """Apply contract wrapper with nominal runtime parameter injection."""
        import inspect
        from functools import wraps

        from python_introspect import (
            Enableable,
            mark_enableable,
            set_signature_analysis_target,
        )


        callable_contract = CallableContract.from_callable(func)
        if callable_contract.execution_scope.spans_dataset:
            original_sig = inspect.signature(func, eval_str=True)
            enabled_parameter = Enableable.parameter()
            parameters = list(original_sig.parameters.values())
            if enabled_parameter.name not in original_sig.parameters:
                insert_index = next(
                    (
                        index
                        for index, parameter in enumerate(parameters)
                        if parameter.kind is inspect.Parameter.VAR_KEYWORD
                    ),
                    len(parameters),
                )
                parameters.insert(insert_index, enabled_parameter)

            @wraps(func)
            def dataset_scoped_wrapper(*args, **kwargs):
                return func(*args, **Enableable.without_parameter(kwargs))

            dataset_scoped_wrapper.__signature__ = original_sig.replace(parameters=parameters)
            dataset_scoped_wrapper.__annotations__ = inspect.get_annotations(
                func,
                eval_str=False,
            ).copy()
            dataset_scoped_wrapper.__annotations__[enabled_parameter.name] = (
                enabled_parameter.annotation
            )
            set_signature_analysis_target(dataset_scoped_wrapper, func)
            _set_registry_runtime_parameter_exclusions(
                dataset_scoped_wrapper,
                dataset_scoped_wrapper.__signature__,
                (),
                source=func,
            )

            attach_callable_contract_metadata(
                dataset_scoped_wrapper,
                raw_processing_function=func,
            )
            mark_enableable(dataset_scoped_wrapper, enabled_default=True)
            return dataset_scoped_wrapper

        original_sig = inspect.signature(func, eval_str=True)
        allowed_semantic_control_names = (
            contract.injected_semantic_control_parameter_names()
        )
        semantic_control_names = {
            parameter_type.require_parameter_name()
            for parameter_type in ProcessingContract.semantic_control_parameter_types()
        }
        params_to_strip = semantic_control_names - allowed_semantic_control_names
        runtime_config_parameters: list[inspect.Parameter] = []
        public_original_parameters: list[inspect.Parameter] = []
        for parameter in original_sig.parameters.values():
            if parameter.name in params_to_strip:
                continue
            normalized_parameter = runtime_config_parameter(parameter)
            if normalized_parameter is None:
                public_original_parameters.append(parameter)
                continue
            normalized_parameter = normalized_parameter.replace(
                default=normalized_parameter.annotation(),
            )
            runtime_config_parameters.append(normalized_parameter)
            public_original_parameters.append(normalized_parameter)
        public_original_parameters = tuple(public_original_parameters)
        public_sig = original_sig.replace(parameters=public_original_parameters)
        param_names = {p.name for p in public_sig.parameters.values()}

        runtime_parameter_types = contract.injected_runtime_parameter_types()
        runtime_parameter_names = (
            *(parameter.name for parameter in runtime_config_parameters),
            *(
                parameter_type.require_parameter_name()
                for parameter_type in runtime_parameter_types
            ),
        )
        injected_signature_parameters = (
            Enableable.parameter(),
            *(
                parameter_type.parameter()
                for parameter_type in contract.injected_runtime_parameter_types()
            ),
        )

        # Filter out already-existing parameters and declaration-name collisions.
        params_to_add: list[inspect.Parameter] = []
        seen_param_names = set(param_names)
        for parameter in injected_signature_parameters:
            if parameter.name in seen_param_names:
                continue
            params_to_add.append(parameter)
            seen_param_names.add(parameter.name)

        # If nothing to inject, return original function
        if not params_to_add and not params_to_strip and public_sig == original_sig:
            # Still brand the callable as Enableable metadata.

            mark_enableable(func, enabled_default=True)
            attach_callable_contract_metadata(
                func,
                runtime_bound_parameters=runtime_parameter_types,
            )
            _set_registry_runtime_parameter_exclusions(
                func,
                inspect.signature(func),
                runtime_parameter_names,
            )
            return func

        # Build new parameter list (insert before **kwargs)
        new_params = list(public_sig.parameters.values())
        insert_index = next(
            (
                i
                for i, parameter in enumerate(new_params)
                if parameter.kind == inspect.Parameter.VAR_KEYWORD
            ),
            len(new_params),
        )

        for parameter in params_to_add:
            new_params.insert(insert_index, parameter)
            insert_index += 1

        # Create wrapper
        @wraps(func)
        def wrapper(image, *args, **kwargs):
            if params_to_strip:
                kwargs = {
                    name: value
                    for name, value in kwargs.items()
                    if name not in params_to_strip
                }

            # Populate missing wrapper controls with their defaults from the signature
            # This is critical for internal calls between OpenHCS functions where
            # wrapper controls may not be explicitly passed (e.g., create_projection calling max_projection)
            from python_introspect import SignatureAnalyzer

            sig_params = SignatureAnalyzer.analyze(wrapper)
            signature_parameters = (
                *runtime_config_parameters,
                *injected_signature_parameters,
            )
            for parameter in signature_parameters:
                param_name = parameter.name
                if param_name not in kwargs and param_name in sig_params:
                    default_value = sig_params[param_name].default_value
                    if default_value is not inspect.Parameter.empty:
                        kwargs[param_name] = default_value

            # Keep only declared controls that participate in execution.
            execution_parameter_names = (
                frozenset(parameter.name for parameter in runtime_config_parameters)
                | contract.execution_parameter_names()
            )
            params_to_filter = {
                parameter.name
                for parameter in signature_parameters
                if parameter.name not in execution_parameter_names
            }
            filtered_kwargs = {
                k: v for k, v in kwargs.items() if k not in params_to_filter
            }

            return contract.execute(
                LibraryContractCall(func, args), image, filtered_kwargs,
            )

        wrapper.__signature__ = public_sig.replace(parameters=new_params)
        wrapper.__annotations__ = inspect.get_annotations(func, eval_str=False).copy()
        for parameter in (
            *runtime_config_parameters,
            *injected_signature_parameters,
        ):
            wrapper.__annotations__[parameter.name] = parameter.annotation
        set_signature_analysis_target(wrapper, func)
        _set_registry_runtime_parameter_exclusions(
            wrapper,
            wrapper.__signature__,
            runtime_parameter_names,
            source=func,
        )

        # The registry wrapper owns the exact declared or runtime-classified contract.

        processing_contract_key = FunctionContractAttribute.processing_contract
        vars(wrapper)[processing_contract_key] = contract
        attach_callable_contract_metadata(
            wrapper,
            raw_processing_function=func,
            runtime_bound_parameters=runtime_parameter_types,
        )

        # Nominal enable semantics: decorated callables are Enableable.
        # (Enableable is metadata only; enabled remains owned by python_introspect.)
        mark_enableable(wrapper, enabled_default=True)

        return wrapper

    def _get_function_by_name(self, module_path: str, func_name: str):
        """Get function object by module path and name."""
        module = importlib.import_module(module_path)
        try:
            return getattr(module, func_name)
        except AttributeError as exc:
            raise AttributeError(func_name) from exc

    def create_library_adapter(
        self,
        original_func: Callable,
        contract: type[ProcessingContract],
    ) -> Callable:
        """Return the callable shape used before contract wrapping."""
        return original_func

    def reconstruct_cached_callable(
        self,
        func: Callable,
        contract: type[ProcessingContract],
    ) -> Callable:
        """Reconstruct one cached callable through this registry's runtime policy."""

        adapted_func = self.create_library_adapter(func, contract)
        return self.apply_contract_wrapper(adapted_func, contract)

    # ===== LIBRARY WARM-UP HOOK =====
    def _warmup_library(self) -> None:
        """
        Optional hook for registries that need to pre-initialize their library.

        Subclasses can override to run lightweight imports or self-tests that
        ensure required shared libraries are available before discovery begins.
        """
        return

    def _ensure_library_warmed(self) -> None:
        """Ensure library warm-up hook is invoked exactly once."""
        if self._library_warmed:
            return

        try:
            self._warmup_library()
        except Exception as exc:
            logger.warning(f"{self.library_name} warm-up failed: {exc}")
            raise

        self._library_warmed = True

    # ===== CACHING METHODS =====
    def load_or_discover_functions(self) -> Dict[str, FunctionMetadata]:
        """Load functions from cache or discover them if cache is invalid."""
        logger.info(f"🔄 load_or_discover_functions called for {self.library_name}")

        cached_functions = self.load_cached_functions()
        if cached_functions is not None:
            logger.info(
                f"✅ Loaded {len(cached_functions)} {self.library_name} functions from cache"
            )
            return cached_functions

        logger.info(
            f"🔍 Cache miss for {self.library_name} - performing full discovery"
        )
        functions = self.discover_functions()
        self._save_to_cache(functions)
        return self._remember_function_metadata(functions)

    def load_cached_functions(self) -> Optional[Dict[str, FunctionMetadata]]:
        """Load only a valid persistent catalog, without runtime discovery."""

        self._ensure_library_warmed()
        self._prepare_cached_function_inventory()
        discovery_signature = self.get_discovery_signature()
        if (
            self._function_metadata_cache is not None
            and self._function_metadata_cache_signature == discovery_signature
        ):
            return self._function_metadata_cache
        cached_functions = self._load_from_cache()
        if cached_functions is None:
            return None
        return self._remember_function_metadata(cached_functions)

    def _prepare_cached_function_inventory(self) -> None:
        """Prepare the module declaration used to validate cached functions."""

        self.get_modules_to_scan()

    def _remember_function_metadata(
        self,
        functions: Dict[str, FunctionMetadata],
    ) -> Dict[str, FunctionMetadata]:
        """Retain one discovery-signature-specific metadata projection."""

        self._function_metadata_cache = functions
        self._function_metadata_cache_signature = self.get_discovery_signature()
        return functions

    def _load_from_cache(self) -> Optional[Dict[str, FunctionMetadata]]:
        """Load function metadata from cache with validation."""
        cache_path = self.persistent_cache_path()
        logger.debug(f"📂 LOAD FROM CACHE: Checking cache for {self.library_name}")

        if not cache_path.exists():
            logger.debug(f"📂 LOAD FROM CACHE: No cache file exists at {cache_path}")
            return None

        try:
            with open(cache_path, "r") as f:
                cache_data = json.load(f)
        except json.JSONDecodeError:
            logger.warning(f"Corrupt cache file {cache_path}, rebuilding")
            return None

        if "functions" not in cache_data:
            return None

        _decoded_cache_data = _RegistryCacheFile.from_mapping(cache_data)
        if _decoded_cache_data.cache_version != self.CACHE_FORMAT_VERSION:
            logger.info(
                "%s function cache format changed - cache invalid",
                self.library_name,
            )
            return None

        cached_version = _decoded_cache_data.library_version
        current_version = self.get_library_version()
        if cached_version != current_version:
            logger.info(
                f"{self.library_name} version changed ({cached_version} → {current_version}) - cache invalid"
            )
            return None

        cached_signature = _decoded_cache_data.discovery_signature
        current_signature = self.get_discovery_signature()
        if cached_signature != current_signature:
            logger.info(f"{self.library_name} discovery inputs changed - cache invalid")
            return None

        cache_timestamp = _decoded_cache_data.timestamp
        cache_age_days = (time.time() - cache_timestamp) / (24 * 3600)
        if cache_age_days > 7:
            logger.debug(f"Cache is {cache_age_days:.1f} days old - rebuilding")
            return None

        logger.debug(
            f"📂 LOAD FROM CACHE: Loading {len(_decoded_cache_data.functions)} functions for {self.library_name}"
        )

        functions = {}
        for func_name, cached_data in _decoded_cache_data.functions.items():
            original_name = cached_data.get("original_name", func_name)
            try:
                func = self._get_function_by_name(
                    cached_data["module"],
                    original_name,
                )
            except (AttributeError, ImportError, ModuleNotFoundError) as exc:
                logger.warning(
                    "Registry cache entry %s is stale for %s; rebuilding %s cache: %s",
                    func_name,
                    self.library_name,
                    self.library_name,
                    exc,
                )
                return None
            if not callable(func):
                logger.warning(
                    "Registry cache entry %s for %s resolved to non-callable %r; "
                    "rebuilding %s cache",
                    func_name,
                    self.library_name,
                    type(func).__name__,
                    self.library_name,
                )
                return None
            contract = ProcessingContract.for_key(cached_data["contract"])

            final_func = self.reconstruct_cached_callable(func, contract)

            metadata = FunctionMetadata.from_cache_entry(
                func_name, cached_data, final_func, contract, self,
            )
            functions[func_name] = metadata

        return functions

    def get_discovery_signature(self) -> str:
        """Return the existing JSON cache's discovery-input signature."""
        signature = {
            "registry_class": f"{type(self).__module__}.{type(self).__qualname__}",
            "modules_to_scan": list(self.MODULES_TO_SCAN),
            "source_mtimes": self.cache_source_mtimes(),
            "context": self.cache_discovery_context(),
        }
        return json.dumps(signature, sort_keys=True)

    def cache_discovery_context(self) -> Mapping[str, Any]:
        """Return process facts that can change the discovered catalogue."""

        return {}

    def persistent_cache_path(self) -> Path:
        """Project the discovery context into its persistent cache identity."""

        context_source = json.dumps(
            self.cache_discovery_context(),
            sort_keys=True,
            separators=(",", ":"),
        )
        if context_source == "{}":
            return self._cache_path
        context_fingerprint = hashlib.sha256(context_source.encode()).hexdigest()
        return self._cache_path.with_name(
            f"{self._cache_path.stem}.{context_fingerprint}{self._cache_path.suffix}"
        )

    def cache_source_mtimes(self) -> Dict[str, float]:
        """Return implementation source mtimes that own discovery semantics."""

        source_paths = {
            Path(source_file)
            for source_file in (
                inspect.getsourcefile(LibraryRegistryBase),
                inspect.getsourcefile(type(self)),
            )
            if source_file is not None
        }
        return {
            str(source_path): source_path.stat().st_mtime
            for source_path in source_paths
            if source_path.exists()
        }

    def _save_to_cache(self, functions: Dict[str, FunctionMetadata]) -> None:
        """Save function metadata to cache."""
        cache_path = self.persistent_cache_path()
        writable_parent = self._writable_cache_parent()
        if writable_parent is None:
            logger.warning(
                "Registry cache path %s is not writable; using discovered "
                "%s functions without refreshing the disk cache.",
                cache_path,
                self.library_name,
            )
            return

        cache_data = {
            "cache_version": self.CACHE_FORMAT_VERSION,
            "library_version": self.get_library_version(),
            "discovery_signature": self.get_discovery_signature(),
            "timestamp": time.time(),
            "functions": {
                func_name: {
                    "name": metadata.name,
                    "original_name": metadata.original_name,
                    "module": metadata.module,
                    "memory_type": metadata.get_memory_type(),
                    "contract": metadata.contract.key,
                    "doc": metadata.doc,
                    "tags": metadata.tags,
                }
                for func_name, metadata in functions.items()
            },
        }

        atomic_write_json(cache_path, cache_data)

        logger.info(f"💾 Saved {len(functions)} {self.library_name} functions to cache")

    def _writable_cache_parent(self) -> Optional[str]:
        """Return the nearest existing writable cache parent, or None."""
        parent = self.persistent_cache_path().parent
        while not parent.exists():
            if parent.parent == parent:
                return None
            parent = parent.parent
        if not parent.is_dir():
            return None
        if not os.access(parent, os.W_OK | os.X_OK):
            return None
        return str(parent)

    def get_memory_type(self) -> str:
        """Get the memory type string value for this library."""
        return self.MEMORY_TYPE

    def get_module_patterns(self) -> List[str]:
        """Get module patterns that identify this library (can be overridden by implementations)."""
        # Default: just the library name
        return [self.library_name.lower()]

    def get_display_name(self) -> str:
        """Get display name for this library (can be overridden by implementations)."""
        # Default: capitalize library name
        return self.library_name.title()

    def public_projection_module(self, metadata: FunctionMetadata) -> str | None:
        """Declare the import module used for projected external callables."""

        return f"openhcs.{metadata.func.__module__}"

    # ===== FUNCTION DISCOVERY =====
    def get_modules_to_scan(self) -> List[Tuple[str, Any]]:
        """
        Get list of (module_name, module_object) tuples to scan for functions.
        Uses the MODULES_TO_SCAN class attribute and library object from get_library_object().

        Returns:
            List of (name, module) pairs where name is for identification
            and module is the actual module object to scan.
        """
        library = self.get_library_object()
        modules = []
        for module_name in self.MODULES_TO_SCAN:
            if module_name == "":
                # Empty string means scan the main library namespace
                module = library
                modules.append(("main", module))
            else:
                module = importlib.import_module(f"{library.__name__}.{module_name}")
                modules.append((module_name, module))
        return modules

    @abstractmethod
    def get_library_object(self):
        """Get the main library object to scan for modules. Library-specific implementation."""


# ============================================================================
# Registry Export
# ============================================================================
# Auto-created registry from LibraryRegistryBase
LIBRARY_REGISTRIES = LibraryRegistryBase.__registry__
