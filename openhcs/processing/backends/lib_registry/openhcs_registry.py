"""
OpenHCS native function registry.

This registry processes OpenHCS functions that have been decorated with
explicit contract declarations, allowing them to skip runtime testing
while producing the same FunctionMetadata format as external libraries.
"""

from __future__ import annotations

import importlib
import importlib.abc
import importlib.metadata
import importlib.util
import inspect
import logging
from collections.abc import Callable
from pathlib import Path
from threading import RLock
from typing import Any, ClassVar, Dict, List, Tuple
from weakref import WeakKeyDictionary

from metaclass_registry import import_module_preserving_root_logging
import openhcs.processing
from openhcs.processing.backends.lib_registry.openhcs_catalog_declarations import (
    OpenHCSFunctionCatalogModule,
    _catalog_declaration_for_callable,
    _registry_catalog_module_for_callable,
)

from openhcs.constants import MemoryType
from openhcs.core.util.stated_types import require_stated_parameter_types
from openhcs.core.callable.callable_contract import CallableContract
from openhcs.core.callable.function_contract_metadata import FunctionContractAttribute
from python_introspect import is_declared_public_name
from openhcs.processing.backends.lib_registry.openhcs_catalog_eligibility import (
    DeclaredOpenHCSCanonicalLookup,
    _allowed_openhcs_memory_types,
    _catalog_memory_types,
    _catalog_policy_context,
    _module_in_this_catalog,
)
from openhcs.processing.backends.lib_registry.unified_registry import (
    FunctionMetadata,
    LibraryRegistryBase,
)
from openhcs.core.callable.processing_contracts import (
    FlexibleContract,
    ProcessingContract,
)
from openhcs.processing.backends.lib_registry.custom_function_runtime import (
    CustomFunctionCanonicalLookup,
    CustomFunctionRuntimeRegistry,
)

logger = logging.getLogger(__name__)


def _registered_wrapper(
    registry: OpenHCSRegistry,
    func: Callable[..., Any],
    wrap: Callable[[], Callable[..., Any]],
) -> Callable[..., Any]:
    """Prepare and wrap one declaration once per process, then reuse it.

    Fresh catalog scans and cached reconstruction both register here, so the
    owning declaration completes its callable before any reader projects it.
    """
    declared = inspect.unwrap(func)
    with registry._registered_callable_lock:
        wrapped = registry._registered_callables.get(declared)
        if wrapped is None:
            owner = _catalog_declaration_for_callable(func)
            if owner is not None:
                owner.prepare_declared_callable(func)
            wrapped = registry._registered_callables[declared] = wrap()
        return wrapped


class OpenHCSRegistry(
    CustomFunctionCanonicalLookup,
    DeclaredOpenHCSCanonicalLookup,
    LibraryRegistryBase,
):
    """
    Registry for OpenHCS native functions with explicit contract support.

    This registry processes OpenHCS functions that have been decorated with
    explicit contract declarations, allowing them to skip runtime testing
    while producing the same FunctionMetadata format as external libraries.
    """

    # Registry name for auto-registration
    _registry_name = "openhcs"

    # Required abstract class attributes
    MODULES_TO_SCAN = []  # Will be set dynamically
    MEMORY_TYPE = None  # OpenHCS functions have their own memory type attributes

    _registered_callables: WeakKeyDictionary[Callable[..., Any], Callable[..., Any]] = (
        WeakKeyDictionary()
    )
    _registered_callable_lock = RLock()

    def __init__(self):
        super().__init__("openhcs")
        self.MODULES_TO_SCAN: List[str] | None = None

    @staticmethod
    def _publish_metadata_claim(
        functions: Dict[str, FunctionMetadata],
        metadata: FunctionMetadata,
    ) -> None:
        """Publish one exact canonical name claim or reject duplicate owners."""

        existing = functions.get(metadata.name)
        if (
            existing is not None
            and existing.import_identity != metadata.import_identity
        ):
            raise ValueError(
                f"OpenHCS function name {metadata.name!r} is claimed by both "
                f"{existing.import_identity.import_path!r} and "
                f"{metadata.import_identity.import_path!r}."
            )
        functions[metadata.name] = metadata

    def _ensure_module_inventory(self) -> None:
        """Discover backend module names without importing their implementations."""

        if self.MODULES_TO_SCAN is not None:
            return
        self.MODULES_TO_SCAN = self._get_openhcs_modules()

    def _prepare_cached_function_inventory(self) -> None:
        """Validate all source mtimes without importing uncached backend modules."""

        self._ensure_module_inventory()

    def is_available_for_catalog(self) -> bool:
        """The native registry can validate cache inputs without importing modules."""

        if not self.is_library_available():
            return False
        self._ensure_library_warmed()
        self._ensure_module_inventory()
        return True

    def _get_openhcs_modules(self) -> List[str]:
        """Get list of OpenHCS processing modules to scan using automatic discovery."""
        import os
        import pkgutil

        modules = []

        # Get the backends directory path
        backends_path = os.path.dirname(__file__)  # lib_registry directory
        backends_path = os.path.dirname(backends_path)  # backends directory

        # Walk through all modules in openhcs.processing.backends recursively
        for importer, module_name, ispkg in pkgutil.walk_packages(
            [backends_path], "openhcs.processing.backends."
        ):
            # Skip lib_registry modules to avoid circular imports
            if "lib_registry" in module_name:
                continue

            modules.append(module_name)

        return modules

    def get_modules_to_scan(self) -> List[Tuple[str, Any]]:
        """Import every native declaration in this installation's catalog.

        ``_module_in_this_catalog`` owns exclusions; any other OpenHCS module
        that cannot import is a broken installation and fails catalog readiness.
        """
        self._ensure_module_inventory()
        assert self.MODULES_TO_SCAN is not None
        allowed_memory_types = _allowed_openhcs_memory_types()
        return [
            (module_name, import_module_preserving_root_logging(module_name))
            for module_name in self.MODULES_TO_SCAN
            if _module_in_this_catalog(module_name, allowed_memory_types)
        ]

    # ===== ESSENTIAL ABC METHODS =====
    def get_library_version(self) -> str:
        """Get OpenHCS version."""
        try:
            import openhcs

            return openhcs.__dict__.get("__version__", "unknown")
        except ImportError:
            return "unknown"

    def cache_source_mtimes(self) -> Dict[str, float]:
        """Return scanned OpenHCS backend source mtimes without importing modules."""
        self._ensure_module_inventory()
        assert self.MODULES_TO_SCAN is not None
        source_mtimes = super().cache_source_mtimes()
        for module_name in self.MODULES_TO_SCAN:
            spec = importlib.util.find_spec(module_name)
            origin = spec.origin if spec is not None else None
            if origin is None:
                continue
            try:
                source_mtimes[f"{module_name}:{origin}"] = Path(origin).stat().st_mtime
            except OSError:
                continue
        return source_mtimes

    def cache_discovery_context(self) -> dict[str, Any]:
        """Project the declaration-import policy into catalogue cache identity."""

        return _catalog_policy_context()

    def is_library_available(self) -> bool:
        """OpenHCS is always available."""
        return True

    def load_or_discover_functions(self) -> Dict[str, FunctionMetadata]:
        """
        Load functions from cache or discover them, then add custom functions.

        Custom functions are NOT cached - they're loaded fresh from .py files
        each time and added to the result here.
        """
        # Cached callable imports resolve their own declarations. A cache miss
        # enters discover_functions(), which imports every candidate module.
        functions = super().load_or_discover_functions()
        if not self.MODULES_TO_SCAN:
            return functions


        for metadata in CustomFunctionRuntimeRegistry.metadata_by_name().values():
            if _catalog_memory_types(metadata.func) is None:
                continue
            existing = functions.get(metadata.name)
            if existing is not None:
                raise ValueError(
                    f"Custom function {metadata.name!r} conflicts with canonical "
                    f"OpenHCS function {existing.composite_key!r}."
                )
            self._publish_metadata_claim(functions, metadata)
            logger.debug(
                "Added custom function %r to OpenHCS registry",
                metadata.name,
            )

        return functions

    def get_library_object(self):
        """Return OpenHCS processing module."""

        return openhcs.processing

    def get_display_name(self) -> str:
        """Get display name for OpenHCS."""
        return "OpenHCS"

    def public_projection_module(self, metadata: FunctionMetadata) -> None:
        """Native OpenHCS declarations already own their import modules."""

        del metadata
        return None

    def get_module_patterns(self) -> List[str]:
        """Get module patterns for OpenHCS."""
        return ["openhcs"]

    def _discover_functions_in_modules(
        self, modules: List[tuple[str, Any]]
    ) -> Dict[str, FunctionMetadata]:
        """Discover OpenHCS functions with memory type decorators and assign default contracts."""
        functions = {}
        catalog_functions = {
            module_name: module.openhcs_registry_functions()
            for module_name, module in modules
            if isinstance(module, OpenHCSFunctionCatalogModule)
        }
        catalog_owned_modules = {
            func.__module__
            for owned_functions in catalog_functions.values()
            for func in owned_functions
        }

        logger.info(
            f"🔍 OpenHCS Registry: Scanning {len(modules)} modules for functions with memory type decorators"
        )

        for module_name, module in modules:
            module_function_count = 0

            if module_name in catalog_functions:
                for func in catalog_functions[module_name]:
                    metadata = self._catalog_metadata_for_function(
                        func.__name__,
                        func,
                        module_name,
                    )
                    if metadata is None:
                        continue
                    self._publish_metadata_claim(functions, metadata)
                    module_function_count += 1
                logger.debug(
                    f"  📦 {module_name}: Found {module_function_count} OpenHCS functions"
                )
                continue

            if module_name in catalog_owned_modules:
                logger.debug(
                    "Skipping %s because its functions are owned by a catalog module",
                    module_name,
                )
                continue

            for name, func in inspect.getmembers(module, inspect.isfunction):
                # Only include functions actually defined in this module (not imported)
                if func.__module__ != module_name:
                    logger.debug(
                        f"Skipping {name} from {module_name} - defined in {func.__module__}"
                    )
                    continue

                metadata = self._catalog_metadata_for_function(
                    name,
                    func,
                    module_name,
                )
                if metadata is None:
                    continue
                self._publish_metadata_claim(functions, metadata)
                module_function_count += 1

            logger.debug(
                f"  📦 {module_name}: Found {module_function_count} OpenHCS functions"
            )

        logger.info(
            f"✅ OpenHCS Registry: Discovered {len(functions)} module-based functions"
        )

        # NOTE: Custom functions are NOT loaded here to avoid circular dependency
        # They are loaded separately in func_registry.py Phase 4 after all registries are initialized
        # Custom declarations are projected separately by their runtime registry.

        return functions

    @classmethod
    def declared_callable_contract(cls, func: Callable) -> CallableContract | None:
        """Select valid declarations independently of catalog import policy."""
        declared = inspect.unwrap(func)
        if not inspect.isfunction(declared):
            return None
        callable_contract = CallableContract.from_callable(func)
        memory_type_names = {memory_type.value for memory_type in MemoryType}
        return callable_contract.validated_for_registry(
            memory_type_names,
            on_invalid_names=lambda: logger.debug(
                "Skipping %s - invalid input/output memory declarations",
                declared.__name__,
            ),
        )

    def _metadata_for_function(
        self,
        name: str,
        func: Callable,
        module_name: str,
        *,
        metadata_type: type[FunctionMetadata] = FunctionMetadata,
    ) -> FunctionMetadata | None:
        callable_contract = self.declared_callable_contract(func)
        if callable_contract is None:
            return None
        require_stated_parameter_types(func)
        declared = inspect.unwrap(func)
        plate_scoped = (
            callable_contract.execution_scope.is_plate
        )

        contract = self._processing_contract_for_function(
            callable_contract,
        )

        if not plate_scoped:
            # Attach nominal contract metadata for downstream authorities.
            vars(func)[FunctionContractAttribute.processing_contract] = contract

        # One wrapper per declaration; later metadata naming keeps its identity.
        wrapped_func = _registered_wrapper(
            self, func, lambda: self.apply_contract_wrapper(func, contract)
        )

        # Generate unique function name using module information
        unique_name = self._generate_function_name(name, module_name)

        # Extract full docstring, not just first line
        doc = self._extract_function_docstring(func)

        return metadata_type(
            name=unique_name,
            func=wrapped_func,
            contract=contract,
            registry=self,
            module=declared.__module__,
            doc=doc,
            tags=self._generate_tags(module_name),
            original_name=declared.__name__,
            memory_type=callable_contract.input_memory_type,
        )

    def _catalog_metadata_for_function(
        self,
        name: str,
        func: Callable[..., Any],
        module_name: str,
    ) -> FunctionMetadata | None:
        """Project metadata only for declarations on the public module surface."""

        declared = inspect.unwrap(func)
        if not is_declared_public_name(
            declared.__module__,
            name,
            declared,
        ):
            return None
        if _catalog_memory_types(func) is None:
            return None
        return self._metadata_for_function(
            name,
            func,
            module_name,
        )

    @classmethod
    def metadata_for_declared_callable(
        cls,
        func: Callable,
    ) -> FunctionMetadata | None:
        """Project one explicitly decorated OpenHCS declaration locally."""


        custom_metadata = CustomFunctionRuntimeRegistry.metadata_for_callable(func)
        if custom_metadata is not None:
            return custom_metadata

        declared = inspect.unwrap(func)
        if not inspect.isfunction(declared):
            return None
        if _catalog_memory_types(func) is None:
            return None
        registry = cls()
        # An ``openhcs:`` key must resolve back through the catalog, which
        # only scans this registry's own modules.
        if not registry.owns_module(declared.__module__):
            return None

        return registry._metadata_for_function(
            func.__name__,
            func,
            _registry_catalog_module_for_callable(func),
        )

    def reconstruct_cached_callable(
        self,
        func: Callable,
        contract,
    ) -> Callable:
        """Reconstruct cached metadata through the declaration's one wrapper."""

        return _registered_wrapper(
            self, func, lambda: super(OpenHCSRegistry, self).reconstruct_cached_callable(
                func, contract
            )
        )

    def _processing_contract_for_function(
        self,
        callable_contract: CallableContract,
    ) -> type[ProcessingContract]:
        """Return the function's declared contract; undeclared functions are flexible."""
        return callable_contract.processing_contract or FlexibleContract

    def _generate_function_name(self, original_name: str, module_name: str) -> str:
        """Generate unique function name for OpenHCS functions."""
        # Extract meaningful part from module name
        if isinstance(module_name, str):
            module_parts = module_name.split(".")
            # Find meaningful part after 'backends'
            try:
                backends_idx = module_parts.index("backends")
                meaningful_parts = module_parts[backends_idx + 1 :]
                if meaningful_parts:
                    prefix = "_".join(meaningful_parts)
                    return f"{prefix}_{original_name}"
            except ValueError:
                pass

        return original_name

    _IGNORED_TAG_MODULES: ClassVar[frozenset[str]] = frozenset(
        ("openhcs", "processing", "backends")
    )

    def _generate_tags(self, module_name: str) -> List[str]:
        """Generate tags for OpenHCS functions."""
        tags = ["openhcs"]

        def add_tag(tag: str) -> None:
            if tag not in tags:
                tags.append(tag)

        # Add module-specific tags
        if isinstance(module_name, str):
            module_parts = module_name.split(".")
            for part in module_parts:
                if part not in self._IGNORED_TAG_MODULES:
                    add_tag(part)
            if "analysis" in module_parts:
                add_tag("analysis")
            if "preprocessing" in module_parts:
                add_tag("preprocessing")
            if "segmentation" in module_parts:
                add_tag("segmentation")

        return tags

    def _extract_function_docstring(self, func) -> str:
        """
        Extract the full docstring from a function, with proper formatting.

        Args:
            func: Function to extract docstring from

        Returns:
            Formatted docstring or empty string if none
        """
        if not func.__doc__:
            return ""

        # Get the full docstring
        docstring = func.__doc__.strip()

        # For UI display, we want a concise but informative description
        # Take the first paragraph (up to first double newline) or first 200 chars
        lines = docstring.split("\n")

        # Find the first non-empty line (summary)
        summary_lines = []
        for line in lines:
            line = line.strip()
            if not line and summary_lines:
                # Empty line after content - end of summary
                break
            if line:
                summary_lines.append(line)

        if summary_lines:
            summary = " ".join(summary_lines)
            # Limit length for UI display
            if len(summary) > 200:
                summary = summary[:197] + "..."
            return summary

        return ""
