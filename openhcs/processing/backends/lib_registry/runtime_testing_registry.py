from __future__ import annotations

import inspect
import logging
from abc import abstractmethod
from collections.abc import Callable as CallableABC
from functools import wraps
from typing import (
    Any,
    Callable,
    ClassVar,
    Dict,
    List,
    Tuple,
    get_args,
    get_origin,
    get_type_hints,
)

import numpy as np
from arraybridge import MemoryContractAttribute
from python_introspect import SignatureAnalyzer, is_union_type, resolve_annotated

from openhcs.constants import MemoryType
from openhcs.core.axes.axis_declarations import AxisFamily
from openhcs.core.callable.processing_contracts import ContractProbe, ProcessingContract
from openhcs.core.payload.runtime_array_values import is_array_payload
from openhcs.core.payload.runtime_output_matching import runtime_output_tuple
from openhcs.processing.backends.lib_registry.unified_registry import (
    FunctionMetadata,
    LibraryRegistryBase,
    _set_registry_runtime_parameter_exclusions,
)


logger = logging.getLogger(__name__)


class RuntimeTestingRegistryBase(LibraryRegistryBase):
    """
    Extended ABC for libraries that require runtime testing.

    Adds runtime testing methods for libraries that don't have explicit
    processing contracts and need behavioral classification through testing.
    """

    @staticmethod
    def probe_spatial_rank() -> int:
        """Spatial rank of the active axis family's payloads."""

        return AxisFamily.active().payload_spatial_rank

    # A probe call costs what the library's default parameters make of the
    # array (skimage's rolling_ball builds a radius-100 ball over every pixel),
    # so the arrays are as small as still classifies every function the same.
    PROBE_STACK_DEPTH = 3
    PROBE_PLANE_EDGE = 8

    def create_test_arrays(self) -> Tuple[Any, Any]:
        """Return (stack probe, plane probe) at the active family's spatial rank."""
        plane_shape = (self.PROBE_PLANE_EDGE,) * self.probe_spatial_rank()
        dtype = self._get_float_dtype()
        return (
            self._create_array((self.PROBE_STACK_DEPTH, *plane_shape), dtype),
            self._create_array(plane_shape, dtype),
        )

    def _create_array(self, shape: Tuple[int, ...], dtype):
        """Create a NumPy test array with specified shape and dtype."""
        return np.random.rand(*shape).astype(dtype)

    def _get_float_dtype(self):
        """Get the appropriate float dtype for this library."""
        return self.FLOAT_DTYPE

    # ===== CORE BEHAVIOR CONTRACT =====
    def classify_function_behavior(
        self,
        func: Callable,
    ) -> Tuple[type[ProcessingContract] | None, bool]:
        """Return the contract whose declaration explains the probe outcome."""
        test_3d, test_2d = self.create_test_arrays()

        def test_function(test_array):
            """Test one image call and retain only valid main-flow outputs."""
            try:
                result = func(test_array)
                if self._main_array_output(result) is None:
                    return False, None
                return True, result
            except Exception:
                return False, None

        works_3d, result_3d = test_function(test_3d)
        works_2d, _ = test_function(test_2d)
        main_output = None if result_3d is None else self._main_array_output(result_3d)
        contract = ProcessingContract.for_probe(
            ContractProbe(
                works_on_stack=works_3d,
                works_on_plane=works_2d,
                stack_result_rank=(
                    None if main_output is None else len(main_output.shape)
                ),
                spatial_rank=self.probe_spatial_rank(),
            )
        )
        return contract, works_3d or works_2d

    @staticmethod
    def _main_array_output(result: Any) -> Any | None:
        """Return the canonical image result accepted by processing contracts."""

        positional = runtime_output_tuple(result)
        if isinstance(positional, tuple):
            if not positional:
                return None
            positional = positional[0]
        if not is_array_payload(positional):
            return None
        return positional

    @abstractmethod
    def _stack_2d_results(self, func, test_3d):
        """Stack 2D results. Library-specific implementation required."""

    def runtime_owned_parameter_names(
        self,
        func: Callable[..., Any],
    ) -> tuple[str, ...]:
        """Keep non-authorable library controls at their declared defaults.

        Runtime-discovered libraries commonly expose callbacks, opaque values,
        and callable deprecation sentinels that cannot be authored faithfully by
        a parameter editor.  The shared runtime-tested declaration family owns
        that projection for every such library.
        """

        signature = inspect.signature(func)
        return tuple(
            parameter_name
            for parameter_name, parameter_info in SignatureAnalyzer.analyze(
                func,
                skip_first_param=False,
            ).items()
            if not self._annotation_has_authored_value(parameter_info.param_type)
            or self._has_callable_default(signature.parameters[parameter_name])
        )

    @classmethod
    def _annotation_has_authored_value(cls, annotation: object) -> bool:
        """Return whether an inferred annotation contains an editable value."""

        resolved = resolve_annotated(annotation)
        if is_union_type(resolved):
            return any(
                member is not type(None) and cls._annotation_has_authored_value(member)
                for member in get_args(resolved)
            )
        return resolved is not Any and get_origin(resolved) is not CallableABC

    @staticmethod
    def _has_callable_default(parameter: inspect.Parameter) -> bool:
        """Return whether a callable object is serving as a library default."""

        return parameter.default is not inspect.Parameter.empty and callable(
            parameter.default
        )

    def create_library_adapter(
        self, original_func: Callable, contract: type[ProcessingContract]
    ) -> Callable:
        """Create adapter with library-specific processing only."""
        import inspect

        func_name = original_func.__name__

        logger.debug(
            "CREATE LIBRARY ADAPTER: %s from %s",
            func_name,
            original_func.__module__,
        )

        # Get original signature to preserve it
        original_sig = inspect.signature(original_func)

        # Wrap external library functions with ArrayBridge decorator for dtype handling
        arraybridge_wrapped_func = original_func
        if self.MEMORY_TYPE is not None:
            from arraybridge import wrap_dtype_preserving_callable

            mem_type = MemoryType(self.MEMORY_TYPE)
            arraybridge_wrapped_func = wrap_dtype_preserving_callable(
                original_func,
                mem_type,
            )

        def adapter(image, *args, **kwargs):
            processed_image = self._preprocess_input(image, func_name)
            result = arraybridge_wrapped_func(processed_image, *args, **kwargs)
            return self._postprocess_output(result, image, func_name)

        # Apply wraps and preserve signature
        wrapped_adapter = wraps(original_func)(adapter)
        wrapped_adapter.__signature__ = original_sig

        # Preserve and enhance annotations
        wrapped_adapter.__annotations__ = inspect.get_annotations(
            original_func,
            eval_str=False,
        ).copy()

        # Extract type hints from docstring if annotations are missing
        self._enhance_annotations_from_docstring(wrapped_adapter, original_func)

        # Set memory type attributes for contract execution compatibility
        # Only set if registry has a specific memory type (external libraries)
        if self.MEMORY_TYPE is not None:
            for attribute in MemoryContractAttribute:
                attribute.write(wrapped_adapter, self.MEMORY_TYPE)

        _set_registry_runtime_parameter_exclusions(
            wrapped_adapter,
            original_sig,
            self.runtime_owned_parameter_names(wrapped_adapter),
            source=original_func,
        )

        return wrapped_adapter

    def _enhance_annotations_from_docstring(
        self, wrapped_func: Callable, original_func: Callable
    ) -> None:
        """Project generic signature analysis onto an unannotated library wrapper."""

        from python_introspect import SignatureAnalyzer

        inferred = SignatureAnalyzer.analyze(
            original_func,
            skip_first_param=False,
        )
        wrapped_func.__annotations__.update(
            {
                parameter_name: parameter_info.param_type
                for parameter_name, parameter_info in inferred.items()
                if parameter_name not in wrapped_func.__annotations__
                and parameter_info.param_type is not Any
            }
        )

    def _preprocess_input(self, image, func_name: str):
        """Preprocess input image; default passes through unchanged."""
        return image

    def _postprocess_output(self, result, original_image, func_name: str):
        """Postprocess output result; default passes through unchanged."""
        return result

    # ===== BASIC FILTERING =====
    def should_include_function(self, func: Callable, func_name: str) -> bool:
        """Single method for all filtering logic (blacklist, signature, etc.)"""
        # Skip private functions
        if func_name.startswith("_"):
            return False

        # Skip exclusions (check both common and library-specific)
        if func_name.lower() in self.EXCLUSIONS:
            return False

        # Skip classes and types
        if inspect.isclass(func) or isinstance(func, type):
            return False

        # Must be callable
        if not callable(func):
            return False

        # Pure functions must have at least one parameter
        sig = inspect.signature(func)
        params = list(sig.parameters.values())
        if not params:
            return False

        # Validate that type hints can be resolved (skip functions with missing dependencies)
        if not self._validate_type_hints(func, func_name):
            return False

        # Library-specific signature validation
        return self._check_first_parameter(params[0], func_name)

    def _validate_type_hints(self, func: Callable, func_name: str) -> bool:
        """
        Validate that function type hints can be resolved.

        Returns False if type hints reference missing dependencies (e.g., torch when not installed).
        This prevents functions with unresolvable type hints from being registered.
        """
        if not (
            inspect.isfunction(func)
            or inspect.ismethod(func)
            or inspect.isclass(func)
        ):
            return True
        try:
            # Try to resolve type hints - this will fail if dependencies are missing
            get_type_hints(func)
            return True
        except NameError as e:
            # Type hint references a missing dependency (e.g., 'torch' not defined)
            logger.warning(
                f"Skipping function '{func_name}' due to unresolvable type hints: {e}"
            )
            return False

    _IMAGE_PARAM_NAMES: ClassVar[frozenset[str]] = frozenset(
        {"image", "input", "array", "img"}
    )

    def _check_first_parameter(self, first_param, func_name: str) -> bool:
        """Check if first parameter meets library-specific criteria."""
        del func_name
        return first_param.name.lower() in self._IMAGE_PARAM_NAMES

    # ===== RUNTIME TESTING IMPLEMENTATION =====
    def _discover_functions_in_modules(
        self, modules: List[tuple[str, Any]]
    ) -> Dict[str, FunctionMetadata]:
        """Discover and classify all library functions with runtime testing."""
        functions = {}
        logger.info(f"🔍 Starting function discovery for {self.library_name}")
        logger.info(
            f"📦 Scanning {len(modules)} modules: {[name for name, _ in modules]}"
        )

        total_tested = 0
        total_accepted = 0

        for module_name, module in modules:
            logger.info(f"  📦 Analyzing {module_name} ({module})...")
            module_tested = 0
            module_accepted = 0

            for name, func in inspect.getmembers(module):
                if name.startswith("_"):
                    continue
                full_path = self._get_full_function_path(module, name, module_name)

                if not self.should_include_function(func, name):
                    rejection_reason = self._get_rejection_reason(func, name)
                    if rejection_reason != "private":
                        logger.debug(f"    🚫 Skipping {full_path}: {rejection_reason}")
                    continue

                module_tested += 1
                total_tested += 1

                contract, is_valid = self.classify_function_behavior(func)
                logger.debug(f"    🧪 Testing {full_path}")
                logger.debug(
                    f"       Classification: {contract.key if contract else contract}"
                )

                if not is_valid:
                    logger.debug("       ❌ Rejected: Invalid classification")
                    continue

                doc = inspect.getdoc(func)
                doc_lines = doc.splitlines() if doc is not None else ()
                first_line_doc = doc_lines[0] if doc_lines else ""
                module_path = func.__module__
                if module_path is None:
                    module_path = ""
                func_name = self._generate_function_name(name, module_name)

                # Apply library adapter (preprocessing/postprocessing)
                adapted_func = self.create_library_adapter(func, contract)

                # Apply nominal contract wrapper.
                final_func = self.apply_contract_wrapper(adapted_func, contract)

                metadata = FunctionMetadata(
                    name=func_name,
                    func=final_func,
                    contract=contract,
                    registry=self,
                    module=module_path,
                    doc=first_line_doc,
                    tags=self._generate_tags(name),
                    original_name=name,
                    memory_type=self.get_memory_type(),
                )

                functions[func_name] = metadata
                module_accepted += 1
                total_accepted += 1
                logger.debug(f"       ✅ Accepted as '{func_name}'")

            logger.debug(
                f"  📊 Module {module_name}: {module_accepted}/{module_tested} functions accepted"
            )

        logger.info(
            f"✅ Discovery complete: {total_accepted}/{total_tested} functions accepted"
        )
        return functions

    def _get_full_function_path(self, module, func_name: str, module_name: str) -> str:
        """Generate full module path for logging."""
        if module_name == "main":
            return f"{self.library_name}.{func_name}"
        else:
            # Extract clean module path
            module_str = str(module)
            if "'" in module_str:
                clean_path = module_str.split("'")[1]
                return f"{clean_path}.{func_name}"
            else:
                return f"{module_name}.{func_name}"

    def _get_rejection_reason(self, func: Callable, func_name: str) -> str:
        """Get detailed reason why a function was rejected."""
        # Check each rejection criteria in order
        if func_name.startswith("_"):
            return "private"

        if func_name.lower() in self.EXCLUSIONS:
            return "blacklisted"

        if inspect.isclass(func) or isinstance(func, type):
            return "is class/type"

        if not callable(func):
            return "not callable"

        sig = inspect.signature(func)
        params = list(sig.parameters.values())
        if not params:
            return "no parameters (not pure function)"

        return "unknown"

    # ===== CUSTOMIZATION HOOKS =====
    def _generate_function_name(self, name: str, module_name: str) -> str:
        """Generate function name. Override in subclasses for custom naming."""
        return name

    def _generate_tags(self, func_name: str) -> List[str]:
        """Generate tags using library name."""
        return [self.library_name]
