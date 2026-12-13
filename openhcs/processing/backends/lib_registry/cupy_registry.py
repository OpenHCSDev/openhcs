"""
Clean CuPy Registry Implementation

Implements clean abstraction with internal library-specific logic.
All CuPy-specific details (GPU handling, CuCIM integration, etc.)
are handled internally without leaking into the ABC.
"""
from __future__ import annotations


from typing import List, Tuple

from arraypipe.callable.unified_registry import LibraryRegistryBase

from arraybridge.types import MemoryType
from arraypipe.callable.unified_registry import ImportedLibraryRegistry
from openhcs.processing.backends.lib_registry.runtime_testing_registry import RuntimeTestingRegistryBase
from arraypipe.util.import_utils import optional_import_placeholder



cupy = optional_import_placeholder("cupy")


class CupyRegistry(RuntimeTestingRegistryBase, ImportedLibraryRegistry):
    """Clean CuPy registry with internal GPU handling logic."""

    # Registry name for auto-registration
    _registry_name = "cupy"
    library_import = "cucim.skimage"
    version_import = "cucim"
    module_patterns = ("cupy", "cucim")

    # Library-specific exclusions (uses common ones)
    EXCLUSIONS = LibraryRegistryBase.COMMON_EXCLUSIONS

    # Modules to scan for functions
    MODULES_TO_SCAN = [
        "filters",
        "morphology",
        "measure",
        "segmentation",
        "feature",
        "restoration",
        "transform",
        "exposure",
        "color",
        "util",
    ]

    # Memory type for this registry
    MEMORY_TYPE = MemoryType.CUPY.value

    def is_library_available(self) -> bool:
        """cuCIM's catalogue runs on CuPy arrays, so both must import."""
        return bool(cupy) and super().is_library_available()

    def _warmup_library(self) -> None:
        """
        Ensure CuPy can create basic arrays before registry discovery.

        This mirrors GUI behavior (PyQtGraph imports CuPy early) so detached
        interpreters fail fast if CUDA libraries are missing.
        """
        if not self.is_library_available():
            raise RuntimeError("CuPy or CuCIM not available for warm-up")

        try:
            _ = cupy.zeros((1,), dtype=self.FLOAT_DTYPE)
            cupy.cuda.runtime.deviceSynchronize()
        except Exception as exc:
            raise RuntimeError(f"CuPy warm-up failed: {exc}") from exc

    # ===== HOOK IMPLEMENTATIONS =====
    def _create_array(self, shape: Tuple[int, ...], dtype):
        try:
            return cupy.random.rand(*shape).astype(dtype)
        except Exception as e:
            # If CUDA initialization fails, raise a more descriptive error
            raise RuntimeError(
                f"CUDA initialization failed during CuPy array creation: {e}"
            ) from e

    # ===== LIBRARY-SPECIFIC IMPLEMENTATIONS =====
    def _generate_function_name(self, name: str, module_name: str) -> str:
        """Generate function name - original for filters, prefixed for others."""
        return name if module_name == "filters" else f"{module_name}_{name}"

    def _generate_tags(self, func_name: str) -> List[str]:
        """Generate tags with GPU tag."""
        tags = func_name.lower().replace("_", " ").split()
        tags.append("gpu")
        return tags

    def _stack_2d_results(self, func, test_3d):
        """Stack 2D results using CuPy."""
        results = [func(test_3d[z]) for z in range(test_3d.shape[0])]
        return cupy.stack(results)
