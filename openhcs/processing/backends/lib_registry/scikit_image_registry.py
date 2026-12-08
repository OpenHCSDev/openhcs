"""
Clean Scikit-Image Registry Implementation

Implements clean abstraction with internal library-specific logic.
All scikit-image-specific details (array compliance, channel_axis, etc.)
are handled internally without leaking into the ABC.
"""
from __future__ import annotations


from typing import Any, List, Tuple

import numpy as np

from openhcs.constants import MemoryType
from openhcs.processing.backends.lib_registry.runtime_testing_registry import RuntimeTestingRegistryBase
from openhcs.utils.import_utils import optional_import_placeholder

from openhcs.processing.backends.lib_registry.unified_registry import LibraryRegistryBase

skimage = optional_import_placeholder("skimage")


class SkimageRegistry(RuntimeTestingRegistryBase):
    """Clean scikit-image registry with internal array compliance logic."""

    # Registry name for auto-registration
    _registry_name = "skimage"

    # Library-specific exclusions (uses common ones)
    EXCLUSIONS = LibraryRegistryBase.COMMON_EXCLUSIONS

    # Modules to scan for functions
    MODULES_TO_SCAN = [
        "filters",
        "morphology",
        "segmentation",
        "feature",
        "measure",
        "transform",
        "restoration",
        "exposure",
    ]

    # Memory type for this registry
    MEMORY_TYPE = MemoryType.NUMPY.value

    def __init__(self):
        super().__init__("skimage")

    # ===== ESSENTIAL ABC METHODS =====
    def get_library_version(self) -> str:
        return skimage.__version__

    def is_library_available(self) -> bool:
        return bool(skimage)

    def get_library_object(self):
        return skimage

    def get_module_patterns(self) -> List[str]:
        """Get module patterns for scikit-image."""
        return ["skimage"]

    def get_display_name(self) -> str:
        """Get proper display name for scikit-image."""
        return "scikit-image"

    # ===== HOOK IMPLEMENTATIONS =====
    def _check_first_parameter(self, first_param, func_name: str) -> bool:
        return first_param.annotation in (
            np.ndarray,
            "np.ndarray",
            "ndarray",
        ) or super()._check_first_parameter(first_param, func_name)

    # ===== LIBRARY-SPECIFIC IMPLEMENTATIONS =====
    def _generate_function_name(self, name: str, module_name: str) -> str:
        """Generate function name with module prefix."""
        return f"{module_name}.{name}"

    def _stack_2d_results(self, func, test_3d):
        """Stack 2D results using NumPy."""
        return np.stack([func(test_3d[z]) for z in range(test_3d.shape[0])])
