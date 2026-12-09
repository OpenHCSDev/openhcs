"""
Template system for custom function creation.

Provides starter code templates for different memory types (numpy, cupy, torch, etc.)
with proper imports, decorators, and docstring examples.

All functions follow OpenHCS contracts:
    - First parameter must be named 'image' (3D array: C, Y, X)
    - Must be decorated with memory type decorator (@numpy, @cupy, etc.)
    - Must return processed image (optionally with metadata dict)

For analysis functions that produce structured outputs (cell counts, measurements, etc.):
    - Use @artifact_outputs decorator to declare outputs
    - Use materialization functions from openhcs.core.materialization
    - Return tuple: (processed_image, analysis_result_1, analysis_result_2, ...)
"""

from arraybridge import MemoryType

from openhcs.processing.custom_functions.backend_templates import (
    CUPY_TEMPLATE,
    JAX_TEMPLATE,
    NUMPY_ANALYSIS_TEMPLATE,
    NUMPY_DUAL_OUTPUT_TEMPLATE,
    PYCLESPERANTO_TEMPLATE,
    TENSORFLOW_TEMPLATE,
    TORCH_TEMPLATE,
)

# Public UI projection of ArrayBridge's framework declarations.
AVAILABLE_MEMORY_TYPES = tuple(memory_type.value for memory_type in MemoryType)

# Available template categories
AVAILABLE_TEMPLATE_CATEGORIES = ["processing", "analysis"]


def get_default_template() -> str:
    """
    Get the default custom function template (numpy backend).

    Returns:
        Template string with numpy decorator and example function
    """
    return NUMPY_TEMPLATE


def get_template_for_memory_type(memory_type: str) -> str:
    """
    Get template for a specific memory type.

    Args:
        memory_type: One of 'numpy', 'cupy', 'torch', 'tensorflow', 'jax', 'pyclesperanto'

    Returns:
        Template string with appropriate decorator and imports

    Raises:
        ValueError: If memory_type is not recognized
    """
    template_map: dict[str, str] = {
        "numpy": NUMPY_TEMPLATE,
        "cupy": CUPY_TEMPLATE,
        "torch": TORCH_TEMPLATE,
        "tensorflow": TENSORFLOW_TEMPLATE,
        "jax": JAX_TEMPLATE,
        "pyclesperanto": PYCLESPERANTO_TEMPLATE,
    }

    if memory_type not in template_map:
        raise ValueError(
            f"Unknown memory type: {memory_type}. "
            f"Must be one of: {', '.join(AVAILABLE_MEMORY_TYPES)}"
        )

    return template_map[memory_type]


# Template constants with proper typing and documentation

NUMPY_TEMPLATE = """from openhcs.core.memory import numpy
import numpy as np

# =============================================================================
# MEMORY DECORATORS - Choose ONE based on your compute backend:
#
#   @numpy         - CPU processing (default, always available)
#   @cupy          - NVIDIA GPU via CuPy (requires CUDA)
#   @torch         - PyTorch tensors (CPU or GPU)
#   @tensorflow    - TensorFlow tensors
#   @jax           - JAX arrays (CPU/GPU/TPU)
#   @pyclesperanto - GPU via OpenCL (AMD/NVIDIA/Intel)
#
# Import: from openhcs.core.memory import numpy, cupy, torch, ...
# =============================================================================

@numpy
def my_custom_function(image, scale: float = 1.0, offset: float = 0.0):
    \"\"\"
    Custom image processing function.

    Args:
        image: Input image as 3D array (C, Y, X)
               C = slices/channels, Y = height, X = width
        scale: Scaling factor to multiply image values
        offset: Offset to add after scaling

    Returns:
        Processed image as 3D array (C, Y, X)
    \"\"\"
    processed = image * scale + offset
    return processed


# =============================================================================
# ANALYSIS OUTPUTS - To produce structured data (CSVs, measurements, etc.):
#
# 1. Import the typed artifact declaration and row container:
#
#    from dataclasses import dataclass
#    from openhcs.core.artifacts.kinds import MeasurementsArtifactType
#    from openhcs.core.artifacts.relations import ArtifactMeasurementSubjectRelation
#    from openhcs.core.artifacts.specs import ArtifactSpec
#    from openhcs.core.measurements.measurement_row_materialization import DataclassMeasurementColumnarRows
#    from openhcs.core.pipeline.function_contracts import artifact_outputs
#    from openhcs.core.materialization import csv_only
#
# 2. Declare the semantic output and derive its columns from the row dataclass:
#
#    @dataclass(frozen=True)
#    class IntensityMeasurement:
#        slice_index: int
#        mean: float
#        std: float
#
#    @numpy
#    @artifact_outputs(
#        ArtifactSpec(
#            "measurements",
#            MeasurementsArtifactType,
#            materialization=csv_only(),
#            relations=(ArtifactMeasurementSubjectRelation(),),
#        )
#    )
#    def analyze_intensity(image, threshold: float = 0.5):
#        results = []
#        for i, slice_data in enumerate(image):
#            results.append(IntensityMeasurement(
#                slice_index=i,
#                mean=float(np.mean(slice_data)),
#                std=float(np.std(slice_data)),
#            ))
#        return image, DataclassMeasurementColumnarRows(
#            results,
#            row_type=IntensityMeasurement,
#        )
#
# =============================================================================
"""


# =============================================================================
# ANALYSIS TEMPLATES - For functions that produce structured analysis outputs
# =============================================================================


def get_analysis_template(memory_type: str = "numpy") -> str:
    """
    Get an analysis template for the specified memory type.

    Args:
        memory_type: Currently only 'numpy' supported for analysis templates

    Returns:
        Template string with analysis pattern
    """
    return NUMPY_ANALYSIS_TEMPLATE


def get_multi_output_template() -> str:
    """Get template demonstrating multiple special outputs."""
    return NUMPY_DUAL_OUTPUT_TEMPLATE
