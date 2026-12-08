"""Memory module for OpenHCS.

This module re-exports ArrayBridge's memory taxonomy and conversion utilities.
OpenHCS adds only runtime composition helpers and callable metadata adapters.
"""

# Re-export from arraybridge
from arraybridge import (
    # Converters
    convert_memory,
    detect_memory_type,
    # Stack utilities
    stack_slices,
    unstack_slices,
    # Slice processing
    process_slices,
    # Exceptions
    MemoryConversionError,
)
from arraybridge.types import MemoryType

# OpenHCS wraps ArrayBridge decorators to preserve compiler metadata while
# leaving conversion semantics in ArrayBridge.
from openhcs.core.memory import decorators as decorators
from openhcs.core.payload.runtime_slice_memory import (
    runtime_slice_stack_geometry,
    stack_runtime_slices,
    unplanned_device,
    unstack_runtime_slices,
)

for _memory_type in MemoryType:
    _memory_type.library.prepare_import()

memory_types = decorators.memory_types
for _memory_type in MemoryType:
    globals()[_memory_type.value] = getattr(decorators, _memory_type.value)


__all__ = [
    # Converters
    "convert_memory",
    "detect_memory_type",
    # Decorators
    "memory_types",
    *(memory_type.value for memory_type in MemoryType),
    "decorators",
    # Stack utilities
    "stack_slices",
    "unstack_slices",
    "stack_runtime_slices",
    "runtime_slice_stack_geometry",
    "unplanned_device",
    "unstack_runtime_slices",
    # Slice processing
    "process_slices",
    # GPU cleanup
    # Exceptions
    "MemoryConversionError",
    # Types
    "MemoryType",
]
