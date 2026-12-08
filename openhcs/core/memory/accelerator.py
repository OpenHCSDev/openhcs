"""Accelerator-device capability boundary over ArrayBridge memory libraries."""

from __future__ import annotations

from arraybridge.libraries import AcceleratorDevices
from arraybridge.types import MemoryType


def uses_accelerator(memory_type: MemoryType) -> bool:
    """Return whether ``memory_type`` executes on an accelerator device."""
    return isinstance(memory_type.library, AcceleratorDevices)
