"""Projection and registration entry points for custom processing functions."""

from __future__ import annotations

from collections.abc import Callable

from openhcs.core.callable.function_contract_metadata import FunctionContractAttribute
from openhcs.processing.backends.lib_registry.custom_function_runtime import (
    CustomFunctionMetadata,
    CustomFunctionRuntimeRegistry,
    EphemeralLifetime,
)
from openhcs.processing.backends.lib_registry.openhcs_registry import OpenHCSRegistry
from openhcs.processing.backends.lib_registry.unified_registry import FunctionMetadata


def project_custom_function(
    func: Callable,
    *,
    declaration_revision: str | None = None,
) -> FunctionMetadata:
    """Build one custom runtime projection without publishing mutable state."""
    registry = OpenHCSRegistry()
    if declaration_revision is not None:
        vars(func)[FunctionContractAttribute.declaration_revision] = (
            declaration_revision
        )
    metadata = registry._metadata_for_function(
        func.__name__, func, "custom", metadata_type=CustomFunctionMetadata,
    )
    if metadata is None:
        raise ValueError(
            f"Function {func.__name__!r} is not an admitted OpenHCS declaration."
        )
    return metadata


def register_custom_function(func: Callable) -> Callable:
    """Project and publish one validated custom declaration."""
    metadata = project_custom_function(func)
    CustomFunctionRuntimeRegistry.publish(
        metadata,
        EphemeralLifetime,
    )
    return metadata.func
