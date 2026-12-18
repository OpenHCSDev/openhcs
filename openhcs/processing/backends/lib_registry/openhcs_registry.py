"""OpenHCS's own callables, cataloged under the application's name."""

from __future__ import annotations

from arraypipe.array_callable.application_function_registry import ApplicationFunctionRegistry


class OpenHCSRegistry(ApplicationFunctionRegistry):
    """The processing backends under ``OpenHCS.native_function_package``."""
