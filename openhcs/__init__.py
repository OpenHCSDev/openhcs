"""
OpenHCS: A library for stitching microscopy images.

This module provides the public API for OpenHCS.
It re-exports only the intended public symbols from openhcs.ez.api
and does NOT import from internal modules in a way that triggers
registrations or other side-effects.
"""

import platform
import sys

from openhcs._source_dependencies import ensure_source_checkout_external_paths

__version__ = "0.8.17"

ensure_source_checkout_external_paths()

from openhcs.utils.environment import OpenHCSProcessEnvironment  # noqa: E402

OpenHCSProcessEnvironment.project_dependency_import_policy()

# OpenHCS is the application the kernel serves in this process and every
# process it spawns; activated before any kernel module asks for it.
from openhcs.application import OpenHCS  # noqa: E402

OpenHCS.activate_entry_point()

# This distribution is the microscopy domain's entry point: it selects the
# process's axis family before any kernel module asks for it. Spawned servers,
# workers and viewers import this package first and keep their parent's family.
from openhcs.domains.microscopy.axes import Microscopy  # noqa: E402
import openhcs.domains.microscopy.native_threading  # noqa: E402, F401
import openhcs.domains.microscopy.source_matchers  # noqa: E402, F401
import arraypipe.array_artifacts.payload_kinds  # noqa: E402, F401
import arraypipe.array_artifacts.payload_relations  # noqa: E402, F401

Microscopy.activate_entry_point()
if "arraypipe.config.pipeline_config" in sys.modules:
    from objectstate.lazy_factory import _inject_all_pending_fields as _flush_domain_config_fields

    _flush_domain_config_fields()

# Domain members that register into kernel families needing the active axis family.
import openhcs.domains.microscopy.roi  # noqa: E402, F401

import io

# Force UTF-8 encoding for stdout/stderr on Windows
# This ensures emoji and Unicode characters work in console output
if platform.system() == "Windows":
    if isinstance(sys.stdout, io.TextIOWrapper):
        sys.stdout.reconfigure(encoding="utf-8")
    if isinstance(sys.stderr, io.TextIOWrapper):
        sys.stderr.reconfigure(encoding="utf-8")

# Re-export public API
# from openhcs.ez.api import (
#    # Core functions
#    initialize,
#    create_config,
#    run_pipeline,
#    stitch_images,
#
#    # Key types
#    PipelineConfig,
#    BackendConfig,
#    MISTConfig,
#    VirtualPath,
#    PhysicalPath,
# )
#
__all__ = [
    # Core functions
    "initialize",
    "create_config",
    "run_pipeline",
    "stitch_images",
    # Key types
    "PipelineConfig",
    "BackendConfig",
    "MISTConfig",
    "VirtualPath",
    "PhysicalPath",
]
