#!/usr/bin/env python3
"""
OpenHCS Function Registry Recache Script

This script forces a complete rebuild of the OpenHCS function registry,
clearing all caches and re-scanning all functions. Use this when:

1. You've made changes to decorators or function signatures
2. The TUI isn't showing updated function parameters
3. You've added new functions or modified existing ones
4. You want to ensure the registry reflects the latest code changes

Usage:
    python recache_function_registry.py

The script will:
- Clear canonical function metadata caches
- Reset registry initialization flags
- Reconcile persisted custom declarations
- Force complete canonical re-initialization
- Verify the registry is working correctly
"""

import importlib.util
import inspect
import sys
from datetime import datetime

from arraybridge.decorators import DtypeConversionConfig, SliceBySliceRuntimeParameter

from openhcs.processing import func_registry
from openhcs.processing.backends.analysis.cache_utils import (
    clear_library_cache,
    get_cache_status,
)
from openhcs.processing.backends.lib_registry.registry_service import (
    RegistryService,
)
from openhcs.processing.backends.lib_registry.custom_function_runtime import (
    CustomFunctionRuntimeRegistry,
)


def recache_function_registry():
    """Force a complete recache of the OpenHCS function registry."""

    print("🔄 Starting OpenHCS function registry recache...")

    # Show current status
    current_initialized = func_registry.is_registry_initialized()
    current_count = (
        len(RegistryService.get_all_functions_with_metadata())
        if current_initialized
        else 0
    )

    print(
        f"📊 Current registry status: {'✅ Initialized' if current_initialized else '❌ Not initialized'}"
    )
    print(f"📊 Current function count: {current_count}")

    # Show cache status for available libraries only
    print("\n📋 Cache status for available libraries:")

    # Check which libraries are actually available
    available_libraries = ["skimage"]
    for optional_lib in ("pyclesperanto", "cupy"):
        if importlib.util.find_spec(optional_lib) is not None:
            available_libraries.append(optional_lib)
        else:
            print(f"  ⚠️  {optional_lib} not installed - skipping")

    for library in available_libraries:
        status = get_cache_status(library)
        status_icon = "✅" if status.exists else "❌"
        print(
            f"  {status_icon} {library}: {status.function_count or 0} functions cached"
        )

    # Step 1: Clear function metadata caches for available libraries
    print("\n🧹 Clearing function metadata caches for available libraries...")
    print("  🧹 Clearing canonical registry caches...")
    for library in available_libraries:
        print(f"    🧹 Clearing {library} cache...")
        clear_library_cache(library)

    print("    🧹 Clearing RegistryService metadata cache...")
    RegistryService.clear_metadata_cache()

    # Step 2: Force clear and reset the registry
    print("🧹 Clearing and resetting function registry...")
    with func_registry._registry_lock:
        func_registry._registry_initialized = False
        CustomFunctionRuntimeRegistry.clear()
        RegistryService.clear_metadata_cache()

    # Step 3: Force re-initialization
    print("🔄 Force re-initializing function registry...")
    func_registry.initialize_registry()

    # Step 4: Verify the new registry
    new_initialized = func_registry.is_registry_initialized()
    new_count = len(RegistryService.get_all_functions_with_metadata())

    print(
        f"\n📊 New registry status: {'✅ Initialized' if new_initialized else '❌ Failed to initialize'}"
    )
    print(f"📊 New function count: {new_count}")

    if new_count > current_count:
        print(f"🎉 Registry expanded by {new_count - current_count} functions!")
    elif new_count == current_count:
        print("✅ Registry function count unchanged (expected if no new functions)")
    else:
        print(
            f"⚠️  Registry function count decreased by {current_count - new_count} functions"
        )

    # Step 5: Test function signatures from the rebuilt registry
    print("\n🧪 Testing function signature updates...")
    sample_metadata = next(
        (
            metadata
            for metadata in RegistryService.get_all_functions_with_metadata().values()
            if metadata.original_name == "max_projection"
        ),
        None,
    )
    if sample_metadata is None:
        print("   ⚠️  max_projection not registered - skipping function signature test")
    else:
        sig = inspect.signature(sample_metadata.func)
        slice_parameter_name = SliceBySliceRuntimeParameter.require_parameter_name()
        dtype_parameter_name = DtypeConversionConfig.require_parameter_name()
        has_slice_by_slice = slice_parameter_name in sig.parameters
        has_dtype_config = dtype_parameter_name in sig.parameters

        print(
            f"   max_projection has slice_by_slice: {'✅' if has_slice_by_slice else '❌'}"
        )
        print(
            f"   max_projection has dtype_config: {'✅' if has_dtype_config else '❌'}"
        )

        if has_dtype_config:
            dtype_param = sig.parameters[dtype_parameter_name]
            print(f"   dtype_config type: {dtype_param.annotation}")
            print(f"   dtype_config default: {dtype_param.default}")

    # Step 6: Show final cache status for available libraries
    print("\n📋 Final cache status for available libraries:")
    for library_key in available_libraries:
        status = get_cache_status(library_key)
        status_icon = "✅" if status.exists else "❌"
        age_info = (
            f" ({status.cache_age_days:.1f} days old)"
            if status.cache_age_days
            else ""
        )
        print(
            f"  {status_icon} {library_key}: {status.function_count or 0} functions cached{age_info}"
        )

    print("\n✅ Function registry recache completed successfully!")
    print("\n💡 Next steps:")
    print("   1. Restart the TUI to pick up the changes")
    print("   2. Check that functions now show dtype_config controls")
    print("   3. Verify that slice_by_slice parameters are working correctly")

    return True


def generate_audit_table():
    """Generate audit table after successful recache."""
    print("\n📊 Generating audit table...")

    # Import the audit functionality
    from audit_function_registry import FunctionRegistryAuditor

    # Create auditor and run audit
    auditor = FunctionRegistryAuditor()
    auditor.run_complete_audit()

    # Export to CSV
    timestamp = datetime.now().strftime("%Y%m%d_%H%M%S")
    csv_filename = f"function_registry_audit_{timestamp}.csv"
    auditor.export_to_csv(csv_filename)

    print(f"📄 Audit table saved to: {csv_filename}")
    print(f"📊 Total functions audited: {len(auditor.audit_records)}")

    # Show summary by package
    package_counts = {}
    for record in auditor.audit_records:
        package = record.top_level_package
        package_counts[package] = package_counts.get(package, 0) + 1

    print("\n📋 Summary by package:")
    for package, count in sorted(package_counts.items()):
        print(f"   {package}: {count} functions")

    return True


def main():
    """Main entry point."""
    print("OpenHCS Function Registry Recache Tool")
    print("=" * 50)
    print("Registry System: Canonical RegistryService")
    print()

    # Step 1: Recache the registry
    recache_success = recache_function_registry()

    if not recache_success:
        print("\n💥 Recache failed!")
        sys.exit(1)

    print("\n🎉 Recache completed successfully!")

    # Step 2: Generate audit table
    audit_success = generate_audit_table()

    if audit_success:
        print("\n✅ Complete success: Registry recached and audit table generated!")
        sys.exit(0)
    else:
        print(
            "\n⚠️  Registry recached successfully, but audit table generation failed!"
        )
        sys.exit(1)


if __name__ == "__main__":
    main()
