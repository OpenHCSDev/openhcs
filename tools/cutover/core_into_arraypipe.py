"""One-shot cutover: rewrite openhcs.core imports in saved user files to their arraypipe homes.

openhcs/core moved into arraypipe. OpenHCS's own source was rewritten by NRA;
files a user saved before the move (custom functions, exported pipeline
scripts) still import ``openhcs.core``. Run once, then delete this tool:

    python tools/cutover/core_into_arraypipe.py            # the custom-function store
    python tools/cutover/core_into_arraypipe.py PATH...    # saved pipelines or folders

Each rewritten file is reported; nothing else is touched.
"""

from __future__ import annotations

import re
import sys
from pathlib import Path

MOVED = {
    'openhcs.core.materialization.materialization_path_authorities': 'arraypipe.materialization.materialization_path_authorities',
    'openhcs.core.io.virtual_workspace_source_metadata_entries': 'arraypipe.io.virtual_workspace_source_metadata_entries',
    'openhcs.core.artifact_store.runtime_execution_validation': 'arraypipe.artifact_store.runtime_execution_validation',
    'openhcs.core.dataset_sources.workspace_metadata_document': 'arraypipe.dataset_sources.workspace_metadata_document',
    'openhcs.core.materialization.materialization_authorities': 'arraypipe.materialization.materialization_authorities',
    'openhcs.core.materialization.tiff_stack_axis_projection': 'arraypipe.materialization.tiff_stack_axis_projection',
    'openhcs.core.source.workspace_source_projection_entries': 'arraypipe.source.workspace_source_projection_entries',
    'openhcs.core.orchestrator.bundle_visualizer_lifecycle': 'arraypipe.orchestrator.bundle_visualizer_lifecycle',
    'openhcs.core.source.source_workspace_projection_cache': 'arraypipe.source.source_workspace_projection_cache',
    'openhcs.core.artifact_store.runtime_artifact_queries': 'arraypipe.artifact_store.runtime_artifact_queries',
    'openhcs.core.artifact_store.runtime_artifact_records': 'arraypipe.artifact_store.runtime_artifact_records',
    'openhcs.core.callable.function_pattern_normalization': 'arraypipe.callable.function_pattern_normalization',
    'openhcs.core.orchestrator.worker_lane_axis_execution': 'arraypipe.orchestrator.worker_lane_axis_execution',
    'openhcs.core.source.source_binding_candidate_matcher': 'arraypipe.source.source_binding_candidate_matcher',
    'openhcs.core.source.source_binding_matched_image_set': 'arraypipe.source.source_binding_matched_image_set',
    'openhcs.core.steps.function_artifact_materialization': 'arraypipe.steps.function_artifact_materialization',
    'openhcs.core.artifact_store.runtime_artifact_inputs': 'arraypipe.artifact_store.runtime_artifact_inputs',
    'openhcs.core.callable.invocation_contract_providers': 'arraypipe.callable.invocation_contract_providers',
    'openhcs.core.dataset_sources.source_bindings_source': 'arraypipe.dataset_sources.source_bindings_source',
    'openhcs.core.orchestrator.bundle_dataset_validation': 'arraypipe.orchestrator.bundle_dataset_validation',
    'openhcs.core.orchestrator.worker_executor_resources': 'arraypipe.orchestrator.worker_executor_resources',
    'openhcs.core.artifact_store.runtime_artifact_batch': 'arraypipe.artifact_store.runtime_artifact_batch',
    'openhcs.core.orchestrator.bundle_execution_results': 'arraypipe.orchestrator.bundle_execution_results',
    'openhcs.core.orchestrator.fork_worker_lane_runners': 'arraypipe.orchestrator.fork_worker_lane_runners',
    'openhcs.core.pipeline.materialization_flag_planner': 'arraypipe.pipeline.materialization_flag_planner',
    'openhcs.core.pipeline.resolved_pipeline_definition': 'arraypipe.pipeline.resolved_pipeline_definition',
    'openhcs.core.artifact_store.runtime_export_models': 'arraypipe.artifact_store.runtime_export_models',
    'openhcs.core.callable.callable_declaration_values': 'arraypipe.callable.callable_declaration_values',
    'openhcs.core.callable.callable_request_decorators': 'arraypipe.callable.callable_request_decorators',
    'openhcs.core.config.streaming_config_declarations': 'arraypipe.config.streaming_config_declarations',
    'openhcs.core.io.virtual_workspace_metadata_schema': 'arraypipe.io.virtual_workspace_metadata_schema',
    'openhcs.core.materialization.viewer_stream_kwargs': 'arraypipe.materialization.viewer_stream_kwargs',
    'openhcs.core.payload.runtime_source_binding_cache': 'arraypipe.payload.runtime_source_binding_cache',
    'openhcs.core.pipeline.funcstep_contract_validator': 'arraypipe.pipeline.funcstep_contract_validator',
    'openhcs.core.io.virtual_workspace_source_entries': 'arraypipe.io.virtual_workspace_source_entries',
    'openhcs.core.materialization.tiff_stack_metadata': 'arraypipe.materialization.tiff_stack_metadata',
    'openhcs.core.object_labels.runtime_relationships': 'arraypipe.object_labels.runtime_relationships',
    'openhcs.core.orchestrator.dataset_step_execution': 'arraypipe.orchestrator.dataset_step_execution',
    'openhcs.core.callable.compiled_function_pattern': 'arraypipe.callable.compiled_function_pattern',
    'openhcs.core.context.step_execution_observation': 'arraypipe.context.step_execution_observation',
    'openhcs.core.dataset_sources.workspace_metadata': 'arraypipe.dataset_sources.workspace_metadata',
    'openhcs.core.orchestrator.worker_lane_execution': 'arraypipe.orchestrator.worker_lane_execution',
    'openhcs.core.source.source_workspace_projection': 'arraypipe.source.source_workspace_projection',
    'openhcs.core.materialization.csv_row_rendering': 'arraypipe.materialization.csv_row_rendering',
    'openhcs.core.materialization.input_projections': 'arraypipe.materialization.input_projections',
    'openhcs.core.callable.compiled_function_group': 'arraypipe.callable.compiled_function_group',
    'openhcs.core.callable.custom_function_runtime': 'arraypipe.callable.custom_function_runtime',
    'openhcs.core.callable.function_pattern_syntax': 'arraypipe.callable.function_pattern_syntax',
    'openhcs.core.callable.function_step_transport': 'arraypipe.callable.function_step_transport',
    'openhcs.core.callable.preparation_cache_batch': 'arraypipe.callable.preparation_cache_batch',
    'openhcs.core.callable.runtime_adapter_request': 'arraypipe.callable.runtime_adapter_request',
    'openhcs.core.callable.runtime_batch_contracts': 'arraypipe.callable.runtime_batch_contracts',
    'openhcs.core.callable.runtime_batch_executors': 'arraypipe.callable.runtime_batch_executors',
    'openhcs.core.callable.runtime_callable_policy': 'arraypipe.callable.runtime_callable_policy',
    'openhcs.core.dataset_sources.workspace_format': 'arraypipe.dataset_sources.workspace_format',
    'openhcs.core.orchestrator.worker_lane_runners': 'arraypipe.orchestrator.worker_lane_runners',
    'openhcs.core.payload.image_file_serialization': 'arraypipe.payload.image_file_serialization',
    'openhcs.core.pipeline.step_attribute_stripper': 'arraypipe.pipeline.step_attribute_stripper',
    'openhcs.core.source.source_pattern_resolution': 'arraypipe.source.source_pattern_resolution',
    'openhcs.core.steps.stream_component_semantics': 'arraypipe.steps.stream_component_semantics',
    'openhcs.core.callable.function_step_document': 'arraypipe.callable.function_step_document',
    'openhcs.core.config.streaming_config_factory': 'arraypipe.config.streaming_config_factory',
    'openhcs.core.source.source_binding_selection': 'arraypipe.source.source_binding_selection',
    'openhcs.core.source.source_binding_workspace': 'arraypipe.source.source_binding_workspace',
    'openhcs.core.source.source_universe_requests': 'arraypipe.source.source_universe_requests',
    'openhcs.core.artifact_store.runtime_exports': 'arraypipe.artifact_store.runtime_exports',
    'openhcs.core.callable.callable_declarations': 'arraypipe.callable.callable_declarations',
    'openhcs.core.callable.library_contract_call': 'arraypipe.callable.library_contract_call',
    'openhcs.core.dataset_sources.dataset_scopes': 'arraypipe.dataset_sources.dataset_scopes',
    'openhcs.core.payload.image_uint8_conversion': 'arraypipe.payload.image_uint8_conversion',
    'openhcs.core.pipeline.artifact_declarations': 'arraypipe.pipeline.artifact_declarations',
    'openhcs.core.source.source_bindings_preview': 'arraypipe.source.source_bindings_preview',
    'openhcs.core.steps.function_output_identity': 'arraypipe.steps.function_output_identity',
    'openhcs.core.steps.function_output_manifest': 'arraypipe.steps.function_output_manifest',
    'openhcs.core.artifact_store.runtime_stores': 'arraypipe.artifact_store.runtime_stores',
    'openhcs.core.callable.callable_preparation': 'arraypipe.callable.callable_preparation',
    'openhcs.core.callable.catalog_declarations': 'arraypipe.callable.catalog_declarations',
    'openhcs.core.callable.invocation_artifacts': 'arraypipe.callable.invocation_artifacts',
    'openhcs.core.callable.processing_contracts': 'arraypipe.callable.processing_contracts',
    'openhcs.core.execution.worker_start_policy': 'arraypipe.execution.worker_start_policy',
    'openhcs.core.io.virtual_workspace_metadata': 'arraypipe.io.virtual_workspace_metadata',
    'openhcs.core.materialization.backend_saver': 'arraypipe.materialization.backend_saver',
    'openhcs.core.orchestrator.bundle_execution': 'arraypipe.orchestrator.bundle_execution',
    'openhcs.core.orchestrator.execution_result': 'arraypipe.orchestrator.execution_result',
    'openhcs.core.orchestrator.worker_execution': 'arraypipe.orchestrator.worker_execution',
    'openhcs.core.payload.runtime_image_loading': 'arraypipe.payload.runtime_image_loading',
    'openhcs.core.source.source_binding_context': 'arraypipe.source.source_binding_context',
    'openhcs.core.callable.callable_decorators': 'arraypipe.callable.callable_decorators',
    'openhcs.core.callable.catalog_eligibility': 'arraypipe.callable.catalog_eligibility',
    'openhcs.core.config.streaming_config_base': 'arraypipe.config.streaming_config_base',
    'openhcs.core.dataset_sources.plane_stores': 'arraypipe.dataset_sources.plane_stores',
    'openhcs.core.execution.compiled_execution': 'arraypipe.execution.compiled_execution',
    'openhcs.core.execution.compiled_step_plan': 'arraypipe.execution.compiled_step_plan',
    'openhcs.core.materialization.source_stems': 'arraypipe.materialization.source_stems',
    'openhcs.core.orchestrator.worker_commands': 'arraypipe.orchestrator.worker_commands',
    'openhcs.core.pipeline.compilation_session': 'arraypipe.pipeline.compilation_session',
    'openhcs.core.source.source_set_assemblers': 'arraypipe.source.source_set_assemblers',
    'openhcs.core.callable.function_reference': 'arraypipe.callable.function_reference',
    'openhcs.core.materialization.csv_outputs': 'arraypipe.materialization.csv_outputs',
    'openhcs.core.materialization.persistence': 'arraypipe.materialization.persistence',
    'openhcs.core.pipeline.function_contracts': 'arraypipe.pipeline.function_contracts',
    'openhcs.core.artifacts.input_projection': 'arraypipe.artifacts.input_projection',
    'openhcs.core.callable.callable_contract': 'arraypipe.callable.callable_contract',
    'openhcs.core.callable.function_patterns': 'arraypipe.callable.function_patterns',
    'openhcs.core.context.processing_context': 'arraypipe.context.processing_context',
    'openhcs.core.pipeline.artifact_planning': 'arraypipe.pipeline.artifact_planning',
    'openhcs.core.progress.live_measurements': 'arraypipe.progress.live_measurements',
    'openhcs.core.progress.runtime_artifacts': 'arraypipe.progress.runtime_artifacts',
    'openhcs.core.callable.registry_service': 'arraypipe.callable.registry_service',
    'openhcs.core.callable.runtime_adapters': 'arraypipe.callable.runtime_adapters',
    'openhcs.core.callable.unified_registry': 'arraypipe.callable.unified_registry',
    'openhcs.core.execution.input_workspace': 'arraypipe.execution.input_workspace',
    'openhcs.core.materialization.contracts': 'arraypipe.materialization.contracts',
    'openhcs.core.orchestrator.orchestrator': 'arraypipe.orchestrator.orchestrator',
    'openhcs.core.orchestrator.worker_lanes': 'arraypipe.orchestrator.worker_lanes',
    'openhcs.core.source.source_set_records': 'arraypipe.source.source_set_records',
    'openhcs.core.steps.pattern_group_scope': 'arraypipe.steps.pattern_group_scope',
    'openhcs.core.steps.stream_output_batch': 'arraypipe.steps.stream_output_batch',
    'openhcs.core.steps.function_execution': 'arraypipe.steps.function_execution',
    'openhcs.core.util.artifact_inspection': 'arraypipe.util.artifact_inspection',
    'openhcs.core.materialization.options': 'arraypipe.materialization.options',
    'openhcs.core.materialization.outputs': 'arraypipe.materialization.outputs',
    'openhcs.core.config.config_document': 'arraypipe.config.config_document',
    'openhcs.core.config.pipeline_config': 'arraypipe.config.pipeline_config',
    'openhcs.core.dataset_sources.source': 'arraypipe.dataset_sources.source',
    'openhcs.core.io.pycodify_formatters': 'arraypipe.io.pycodify_formatters',
    'openhcs.core.io.result_file_formats': 'arraypipe.io.result_file_formats',
    'openhcs.core.steps.function_outputs': 'arraypipe.steps.function_outputs',
    'openhcs.core.steps.function_runtime': 'arraypipe.steps.function_runtime',
    'openhcs.core.steps.metadata_targets': 'arraypipe.steps.metadata_targets',
    'openhcs.core.util.step_dependencies': 'arraypipe.util.step_dependencies',
    'openhcs.core.components.validation': 'arraypipe.components.validation',
    'openhcs.core.pipeline.path_planner': 'arraypipe.pipeline.path_planner',
    'openhcs.core.io.pipeline_document': 'arraypipe.io.pipeline_document',
    'openhcs.core.materialization.core': 'arraypipe.materialization.core',
    'openhcs.core.artifacts.relations': 'arraypipe.artifacts.payload_relations',
    'openhcs.core.config.config_cache': 'arraypipe.config.config_cache',
    'openhcs.core.steps.function_step': 'arraypipe.steps.function_step',
    'openhcs.core.io.pipeline_import': 'arraypipe.io.pipeline_import',
    'openhcs.core.debug.debug_views': 'arraypipe.debug.debug_views',
    'openhcs.core.memory.decorators': 'arraypipe.memory.decorators',
    'openhcs.core.pipeline.compiler': 'arraypipe.pipeline.compiler',
    'openhcs.core.steps.function_io': 'arraypipe.steps.function_io',
    'openhcs.core.axes.axis_filter': 'arraypipe.axes.axis_filter',
    'openhcs.core.artifacts.kinds': 'arraypipe.artifacts.payload_kinds',
    'openhcs.core.dataset_sources': 'arraypipe.dataset_sources',
    'openhcs.core.materialization': 'arraypipe.materialization',
    'openhcs.core.artifact_store': 'arraypipe.artifact_store',
    'openhcs.core.steps.abstract': 'arraypipe.steps.abstract',
    'openhcs.core.object_labels': 'arraypipe.object_labels',
    'openhcs.core.measurements': 'arraypipe.measurements',
    'openhcs.core.orchestrator': 'arraypipe.orchestrator',
    'openhcs.core.equivalence': 'arraypipe.equivalence',
    'openhcs.core.components': 'arraypipe.components',
    'openhcs.core.artifacts': 'arraypipe.artifacts',
    'openhcs.core.constants': 'arraypipe.payload.image_extensions',
    'openhcs.core.execution': 'arraypipe.execution',
    'openhcs.core.callable': 'arraypipe.callable',
    'openhcs.core.pipeline': 'arraypipe.pipeline',
    'openhcs.core.progress': 'arraypipe.progress',
    'openhcs.core.context': 'arraypipe.context',
    'openhcs.core.payload': 'arraypipe.payload',
    'openhcs.core.config': 'arraypipe.config',
    'openhcs.core.memory': 'arraypipe.memory',
    'openhcs.core.source': 'arraypipe.source',
    'openhcs.core.debug': 'arraypipe.debug',
    'openhcs.core.steps': 'arraypipe.steps',
    'openhcs.core.axes': 'arraypipe.axes',
    'openhcs.core.util': 'arraypipe.util',
    'openhcs.core.io': 'arraypipe.io',
    'openhcs.core': 'arraypipe',
}


def rewrite(text: str) -> str:
    return re.sub(
        r"\bopenhcs\.core(?:\.\w+)*",
        lambda match: next(
            new + match.group(0)[len(old):]
            for old, new in MOVED.items()
            if match.group(0) == old or match.group(0).startswith(old + ".")
        ),
        text,
    )


def python_files(paths: list[Path]):
    for path in paths:
        if path.is_dir():
            yield from sorted(path.rglob("*.py"))
        elif path.suffix == ".py":
            yield path


def main(argv: list[str]) -> int:
    if argv:
        roots = [Path(arg) for arg in argv]
    else:
        from openhcs.processing.custom_functions.manager import CustomFunctionManager

        roots = [CustomFunctionManager.default_storage_directory()]
    for path in python_files(roots):
        text = path.read_text()
        new = rewrite(text)
        if new != text:
            path.write_text(new)
            print(f"rewrote {path}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
