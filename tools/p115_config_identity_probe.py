"""Exercise captured config identities through document, discovery and resolution."""

import openhcs
import json
from dataclasses import fields
from pathlib import Path

from arraypipe.config.pipeline_config import GlobalPipelineConfig, PipelineConfig

captured_fields = tuple(field.name for field in fields(GlobalPipelineConfig))
from arraypipe.session.code_document import DatasetManagerOrchestratorCodePayload
from arraypipe.config import pipeline_config as config_module
from arraypipe.dataset_sources.source import DeclaredFileSource
from arraypipe.dataset_sources.source_bindings_config import (
    EMPTY_SOURCE_BINDINGS, SourceBindingsConfig, StepSourceBindingsConfig,
)
from arraypipe.orchestrator.orchestrator import PipelineOrchestrator
from objectstate import ObjectState
from objectstate.global_config import set_global_config
from openhcs.domains.microscopy.axes import Microscopy


def main() -> None:
    print('CAPTURED_ROOT', id(GlobalPipelineConfig), captured_fields, flush=True)
    print('DOCUMENT_ROOT', id(config_module.GlobalPipelineConfig), flush=True)
    if GlobalPipelineConfig is not config_module.GlobalPipelineConfig:
        raise RuntimeError('Importing the document owner replaced a captured config type')
    print('COLD_SOURCE', DeclaredFileSource.require_registered_source(), flush=True)
    print('SOURCE_DEFAULTS', SourceBindingsConfig(), EMPTY_SOURCE_BINDINGS, flush=True)
    if type(EMPTY_SOURCE_BINDINGS) is not StepSourceBindingsConfig:
        raise RuntimeError('The empty declaration retained a superseded step type')
    inherited_fields = {field.name for field in fields(SourceBindingsConfig)}
    step_fields = {field.name: field for field in fields(StepSourceBindingsConfig)}
    for field_name in inherited_fields:
        if step_fields[field_name].default is not None:
            raise RuntimeError(f'The step declaration lost None inheritance for {field_name}')
    if EMPTY_SOURCE_BINDINGS.enabled is not False:
        raise RuntimeError('The step declaration changed its own enabled default')
    if GlobalPipelineConfig is not config_module.GlobalPipelineConfig:
        raise RuntimeError('Discovering sources replaced a captured config type')
    root = max(Path('/home/ts/.cache/agent-scratch/pi-openhcs-api').glob('declared-source-*'), key=lambda path: path.stat().st_mtime_ns)
    concrete = GlobalPipelineConfig(
        processing_config=config_module.ProcessingConfig(variable_components=[Microscopy.Site]),
    )
    lazy = PipelineConfig(
        processing_config=config_module.LazyProcessingConfig(variable_components=[Microscopy.Site]),
    )
    for value in (concrete, lazy):
        resolved, _ = ObjectState.resolve_saved_object(value, ancestor_objects_with_scopes=())
        print('RESOLVED', type(value), type(resolved), resolved.processing_config.variable_components, flush=True)
        if type(resolved) is not GlobalPipelineConfig:
            raise RuntimeError('Saved-object resolution changed the root identity')
        if resolved.processing_config.variable_components != [Microscopy.Site]:
            raise RuntimeError('Saved-object resolution changed the declared stack axis')
    set_global_config(GlobalPipelineConfig, concrete)
    orchestrator = PipelineOrchestrator(root, pipeline_config=lazy, resolved_config=concrete)
    effective = orchestrator.get_effective_config()
    print('EFFECTIVE', type(effective), effective.processing_config.variable_components, flush=True)
    payload = DatasetManagerOrchestratorCodePayload.from_values(
        dataset_paths=[root], global_pipeline_config=concrete,
        per_dataset_configs={root: lazy}, pipeline_data={root: []},
    )
    rendered = DatasetManagerOrchestratorCodePayload.render(payload, clean_mode=True)
    restored = DatasetManagerOrchestratorCodePayload.from_source(rendered)
    print('DOCUMENT', restored.dataset_paths, len(rendered), flush=True)
    if restored.dataset_paths != (str(root),):
        raise RuntimeError('The document changed the dataset scope identity')
    complete = tuple(field.name for field in fields(GlobalPipelineConfig))
    before = json.loads(Path('/home/ts/.cache/agent-scratch/pi-openhcs-api/config-field-order-before.json').read_text())['complete']
    print('CONSTRUCTOR_FIELD_ORDER', complete, flush=True)
    print('FIELD_ORDER_PRESERVED', list(complete) == before, flush=True)
    if list(complete) != before:
        raise RuntimeError('The complete root config changed constructor field order')


if __name__ == '__main__':
    main()
