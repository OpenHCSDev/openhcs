"""Drive real source compilation, retained control inspection and viewer projections."""

import openhcs

import argparse
from pathlib import Path

import numpy as np
import tifffile

from arraypipe.agent.context import AgentProgressQueue, _compile_inspection_in_process
from arraypipe.agent.dto.common import SCHEMA_VERSION
from arraypipe.agent.dto.execution_connection import ExecutionConnectionSpec
from arraypipe.agent.dto.viewer import ViewerWindowLayerState, ViewerWindowStateResult
from arraypipe.agent.dto.viewer_validation_dto import ViewerWindowValidationRequest
from arraypipe.agent.services.viewer_window_validation import viewer_validation_summary
from arraypipe.array_callable.custom_functions import CustomFunctionManager
from arraypipe.array_pipeline.artifact_inspection import (
    CompiledArtifactInspectionRequest, CompiledArtifactInspectionResponse,
)
from arraypipe.array_steps.function_step import FunctionStep
from arraypipe.config.pipeline_config import (
    GlobalPipelineConfig, PipelineConfig, LazyPathPlanningConfig,
)
from arraypipe.dataset_sources.source_bindings import NamedSourceBinding
from arraypipe.dataset_sources.source_bindings_config import LazySourceBindingsConfig
from arraypipe.dataset_sources.source_bindings_source import SourceBindingsSource
from arraypipe.dataset_sources.source_matchers import SourceFileName, TextContains
from arraypipe.dataset_sources.source_metadata_filters import SourceFilterClause
from arraypipe.dataset_sources.source_selectors import ComponentSelector, SourceSelector
from arraypipe.io.pipeline_document import PipelineDocumentCodec
from arraypipe.orchestrator.compiled_invocation import CompiledBundleInvocation
from arraypipe.runtime.zmq.zmq_compilation import ZMQCompilationResult, ZMQCompileArtifactRecord
from arraypipe.runtime.zmq.zmq_control import (
    ZMQControlRequestContext, handle_zmq_control_message, handles_zmq_control_message,
)
from arraypipe.runtime.zmq.zmq_execution_signature import ExecutionConfigBundle
from arraypipe.runtime.viewer.viewer_payload_summary import ViewerPayloadSummary
from formbridge.contracts import AgentError
from openhcs.application import OpenHCS
from openhcs.domains.microscopy.axes import Microscopy
from zmqruntime.messages import MessageFields


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('root', type=Path, help='Fresh isolated XDG and dataset root')
    args = parser.parse_args()
    root = args.root.resolve()
    source_root = root / 'source'
    source_root.mkdir(parents=True, exist_ok=True)
    pixels = np.arange(81, dtype=np.uint16).reshape(9, 9)
    tifffile.imwrite(source_root / 'A01_s001_probe.tif', pixels)
    data_root = OpenHCS.xdg_paths().data_dir()
    if not data_root.is_relative_to(root):
        raise RuntimeError(f'Custom source storage escaped the isolated root: {data_root}')
    (data_root / 'custom_functions').mkdir(parents=True, exist_ok=True)
    manager = CustomFunctionManager()
    function, = manager.register_from_code(
        Path(__file__).with_name('p115_inspection_identity.py').read_text(),
        persist=True, clear_caches=False, emit_signal=False,
    )
    source = NamedSourceBinding(
        alias='probe',
        selector=SourceSelector(filters=(SourceFilterClause(
            subject=SourceFileName, match_type=TextContains, value='probe',
        ),)),
        component_identity=(ComponentSelector(Microscopy.Channel, '1'),),
    )
    config = PipelineConfig(
        num_workers=1, use_threading=True, dataset_source=SourceBindingsSource,
        source_bindings_config=LazySourceBindingsConfig(bindings=(source,)),
        path_planning_config=LazyPathPlanningConfig(global_output_folder=root / 'outputs'),
    )
    global_config = GlobalPipelineConfig(num_workers=1, use_threading=True)
    document = PipelineDocumentCodec.from_values(
        pipeline_config=config,
        pipeline_steps=[FunctionStep(func=function, name='InspectionImage')],
    )
    document = PipelineDocumentCodec.from_source(PipelineDocumentCodec.render(document))
    progress = AgentProgressQueue()
    compiled = _compile_inspection_in_process(
        dataset_root=source_root, pipeline_document=document, axis_filter=('A01',),
        global_pipeline_config=global_config, progress_queue=progress,
    )
    bundle = compiled.execution_bundle
    if tuple(bundle.axis_ids) != ('A01',) or len(bundle.runtime_contexts['A01'].step_plans) != 1:
        raise RuntimeError('The inspection compiler changed its selected source graph')
    print('REAL_COMPILE', tuple(bundle.axis_ids), len(progress.events),
          type(compiled.source_workspace_projection).__qualname__, flush=True)
    record = ZMQCompileArtifactRecord(
        execution_id='p115-owned-inspection', subject_id=str(source_root),
        compilation_signature='p115-owned-source', debug_replay_signature='p115-owned-source',
        compilation=ZMQCompilationResult(invocation=CompiledBundleInvocation(bundle)),
        configs=ExecutionConfigBundle(global_config, config),
    )
    context = ZMQControlRequestContext(compiled_artifacts={record.execution_id: record})
    request = CompiledArtifactInspectionRequest(record.execution_id).to_dict()
    if not handles_zmq_control_message(request):
        raise RuntimeError('The actual inspection strategy did not register')
    response = handle_zmq_control_message(request, context)
    inspection = CompiledArtifactInspectionResponse.from_control_response(response).inspection
    if inspection.compile_artifact_id != record.execution_id:
        raise RuntimeError('The control projection lost its retained compile identity')
    print('RETAINED_CONTROL_INSPECTION', inspection, flush=True)
    unknown = {MessageFields.TYPE: 'p115-unknown-control-message'}
    if handles_zmq_control_message(unknown):
        raise RuntimeError('The control registry admitted an unknown message')
    try:
        handle_zmq_control_message(unknown, context)
    except ValueError as error:
        print('UNKNOWN_CONTROL_FAILS_LOUD', str(error), flush=True)
    else:
        raise RuntimeError('Unknown control dispatch lost its error')
    connection = ExecutionConnectionSpec()
    validation_request = ViewerWindowValidationRequest.from_fields(
        connection=connection, require_nonzero_payloads=False,
    )
    layers = (
        ViewerWindowLayerState(
            route_key='image', title='Image', mounted=True, item_count=1,
            component_values=({},), component_value_count=1,
            payload_summary_count=1,
            payload_summaries=(ViewerPayloadSummary(
                path=str(source_root / 'A01_s001_probe.tif'), components={},
                shape=tuple(pixels.shape), dtype=str(pixels.dtype), size=int(pixels.size),
                nonzero_count=int(np.count_nonzero(pixels)),
            ),),
        ),
        ViewerWindowLayerState(route_key='pending', title='Pending', mounted=True,
                               item_count=0, pending_update=True),
    )
    state = ViewerWindowStateResult(
        schema_version=SCHEMA_VERSION, connection=connection, observed=True,
        layers=layers, layer_count=len(layers), active_dimension_label_route='image',
    )
    projected = viewer_validation_summary(
        connection=connection, request=validation_request, state=state,
    )
    if projected.valid or tuple(layer.valid for layer in projected.layer_summaries) != (True, False):
        raise RuntimeError(f'Viewer layer validation changed: {projected}')
    print('VIEWER_ORDERED_SUMMARIES',
          [(layer.route_key, summary.valid) for layer, summary in
           zip(state.layers, projected.layer_summaries, strict=True)], flush=True)
    unobserved = ViewerWindowStateResult(
        schema_version=SCHEMA_VERSION, connection=connection,
        errors=(AgentError(code='p115-unobserved', message='No viewer state'),),
    )
    failure = viewer_validation_summary(
        connection=connection, request=validation_request, state=unobserved,
    )
    if failure.observed or failure.errors[0].code != 'p115-unobserved':
        raise RuntimeError('Viewer validation lost the actual observation error')
    print('VIEWER_UNOBSERVED_ERROR', failure.errors, flush=True)


if __name__ == '__main__':
    main()
