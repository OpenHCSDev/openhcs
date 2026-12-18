"""Real scalar aggregation through the installed compiler/runtime/export owners.

Tiny synthetic input only; no native/viewer, altered geometry or prebuilt runtime
record. The original source-schema parser must admit genuinely collapsed Z while
the normal image writer preserves all four pass-through source planes.
"""

from arraypipe.agent.context import AgentProgressQueue
from arraypipe.agent.services.artifact_plan_inspection_service import (
    CompileInspectionInput,
    InProcessCompileInspectionGateway,
)
from arraypipe.artifacts.main_flow_specs import MainFlowStackOutputSpec
from arraypipe.array_artifacts.payload_kinds import ImageArtifactType
from arraypipe.axes.axis_declarations import Ungrouped
from arraypipe.array_callable.custom_functions.manager import register_custom_function
from arraypipe.callable.custom_functions.runtime_registry import CustomFunctionRuntimeRegistry
from arraypipe.array_callable.processing_contracts import Pure3DContract
from arraypipe.config.input_source import ReadPipelineStart
from arraypipe.dataset_sources.source_bindings_config import LazySourceBindingsConfig
from arraypipe.config.pipeline_config import (
    GlobalPipelineConfig,
    LazyProcessingConfig,
    PipelineConfig,
)
from arraypipe.dataset_sources.source_bindings_source import SourceBindingsSource
from arraypipe.io.pipeline_document import PipelineDocumentCodec
from arraypipe.materialization.contracts import MaterializationSpec
from arraypipe.materialization.options import CsvOptions
from arraypipe.memory import numpy as numpy_function
from arraypipe.orchestrator.execution_result import MergeAllRuntimeRecords
from arraypipe.orchestrator.orchestrator import PipelineOrchestrator
from arraypipe.callable.function_contracts import artifact_outputs
from arraypipe.progress.types import ProgressExecutionContext
from arraypipe.dataset_sources.source_bindings import NamedSourceBinding
from arraypipe.dataset_sources.source_matchers import FromFileName
from arraypipe.dataset_sources.source_metadata_filters import MetadataExtractionRule
from arraypipe.dataset_sources.source_selectors import (
    ComponentSelector,
    SourceSelector,
)

from csv import DictReader
from hashlib import sha256
from pathlib import Path

import numpy as np
import pytest
import tifffile
from arraypipe.array_steps.function_step import FunctionStep

from arraypipe.artifacts.kinds import SpecialArtifactType
from openhcs.domains.microscopy.axes import Microscopy


@numpy_function(contract=Pure3DContract)
@artifact_outputs(
    MainFlowStackOutputSpec.output("PassThrough", ImageArtifactType),
    MainFlowStackOutputSpec.output(
        "VolumeScalar609", SpecialArtifactType,
        materialization=MaterializationSpec(CsvOptions()),
    ),
)
def volume_scalar_609(image: np.ndarray):
    """Return the actual whole-stack sum and voxel count, retaining main flow."""
    return image, ({"volume_sum": int(image.sum()), "voxel_count": int(image.size)},)


@pytest.mark.parametrize("group_by", [Ungrouped, Microscopy.Channel])
def test_real_z_aggregation_persists_scalar_and_unchanged_source_planes(tmp_path, group_by):
    source = tmp_path / "input"
    source.mkdir()
    pixels = np.arange(140, dtype=np.uint16).reshape(4, 5, 7)
    originals = []
    for index, plane in enumerate(pixels, 1):
        image = source / f"A01_s001_w1_z{index:03d}_t001.tif"
        tifffile.imwrite(image, plane)
        originals.append((image, sha256(image.read_bytes()).hexdigest()))

    registered = register_custom_function(volume_scalar_609)
    try:
        document = PipelineDocumentCodec.from_values(
            pipeline_config=PipelineConfig(
                dataset_source=SourceBindingsSource,
                source_bindings_config=LazySourceBindingsConfig(
                    metadata_rules=(MetadataExtractionRule(
                        source=FromFileName,
                        pattern=r"(?P<well>A[0-9]+)_s(?P<site>[0-9]+)_w(?P<channel>[0-9]+)_z(?P<z_index>[0-9]+)_t(?P<timepoint>[0-9]+)",
                    ),),
                    bindings=(NamedSourceBinding(
                        alias="Fixture", selector=SourceSelector(),
                        component_identity=(ComponentSelector(Microscopy.Channel, "1"),),
                    ),),
                ),
            ),
            pipeline_steps=[FunctionStep(
                func=registered, name="Actual volume scalar",
                processing_config=LazyProcessingConfig(
                    variable_components=[Microscopy.ZIndex],
                    group_by=group_by,
                    input_source=ReadPipelineStart,
                ),
            )],
        )
        bundle = InProcessCompileInspectionGateway().compile(CompileInspectionInput(
            plate=source, pipeline_document=document, axis_filter=("A01",),
            global_pipeline_config=GlobalPipelineConfig(num_workers=1, use_threading=True),
            progress_queue=AgentProgressQueue(),
        )).execution_bundle
        context = bundle.runtime_contexts["A01"]
        assert tuple(context.step_plans[0].variable_components) == (Microscopy.ZIndex,)
        orchestrator = PipelineOrchestrator(source, pipeline_config=document.pipeline_config).initialize()
        outcomes = orchestrator.execute_compiled_bundle(
            execution_bundle=bundle, max_workers=1,
            runtime_observation_mode=MergeAllRuntimeRecords,
            progress_queue=AgentProgressQueue(),
            progress_context=ProgressExecutionContext(
                execution_id="source-schema-aggregate-synthetic",
                subject_id=str(source),
            ),
        )
        outcomes.require_success()
        (csv_path,) = tuple(tmp_path.rglob("*VolumeScalar609*details.csv"))
        with csv_path.open(newline="") as stream:
            (row,) = tuple(DictReader(stream))
        assert int(row["volume_sum"]) == int(pixels.sum())
        assert int(row["voxel_count"]) == pixels.size
        assert "_z" not in csv_path.name
        saved = tuple(Path(context.step_plans[0].artifact_images_dir).glob("*PassThrough.tif"))
        assert len(saved) == 4
        for image in saved:
            z_index = int(image.name.split("_z", 1)[1].split("_", 1)[0])
            np.testing.assert_array_equal(tifffile.imread(image), pixels[z_index - 1])
        for image, checksum in originals:
            assert sha256(image.read_bytes()).hexdigest() == checksum
        print("ACTUAL_AGGREGATE_CSV", csv_path, row)
        print("ACTUAL_PASSTHROUGH_TIFFS", *(str(image) for image in saved))
    finally:
        CustomFunctionRuntimeRegistry.remove(volume_scalar_609.__name__)
