"""CellProfiler neurite outgrowth for a loose Opera Phenix image export.

This example is for selected Opera Phenix TIFFs that were copied without the
plate's ``Index.xml``. A complete Opera Phenix plate should use
``OperaPhenixHandler`` instead of reconstructing its identities here.

Edit ``example_inputs`` for the local plate, exact filenames, axis identities,
output directory, and viewer port. Set ``map2=None`` for a two-channel workflow
where SMI312 delineates neuronal bodies and neurites; the compact MetaXpress
preset additionally uses Hoechst as nuclear seeds. Provide MAP2 to use its
neuronal-body signal instead. The top-level well filter bounds loading to one
well. Step checkpoint and viewer filters are intentionally unset so they inherit
that same scope; path-planning filter zero suppresses the ordinary final image
copy while typed measurements and object labels remain materialized.
"""
from __future__ import annotations


import os
import shutil
from dataclasses import dataclass, field
from pathlib import Path

from arraypipe.config.input_source import ReadPipelineStart
from arraypipe.source.source_matchers import (
    SourceFileName,
    TextEquals,
)
from arraypipe.source.source_metadata_filters import SourceFilterClause
from arraypipe.source.source_selectors import (
    ComponentSelector,
    SourceSelector,
)
from arraypipe.source.source_voxel_spacing import SourceVoxelSpacing
from polystore.streaming.identity import StreamProducerIdentity

from openhcs.core.callable.function_pattern_syntax import AuthoredFunctionPattern
from openhcs.core.dataset_sources.source_bindings_source import SourceBindingsSource
from openhcs.core.artifacts.kinds import ImageArtifactType, ObjectLabelsArtifactType
from openhcs.runtime.viewer.viewer_streaming_configs import LazyNapariStreamingConfig
from openhcs.core.config.pipeline_config import (
    LazyPathPlanningConfig,
    LazyProcessingConfig,
    LazyStepMaterializationConfig,
    PipelineConfig,
    LazySourceBindingsConfig,
    LazyStepSourceBindingsConfig,
)
from openhcs.core.config.streaming_config_base import LazyPartitionFilterConfig
from openhcs.core.callable.invocation_artifacts import ArtifactDeclarationStepContext
from openhcs.core.payload.aligned_image_slice_context import AlignedImageSliceContext
from openhcs.core.source.source_bindings import NamedSourceBinding
from openhcs.core.execution.compiled_step_plan import CompiledStepPlan
from openhcs.core.steps.function_step import FunctionStep
from openhcs.processing.backends.analysis.neurite_outgrowth_settings import CELLPROFILER_NEURITE_ENGINE_PROFILE
from openhcs.processing.backends.cellprofiler.enhancement.feature_enhancement import enhance_or_suppress_features
from openhcs.processing.backends.cellprofiler.intensity_family.image_intensity import measure_image_intensity
from openhcs.processing.backends.cellprofiler.io_and_display.spreadsheet_export import export_to_spreadsheet
from openhcs.processing.backends.cellprofiler.morphology_family.medial_axis import medialaxis
from openhcs.processing.backends.cellprofiler.morphology_family.skeleton import measure_object_skeleton_with_branchpoint_image
from openhcs.processing.backends.cellprofiler.segmentation.primary_objects import identify_primary_objects
from openhcs.processing.backends.cellprofiler.segmentation.secondary import (
    IdentifySecondaryObjectsModule,
    identify_secondary_objects,
)
from openhcs.processing.backends.cellprofiler.thresholding_family.thresholding import (
    threshold,
)
from openhcs.processing.presets.demo_contribution import PipelineDemoContribution
from openhcs.domains.microscopy.axes import Microscopy

NEURITE_BRANCHPOINT_IMAGE_NAME = "NeuriteBranchpoints"


@dataclass(frozen=True, slots=True)
class SemanticImageSource:
    """One semantic channel reconstructed from an exact loose-export file."""

    alias: str
    filename: str
    channel: str


@dataclass(frozen=True, slots=True)
class LooseOperaPhenixNeuriteInputs:
    """Portable input and output boundary for this example pipeline."""

    plate_path: Path
    output_root: Path
    well: str
    site: str
    z_index: str
    timepoint: str
    viewer_port: int
    hoechst: SemanticImageSource
    map2: SemanticImageSource | None
    smi312: SemanticImageSource
    neurite_candidate_threshold_correction_factor: float = 0.05
    source_voxel_spacing: SourceVoxelSpacing = field(default_factory=SourceVoxelSpacing)
    """Calibration of the copied TIFFs, which lose it with ``Index.xml``.

    Physical-unit callables (the MetaXpress recipe) require a micrometer
    spacing; an empty spacing declares the export uncalibrated.
    """

    @property
    def cell_body_source(self) -> SemanticImageSource:
        """Use MAP2 bodies when supplied, otherwise use the SMI312 cell signal."""

        return self.smi312 if self.map2 is None else self.map2

    @property
    def channel_stack(self) -> tuple[SemanticImageSource, ...]:
        """Authoritative semantic order of the assembled channel stack."""

        return tuple(
            source
            for source in (self.hoechst, self.map2, self.smi312)
            if source is not None
        )

    def channel_index(self, source: SemanticImageSource) -> int:
        """Resolve a semantic source against the owned assembled-stack order."""

        return self.channel_stack.index(source)


def _exact_image_binding(
    source: SemanticImageSource,
    inputs: LooseOperaPhenixNeuriteInputs,
) -> NamedSourceBinding:
    return NamedSourceBinding(
        alias=source.alias,
        selector=SourceSelector(
            filters=(
                SourceFilterClause(
                    subject=SourceFileName,
                    match_type=TextEquals,
                    value=source.filename,
                ),
            ),
        ),
        component_identity=(
            ComponentSelector(Microscopy.Well, inputs.well),
            ComponentSelector(Microscopy.Site, inputs.site),
            ComponentSelector(Microscopy.Channel, source.channel),
            ComponentSelector(Microscopy.ZIndex, inputs.z_index),
            ComponentSelector(Microscopy.Timepoint, inputs.timepoint),
        ),
    )


def _named_source(alias: str) -> LazyStepSourceBindingsConfig:
    return LazyStepSourceBindingsConfig(
        enabled=True,
        bindings=(NamedSourceBinding(alias=alias),),
    )


def _qc_stream(
    inputs: LooseOperaPhenixNeuriteInputs,
    colormap: str,
) -> LazyNapariStreamingConfig:
    return LazyNapariStreamingConfig(
        enabled=True,
        persistent=True,
        port=inputs.viewer_port,
        colormap=colormap,
    )


def _qc_checkpoint(
    output_root: Path,
    sub_dir: str,
) -> LazyStepMaterializationConfig:
    return LazyStepMaterializationConfig(
        enabled=True,
        global_output_folder=output_root,
        sub_dir=sub_dir,
    )


def build_loose_operaphenix_neurite_config(
    inputs: LooseOperaPhenixNeuriteInputs,
) -> PipelineConfig:
    """Build the shared loose-export source and materialization boundary."""

    output_root = inputs.output_root.expanduser().resolve()
    source_bindings = tuple(
        _exact_image_binding(source, inputs) for source in inputs.channel_stack
    )
    return PipelineConfig(
        dataset_source=SourceBindingsSource,
        partition_filter_config=LazyPartitionFilterConfig(partition_filter=inputs.well),
        path_planning_config=LazyPathPlanningConfig(
            partition_filter=0,
            global_output_folder=output_root,
        ),
        materialization_results_path=Path("results"),
        materialize_runtime_artifacts=True,
        source_bindings_config=LazySourceBindingsConfig(
            bindings=source_bindings,
            source_voxel_spacing=inputs.source_voxel_spacing,
        ),
    )


def build_loose_operaphenix_neurite_pipeline(
    inputs: LooseOperaPhenixNeuriteInputs,
) -> tuple[PipelineConfig, list[FunctionStep]]:
    """Build an SMI312-neurite workflow with MAP2 or SMI312 cell bodies."""

    output_root = inputs.output_root.expanduser().resolve()
    pipeline_config = build_loose_operaphenix_neurite_config(inputs)

    engine = CELLPROFILER_NEURITE_ENGINE_PROFILE
    pipeline_steps = [
        FunctionStep(
            name="NeuronBodies",
            func=(
                identify_primary_objects,
                engine.body_detection_kwargs(),
            ),
            processing_config=LazyProcessingConfig(
                input_source=ReadPipelineStart,
            ),
            source_bindings=_named_source(inputs.cell_body_source.alias),
            napari_streaming_config=_qc_stream(inputs, "viridis"),
        ),
        FunctionStep(
            name="SMI312SourceSignal",
            func=(
                measure_image_intensity,
                {
                    "calculate_percentiles": True,
                    "percentiles": (10, 50, 90),
                },
            ),
            processing_config=LazyProcessingConfig(
                input_source=ReadPipelineStart,
            ),
            source_bindings=_named_source(inputs.smi312.alias),
            step_materialization_config=_qc_checkpoint(
                output_root,
                "qc_smi312_signal",
            ),
            napari_streaming_config=_qc_stream(inputs, "magma"),
        ),
        FunctionStep(
            name="EnhancedNeurites",
            func=(
                enhance_or_suppress_features,
                engine.enhancement_kwargs(),
            ),
        ),
        FunctionStep(
            name="NeuriteForeground",
            func=(
                threshold,
                engine.threshold_kwargs(
                    correction_factor=(
                        inputs.neurite_candidate_threshold_correction_factor
                    ),
                ),
            ),
            step_materialization_config=_qc_checkpoint(
                output_root,
                "qc_neurite_mask",
            ),
            napari_streaming_config=_qc_stream(inputs, "gray"),
        ),
        FunctionStep(
            name="NeuriteSkeleton",
            func=medialaxis,
            step_materialization_config=_qc_checkpoint(
                output_root,
                "qc_neurite_skeleton",
            ),
            napari_streaming_config=_qc_stream(inputs, "gray"),
        ),
        FunctionStep(
            name="PerNeuronNeuriteTopology",
            func=(
                measure_object_skeleton_with_branchpoint_image,
                {
                    "fill_small_holes": True,
                    "maximum_hole_size": 10,
                    "branchpoint_image_name": NEURITE_BRANCHPOINT_IMAGE_NAME,
                },
            ),
            napari_streaming_config=_qc_stream(inputs, "gray"),
        ),
        FunctionStep(
            name="UnifiedNeurons",
            func=(
                identify_secondary_objects,
                engine.secondary_kwargs(),
            ),
            processing_config=LazyProcessingConfig(
                input_source=ReadPipelineStart,
            ),
            source_bindings=_named_source(inputs.smi312.alias),
            napari_streaming_config=_qc_stream(inputs, "magma"),
        ),
        FunctionStep(
            name="NeuriteSpreadsheetExport",
            func=(
                export_to_spreadsheet,
                {
                    "add_image_metadata": True,
                    "add_image_file_names": True,
                    "output_directory": "neurite_tables",
                    "export_all_measurement_types": True,
                    "add_filename_prefix": True,
                    "filename_prefix": f"{inputs.well}_Neurite_",
                },
            ),
        ),
    ]
    return pipeline_config, pipeline_steps


def loose_operaphenix_neurite_demo_contribution(
    *,
    session_root: Path,
    source_path: Path | None = None,
) -> PipelineDemoContribution:
    """Contribute the modular CellProfiler neurite workflow to a master run.

    ``source_path`` is the directory containing the three declared loose TIFFs.
    Set ``OPENHCS_LOOSE_OPERAPHENIX_NEURITE_SOURCE`` when invoking the generic
    master runner, whose contributor protocol supplies only ``session_root``.
    """

    demo_id = "loose_operaphenix_cellprofiler_neurite_outgrowth"
    title = "Opera Phenix modular CellProfiler neurite outgrowth"
    configured_source = source_path or os.environ.get(
        "OPENHCS_LOOSE_OPERAPHENIX_NEURITE_SOURCE"
    )
    if configured_source is None:
        raise FileNotFoundError(
            "Loose Opera Phenix neurite source is not configured. Set "
            "OPENHCS_LOOSE_OPERAPHENIX_NEURITE_SOURCE to the directory "
            "containing the declared Hoechst, MAP2, and SMI312 TIFFs."
        )
    resolved_source = Path(configured_source).expanduser().resolve()
    if not resolved_source.is_dir():
        raise FileNotFoundError(
            f"Loose Opera Phenix neurite source directory not found: {resolved_source}."
        )

    resolved_session_root = session_root.expanduser().resolve()
    plate_path = resolved_session_root / "plates" / title
    output_root = resolved_session_root / "outputs" / demo_id
    inputs = LooseOperaPhenixNeuriteInputs(
        plate_path=plate_path,
        output_root=output_root,
        well="R04C09",
        site="11",
        z_index="1",
        timepoint="1",
        viewer_port=5888,
        hoechst=SemanticImageSource(
            alias="Hoechst",
            filename="r04c09f11p01-ch1sk1fk1fl1.tiff",
            channel="1",
        ),
        map2=SemanticImageSource(
            alias="MAP2",
            filename="r04c09f11p01-ch2sk1fk1fl1.tiff",
            channel="2",
        ),
        smi312=SemanticImageSource(
            alias="SMI312",
            filename="r04c09f11p01-ch4sk1fk1fl1.tiff",
            channel="4",
        ),
    )

    def prepare() -> None:
        missing = tuple(
            source.filename
            for source in inputs.channel_stack
            if not (resolved_source / source.filename).is_file()
        )
        if missing:
            raise FileNotFoundError(
                f"Loose Opera Phenix neurite source {resolved_source} is missing "
                f"declared TIFFs: {missing}."
            )
        plate_path.mkdir(parents=True, exist_ok=True)
        for source in inputs.channel_stack:
            shutil.copy2(
                resolved_source / source.filename,
                plate_path / source.filename,
            )

    pipeline_config, pipeline_steps = build_loose_operaphenix_neurite_pipeline(inputs)
    analysis_matches = tuple(
        step
        for step in pipeline_steps
        if AuthoredFunctionPattern.first_callable(step.func) is identify_secondary_objects
    )
    topology_matches = tuple(
        step
        for step in pipeline_steps
        if AuthoredFunctionPattern.first_callable(step.func)
        is measure_object_skeleton_with_branchpoint_image
    )
    if len(analysis_matches) != 1 or len(topology_matches) != 1:
        raise ValueError(
            "Loose Opera Phenix demo requires exactly one secondary-object "
            "analysis and one branchpoint-image topology step."
        )
    analysis_step = analysis_matches[0]
    topology_step = topology_matches[0]
    analysis_step_index = pipeline_steps.index(analysis_step)
    secondary_output_name = (
        IdentifySecondaryObjectsModule.canonical_output_artifact_name(
            artifact_type=ObjectLabelsArtifactType,
            output_position=0,
            block_position=0,
            step_context=ArtifactDeclarationStepContext(
                step_name=analysis_step.name,
                step_index=analysis_step_index,
            ),
        )
    )
    return PipelineDemoContribution(
        demo_id=demo_id,
        title=title,
        plate_path=plate_path,
        pipeline_config=pipeline_config,
        pipeline_steps=tuple(pipeline_steps),
        presentation_identity=StreamProducerIdentity.pipeline_output(
            output_kind=(
                CompiledStepPlan.ARTIFACT_OUTPUT_KIND
            ),
            output_key=secondary_output_name,
            projection_key=secondary_output_name,
            step_name=analysis_step.name,
            pipeline_position=None,
            artifact_kind=ObjectLabelsArtifactType.value,
        ),
        supporting_presentation_identities=(
            StreamProducerIdentity.pipeline_output(
                output_kind=AlignedImageSliceContext.MAIN_FLOW_OUTPUT_KIND,
                output_key=NEURITE_BRANCHPOINT_IMAGE_NAME,
                projection_key=AlignedImageSliceContext.MAIN_FLOW_OUTPUT_KIND,
                step_name=topology_step.name,
                pipeline_position=None,
                artifact_kind=ImageArtifactType.value,
            ),
        ),
        prepare=prepare,
    )


# Edit this one boundary rather than searching through the pipeline declarations.
example_inputs = LooseOperaPhenixNeuriteInputs(
    plate_path=Path("path/to/loose_operaphenix_export"),
    output_root=Path("openhcs_neurite_output"),
    well="R04C09",
    site="11",
    z_index="1",
    timepoint="1",
    viewer_port=5888,
    hoechst=SemanticImageSource(
        alias="Hoechst",
        filename="r04c09f11p01-ch1sk1fk1fl1.tiff",
        channel="1",
    ),
    map2=SemanticImageSource(
        alias="MAP2",
        filename="r04c09f11p01-ch2sk1fk1fl1.tiff",
        channel="2",
    ),
    smi312=SemanticImageSource(
        alias="SMI312",
        filename="r04c09f11p01-ch4sk1fk1fl1.tiff",
        channel="4",
    ),
)

plate_path = example_inputs.plate_path.expanduser().resolve()
pipeline_config, pipeline_steps = build_loose_operaphenix_neurite_pipeline(
    example_inputs
)
