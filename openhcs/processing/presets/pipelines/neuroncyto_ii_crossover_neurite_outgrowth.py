"""NeuronCyto II crossover-image neurite-outgrowth demonstration.

The public NeuronCyto II testing archive contains paired, loose TIFF files
without microscope plate metadata.  In ``CrossOvers_Images`` the ``*_w1.tif``
plane is the neuronal cell/neurite signal and ``*_w2.tif`` is the soma/nucleus
signal.  The separate non-crossover folder uses a different plane convention,
so this preset deliberately accepts both exact filenames instead of inferring
biological meaning from ``w1`` or ``w2`` globally.

The compact analysis streams the final source planes, cell bodies, owned
neurites, unified neurons, nuclei, morphology graph, and live measurement
tables to Napari. Typed measurements, ROI labels and graph ROI paths are
materialized in source-pixel units; the loose TIFFs provide no physical
calibration. The top-level well filter bounds loading to the selected
field; the path-planning filter suppresses an otherwise redundant final image
copy while runtime artifacts remain materialized.
"""
from __future__ import annotations


import os
import shutil
import zipfile
from dataclasses import dataclass
from pathlib import Path

from arraypipe.axes.axis_declarations import Ungrouped
from arraypipe.config.input_source import ReadPipelineStart, ReadPreviousStep
from arraypipe.config.pipeline_config import (
    LazyPathPlanningConfig,
    LazyProcessingConfig,
    LazySourceBindingsConfig,
    PipelineConfig,
)
from arraypipe.config.streaming_config_base import LazyPartitionFilterConfig
from arraypipe.dataset_sources.source_bindings_source import SourceBindingsSource
from arraypipe.execution.compiled_step_plan import CompiledStepPlan
from arraypipe.payload.aligned_image_slice_context import AlignedImageSliceContext
from arraypipe.source.source_bindings import NamedSourceBinding
from arraypipe.source.source_matchers import (
    SourceFileName,
    TextEquals,
)
from arraypipe.source.source_metadata_filters import SourceFilterClause
from arraypipe.source.source_selectors import (
    ComponentSelector,
    SourceSelector,
)
from arraypipe.steps.function_step import FunctionStep
from polystore.streaming.identity import StreamProducerIdentity

from openhcs.runtime.viewer.viewer_streaming_configs import LazyNapariStreamingConfig
from openhcs.processing.backends.analysis.neurite_outgrowth import neurite_outgrowth_metaxpress_pixels
from openhcs.processing.backends.analysis.neurite_outgrowth_diagnostics import NEURITE_MORPHOLOGY_OUTPUT
from openhcs.processing.backends.analysis.neurite_outgrowth_settings import (
    NeuriteIllumination,
    PixelCellBodySettings,
    PixelNuclearSettings,
    PixelOutgrowthSettings,
)
from openhcs.processing.backends.processors.numpy_processor import (
    percentile_normalize_plane,
)
from openhcs.processing.presets.demo_contribution import (
    PipelineDemoContribution,
    PresetPipelineInputs,
)
from openhcs.domains.microscopy.axes import Microscopy


@dataclass(frozen=True, slots=True, kw_only=True)
class NeuronCytoIICrossoverInputs(PresetPipelineInputs):
    """Exact local boundary for one field from ``CrossOvers_Images``."""

    image_id: str
    neurite_filename: str
    soma_nuclei_filename: str
    viewer_port: int = 5888


def _exact_source_binding(
    inputs: NeuronCytoIICrossoverInputs,
    *,
    alias: str,
    filename: str,
    channel: str,
) -> NamedSourceBinding:
    """Bind one exact loose TIFF to its declared field/channel identity."""

    return NamedSourceBinding(
        alias=alias,
        selector=SourceSelector(
            filters=(
                SourceFilterClause(
                    subject=SourceFileName,
                    match_type=TextEquals,
                    value=filename,
                ),
            ),
        ),
        component_identity=(
            ComponentSelector(Microscopy.Well, inputs.image_id),
            ComponentSelector(Microscopy.Site, "1"),
            ComponentSelector(Microscopy.Channel, channel),
            ComponentSelector(Microscopy.ZIndex, "1"),
            ComponentSelector(Microscopy.Timepoint, "1"),
        ),
    )


def build_neuroncyto_ii_crossover_demo(
    inputs: NeuronCytoIICrossoverInputs,
) -> tuple[PipelineConfig, list[FunctionStep]]:
    """Build the compact two-channel crossover analysis and viewer demo."""

    output_root = inputs.output_root.expanduser().resolve()
    source_bindings = (
        _exact_source_binding(
            inputs,
            alias="NeuriteCellSignal",
            filename=inputs.neurite_filename,
            channel="1",
        ),
        _exact_source_binding(
            inputs,
            alias="SomaNucleiSignal",
            filename=inputs.soma_nuclei_filename,
            channel="2",
        ),
    )
    pipeline_config = PipelineConfig(
        dataset_source=SourceBindingsSource,
        partition_filter_config=LazyPartitionFilterConfig(partition_filter=inputs.image_id),
        path_planning_config=LazyPathPlanningConfig(
            partition_filter=0,
            global_output_folder=output_root,
        ),
        materialization_results_path=Path("results"),
        materialize_runtime_artifacts=True,
        source_bindings_config=LazySourceBindingsConfig(bindings=source_bindings),
    )
    step = FunctionStep(
        name="NeuronCyto II Crossover Neurite Outgrowth",
        func=(
            neurite_outgrowth_metaxpress_pixels,
            {
                "neurite_channel_index": 0,
                "illumination": NeuriteIllumination.FLUORESCENCE,
                "cell_body": PixelCellBodySettings(
                    approximate_max_width=36.0,
                    minimum_area=45.0,
                    intensity_above_local_background=20.0,
                    channel_index=0,
                ),
                "outgrowth": PixelOutgrowthSettings(
                    maximum_width=5.0,
                    intensity_above_local_background=8.0,
                    minimum_cell_growth_to_log_as_significant=8.0,
                    candidate_threshold_correction_factor=0.22,
                    candidate_hysteresis_seed_correction_factor=0.25,
                ),
                "use_nuclear_stain": True,
                "nuclear_stain": PixelNuclearSettings(
                    channel_index=1,
                    approx_min_width=5.0,
                    approx_max_width=32.0,
                    intensity_above_local_background=24.0,
                ),
            },
        ),
        processing_config=LazyProcessingConfig(
            variable_components=[Microscopy.Channel],
            group_by=Ungrouped,
            input_source=ReadPipelineStart,
        ),
        napari_streaming_config=LazyNapariStreamingConfig(
            enabled=True,
            persistent=True,
            port=inputs.viewer_port,
            colormap="magma",
        ),
    )
    return pipeline_config, [step]


def neuroncyto_ii_crossover_demo_contribution(
    *,
    session_root: Path,
) -> PipelineDemoContribution:
    """Contribute field 15 to an explicitly requested showcase session.

    Set ``OPENHCS_NEURONCYTO_II_TEST_ARCHIVE`` to override the default
    OpenHCS dataset-cache location.  The returned preparation hook extracts
    only the two declared field planes into the caller-owned session directory;
    it never runs analysis or mutates the source archive.
    """

    demo_id = "neuroncyto_ii_crossover_neurite_outgrowth"
    default_archive = (
        Path.home()
        / ".cache"
        / "openhcs"
        / "datasets"
        / "neuroncyto_ii"
        / "Testing image.zip"
    )
    archive_path = Path(
        os.environ.get("OPENHCS_NEURONCYTO_II_TEST_ARCHIVE", default_archive)
    ).expanduser()
    if not archive_path.is_file():
        raise FileNotFoundError(
            "NeuronCyto II test archive not found at "
            f"{archive_path}. Set OPENHCS_NEURONCYTO_II_TEST_ARCHIVE to the "
            "official 'Testing image.zip' download."
        )

    resolved_session_root = session_root.expanduser().resolve()
    plate_path = (
        resolved_session_root
        / "plates"
        / ("NeuronCyto II crossover neurite morphology")
    )
    output_root = resolved_session_root / "outputs" / demo_id
    archive_members = {
        "15_w1.tif": "Testing image/CrossOvers_Images/15_w1.tif",
        "15_w2.tif": "Testing image/CrossOvers_Images/15_w2.tif",
    }

    def prepare() -> None:
        plate_path.mkdir(parents=True, exist_ok=True)
        with zipfile.ZipFile(archive_path) as archive:
            missing = tuple(
                member
                for member in archive_members.values()
                if member not in archive.namelist()
            )
            if missing:
                raise FileNotFoundError(
                    f"NeuronCyto II archive {archive_path} is missing declared "
                    f"members: {missing}"
                )
            for filename, member in archive_members.items():
                with (
                    archive.open(member) as source,
                    (plate_path / filename).open("wb") as destination,
                ):
                    shutil.copyfileobj(source, destination)

    inputs = NeuronCytoIICrossoverInputs(
        plate_path=plate_path,
        output_root=output_root,
        image_id="Image15",
        neurite_filename="15_w1.tif",
        soma_nuclei_filename="15_w2.tif",
        viewer_port=5888,
    )
    pipeline_config, compact_steps = build_neuroncyto_ii_crossover_demo(inputs)
    contrast_step_name = "Percentile-normalized neurite signal"
    contrast_step = FunctionStep(
        name=contrast_step_name,
        func=(
            percentile_normalize_plane,
            {
                "plane_index": 0,
                "low_percentile": 1.0,
                "high_percentile": 99.8,
                "target_max": 255.0,
            },
        ),
        processing_config=LazyProcessingConfig(
            variable_components=[Microscopy.Channel],
            group_by=Ungrouped,
            input_source=ReadPipelineStart,
        ),
        napari_streaming_config=LazyNapariStreamingConfig(
            enabled=True,
            persistent=True,
            port=inputs.viewer_port,
            colormap="magma",
        ),
    )
    compact_step = compact_steps[0]
    analysis_step = FunctionStep(
        name=compact_step.name,
        func=compact_step.func,
        processing_config=LazyProcessingConfig(
            variable_components=[Microscopy.Channel],
            group_by=Ungrouped,
            input_source=ReadPreviousStep,
        ),
        napari_streaming_config=compact_step.napari_streaming_config,
    )
    pipeline_steps = [contrast_step, analysis_step]
    return PipelineDemoContribution(
        demo_id=demo_id,
        title="NeuronCyto II crossover neurite morphology",
        plate_path=plate_path,
        pipeline_config=pipeline_config,
        pipeline_steps=tuple(pipeline_steps),
        presentation_identity=StreamProducerIdentity.pipeline_output(
            output_kind=(
                CompiledStepPlan.ARTIFACT_OUTPUT_KIND
            ),
            output_key=NEURITE_MORPHOLOGY_OUTPUT.name,
            projection_key=NEURITE_MORPHOLOGY_OUTPUT.name,
            step_name=analysis_step.name,
            pipeline_position=None,
            artifact_kind=NEURITE_MORPHOLOGY_OUTPUT.artifact_type.value,
        ),
        supporting_presentation_identities=(
            StreamProducerIdentity.pipeline_output(
                output_kind=AlignedImageSliceContext.MAIN_FLOW_OUTPUT_KIND,
                output_key=AlignedImageSliceContext.ANONYMOUS_MAIN_FLOW_OUTPUT_KEY,
                projection_key=AlignedImageSliceContext.MAIN_FLOW_OUTPUT_KIND,
                step_name=contrast_step.name,
                pipeline_position=None,
            ),
        ),
        prepare=prepare,
    )


# Edit this single boundary after extracting the public ``Testing image.zip``.
example_inputs = NeuronCytoIICrossoverInputs(
    plate_path=Path("path/to/Testing image/CrossOvers_Images"),
    output_root=Path("openhcs_neuroncyto_ii_output"),
    image_id="Image15",
    neurite_filename="15_w1.tif",
    soma_nuclei_filename="15_w2.tif",
    viewer_port=5888,
)

plate_path = example_inputs.plate_path.expanduser().resolve()
pipeline_config, pipeline_steps = build_neuroncyto_ii_crossover_demo(example_inputs)
