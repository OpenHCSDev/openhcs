from arraypipe.config.input_source import ReadPipelineStart
from arraypipe.config.pipeline_config import LazyProcessingConfig
from arraypipe.array_steps.function_step import FunctionStep

from openhcs.domains.microscopy.axes import Microscopy
from openhcs.processing.backends.assemblers.assemble_stack_cupy import (
    assemble_stack_cupy,
)
from openhcs.processing.backends.pos_gen.ashlar_main_cpu import (
    ashlar_compute_tile_positions_cpu,
)
from openhcs.processing.backends.processors.cupy_processor import (
    create_composite,
    stack_percentile_normalize as stack_percentile_normalize_cupy_processor,
    tophat,
)
from openhcs.processing.backends.processors.numpy_processor import mean_projection
from openhcs.processing.backends.processors.torch_processor import (
    stack_percentile_normalize as stack_percentile_normalize_torch_processor,
)
from openhcs.runtime.viewer.viewer_streaming_configs import LazyNapariStreamingConfig


def build_imx_96_well_neurite_outgrowth_pipeline(position_func) -> list[FunctionStep]:
    """Build the 96-well ImageXpress neurite-outgrowth stitching pipeline."""
    return [
        FunctionStep(
            func=[stack_percentile_normalize_cupy_processor, tophat],
            name="preprocess1",
            napari_streaming_config=LazyNapariStreamingConfig(),
        ),
        FunctionStep(
            func=mean_projection,
            name="z_flatten",
            processing_config=LazyProcessingConfig(
                variable_components=[Microscopy.ZIndex],
            ),
            napari_streaming_config=LazyNapariStreamingConfig(),
        ),
        FunctionStep(
            func=create_composite,
            name="composite",
            processing_config=LazyProcessingConfig(
                variable_components=[Microscopy.Channel],
            ),
            napari_streaming_config=LazyNapariStreamingConfig(),
        ),
        FunctionStep(
            func=(position_func, {"stitch_alpha": 0.2}),
            name="find_stitch_positions",
        ),
        FunctionStep(
            func=[stack_percentile_normalize_torch_processor, tophat],
            name="preprocess2",
            processing_config=LazyProcessingConfig(
                input_source=ReadPipelineStart,
            ),
        ),
        FunctionStep(
            func=assemble_stack_cupy,
            name="assemble",
            napari_streaming_config=LazyNapariStreamingConfig(),
        ),
    ]


pipeline_steps = build_imx_96_well_neurite_outgrowth_pipeline(
    ashlar_compute_tile_positions_cpu
)
