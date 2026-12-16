from openhcs.processing.backends.pos_gen.ashlar_main_gpu import (
    ashlar_compute_tile_positions_gpu,
)
from openhcs.processing.presets.pipelines.imx_96_well_neurite_outgrowth_pipeline_cpu import (
    build_imx_96_well_neurite_outgrowth_pipeline,
)

pipeline_steps = build_imx_96_well_neurite_outgrowth_pipeline(
    ashlar_compute_tile_positions_gpu
)
