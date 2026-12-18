"""Typed builders for MFD preset pipelines."""

from __future__ import annotations
from typing import cast
from arraypipe.array_steps.function_step import FunctionEntry

from collections.abc import Callable, Mapping, Sequence
from typing import TypeAlias

from collections.abc import Callable
from dataclasses import dataclass
from pathlib import Path
from arraybridge.decorators import DtypeConversion
from arraypipe.config.input_source import InputSource, ReadPipelineStart
from arraypipe.config.pipeline_config import LazyDtypeConfig, LazyProcessingConfig
from arraypipe.array_steps.function_step import FunctionSpec, FunctionStep

from openhcs.processing.backends.analysis.cell_counting_cpu import (
    DetectionMethod,
    count_cells_single_channel,
)
from openhcs.processing.backends.analysis.multi_template_matching import multi_template_crop_reference_channel
from openhcs.processing.backends.analysis.multi_template_matching_ops import OpenCVTemplateMatchMethod
from openhcs.processing.backends.analysis.skan_axon_analysis import skan_axon_skeletonize_and_analyze
from openhcs.processing.backends.analysis.skan_axon_metrics import AnalysisDimension
from openhcs.processing.backends.analysis.skan_axon_summaries import OutputMode
from openhcs.processing.backends.assemblers.assemble_stack_cupy import (
    assemble_stack_cupy,
)
from openhcs.processing.backends.pos_gen.ashlar_main_cpu import (
    ashlar_compute_tile_positions_cpu,
)
from openhcs.processing.backends.pos_gen.ashlar_main_gpu import (
    ashlar_compute_tile_positions_gpu,
)
from openhcs.processing.backends.processors.cupy_edge_ops import sobel
from openhcs.processing.backends.processors.cupy_processor import (
    create_composite,
    crop,
    stack_percentile_normalize,
    tophat,
)
from openhcs.domains.microscopy.axes import Microscopy

MFD_WHOLE_DEVICE_TEMPLATE_PATH = Path("templates/mfd_96_sobel_10x_whole_device.tif")
MFD_COMPARTMENT_WIDTH = 5046
MFD_COMPARTMENT_HEIGHT = 3694
MFD_AXON_START_X = 5253


def _mfd_step(
    name: str,
    func: FunctionSpec,
    *,
    variable_components: tuple[object, ...] = (),
    input_source: type[InputSource] | None = None,
) -> FunctionStep:
    """Build one MFD FunctionStep with optional processing configuration."""
    if variable_components or input_source is not None:
        return FunctionStep(
            func=func,
            name=name,
            processing_config=LazyProcessingConfig(
                variable_components=(
                    list(variable_components) if variable_components else None
                ),
                input_source=input_source,
            ),
        )
    return FunctionStep(func=func, name=name)


@dataclass(frozen=True, slots=True)
class MfdPresetDefinition:
    """Variant row for MFD preset materialization."""

    name: str
    """The preset's pipeline name."""
    build_steps: Callable[[MfdPresetDefinition], list[FunctionStep]]
    """The builder function that constructs this preset's steps."""
    include_cy5_cell_count: bool = False
    stitch_func: Callable[..., object] | None = None

    def required_stitch_func(self) -> Callable[..., object]:
        if self.stitch_func is None:
            raise ValueError(
                f"MFD stitch preset {self.name} is missing stitch_func"
            )
        return self.stitch_func


def _normalize(
    percentile_low: float = 0.1, percentile_high: float = 99.9
) -> FunctionEntry:
    return (
        stack_percentile_normalize,
        {
            "low_percentile": percentile_low,
            "high_percentile": percentile_high,
        },
    )


def _sobel_slice_by_slice() -> FunctionEntry:
    return (sobel, {"slice_by_slice": True})


def _template_crop_func() -> FunctionSpec:
    return (
        multi_template_crop_reference_channel,
        {
            "score_threshold": 0.1,
            "method": OpenCVTemplateMatchMethod.SQDIFF_NORMED,
            "template_path": MFD_WHOLE_DEVICE_TEMPLATE_PATH,
            "rotate_result": False,
        },
    )


def _compartment_crop(channel: str) -> FunctionEntry:
    kwargs: dict[str, object] = {
        "width": MFD_COMPARTMENT_WIDTH,
        "height": MFD_COMPARTMENT_HEIGHT,
    }
    if channel == "3":
        kwargs["start_x"] = MFD_AXON_START_X
        kwargs["dtype_config"] = LazyDtypeConfig(
            default_dtype_conversion=DtypeConversion.UINT16
        )
    return (crop, kwargs)


def _crop_compartments_func() -> FunctionSpec:
    return cast(
        FunctionSpec,
        {
            "1": _compartment_crop("1"),
            "2": _compartment_crop("2"),
            "3": _compartment_crop("3"),
            "4": [_compartment_crop("4"), tophat],
        },
    )


def _cell_count_func(
    min_cell_area: int,
    max_cell_area: int,
) -> FunctionEntry:
    return (
        count_cells_single_channel,
        {
            "min_cell_area": min_cell_area,
            "max_cell_area": max_cell_area,
            "enable_preprocessing": False,
            "detection_method": DetectionMethod.WATERSHED,
            "dtype_config": LazyDtypeConfig(
                default_dtype_conversion=DtypeConversion.UINT8
            ),
        },
    )


def _axon_analysis_func() -> FunctionEntry:
    return (
        skan_axon_skeletonize_and_analyze,
        {
            "analysis_dimension": AnalysisDimension.TWO_D,
            "return_skeleton_visualizations": True,
            "skeleton_visualization_mode": OutputMode.SKELETON,
            "min_branch_length": 20.0,
            "dtype_config": LazyDtypeConfig(
                default_dtype_conversion=DtypeConversion.UINT8
            ),
        },
    )


def _analysis_func(*, include_cy5_cell_count: bool) -> FunctionSpec:
    channel_4: FunctionSpec = []
    if include_cy5_cell_count:
        channel_4 = _cell_count_func(min_cell_area=100, max_cell_area=1000)
    return cast(
        FunctionSpec,
        {
            "1": [],
            "2": _cell_count_func(min_cell_area=40, max_cell_area=200),
            "3": _axon_analysis_func(),
            "4": channel_4,
        },
    )


def _channel_preprocess_func(include_channel_4: bool) -> FunctionSpec:
    channel_preprocess: dict[str, list[FunctionEntry]] = {
        "1": [_normalize(), _sobel_slice_by_slice(), _normalize()],
        "2": [_normalize(), tophat, _normalize()],
        "3": [_normalize(), tophat, _normalize()],
    }
    if include_channel_4:
        channel_preprocess["4"] = [_normalize(), tophat, _normalize()]
    return channel_preprocess


def _build_crop_analyze_steps(definition: MfdPresetDefinition) -> list[FunctionStep]:
    """Materialize MFD crop/analyze preset variants."""
    return [
        _mfd_step(
            "crop_device",
            _template_crop_func(),
            variable_components=(Microscopy.Channel,),
        ),
        _mfd_step("crop_compartments", _crop_compartments_func()),
        _mfd_step(
            "analysis",
            _analysis_func(include_cy5_cell_count=definition.include_cy5_cell_count),
        ),
    ]


def _build_stitch_steps(definition: MfdPresetDefinition) -> list[FunctionStep]:
    """Materialize MFD stitch preset variants."""
    return [
        _mfd_step("process", _channel_preprocess_func(include_channel_4=False)),
        _mfd_step(
            "composite",
            create_composite,
            variable_components=(Microscopy.Channel,),
        ),
        _mfd_step(
            "gpu_stitch",
            (definition.required_stitch_func(), {"stitch_alpha": 0.2}),
        ),
        _mfd_step(
            "process_2",
            _channel_preprocess_func(include_channel_4=True),
            input_source=ReadPipelineStart,
        ),
        _mfd_step("assemble", assemble_stack_cupy),
    ]


MFD_CROP_ANALYZE = MfdPresetDefinition(
    "10x_mfd_crop_analyze", _build_crop_analyze_steps
)
MFD_CROP_ANALYZE_DAPI_FITC_CY5 = MfdPresetDefinition(
    "10x_mfd_crop_analyze_dapi_fitc_cy5",
    _build_crop_analyze_steps,
    include_cy5_cell_count=True,
)
MFD_STITCH_ASHLAR_CPU = MfdPresetDefinition(
    "10x_mfd_stitch_ashlar_cpu",
    _build_stitch_steps,
    stitch_func=ashlar_compute_tile_positions_cpu,
)
MFD_STITCH_GPU = MfdPresetDefinition(
    "10x_mfd_stitch_gpu",
    _build_stitch_steps,
    stitch_func=ashlar_compute_tile_positions_gpu,
)


def build_mfd_preset(preset: MfdPresetDefinition) -> list[FunctionStep]:
    """Materialize one MFD preset into its steps."""
    return preset.build_steps(preset)
