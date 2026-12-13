from __future__ import annotations

import logging
import time
from typing import Tuple

import numpy as np
from arraypipe.axes.axis_declarations import ColourAxis
from arraypipe.callable.callable_decorators import runtime_image_execution_mode
from arraypipe.callable.processing_contracts import FlexibleContract
from arraypipe.measurements.measurement_row_materialization import MeasurementProjectedColumnarRows
from arraypipe.memory import numpy
from arraypipe.payload.aligned_image_execution_modes import FullStackExecution
from arraypipe.payload.aligned_image_stacks import AlignedImageStack
from arraypipe.payload.runtime_array_values import RuntimeArrayData
from arraypipe.payload.runtime_image_values import ImagePayload
from arraypipe.payload.runtime_profile import RuntimeProfiler
from arraypipe.pipeline.function_contracts import (
    composed_image_payload,
    required_axis_roles,
    runtime_bound_parameters,
)

from openhcs.processing.backends.cellprofiler.colocalization_family.colocalization_costes import (
    thresholded_colocalization_metrics,
)
from openhcs.processing.backends.cellprofiler.colocalization_family.colocalization_costes_prefix_numba_pearson import (
    _costes_manders_numba,
)
from openhcs.processing.backends.cellprofiler.colocalization_family.colocalization_costes_backend import (
    costes_backend,
)
from openhcs.processing.backends.cellprofiler.colocalization_family.colocalization_costes_batch import ColocalizationCostesThresholdRequest
from openhcs.processing.backends.cellprofiler.colocalization_family.colocalization_helpers import (
    _cellprofiler_float_pixels,
    _colocalization_image_measurement_rows,
    _colocalization_threshold_mask_canonical_output,
    _colocalization_unit_interval_scale,
    _pixel_dtype_threshold,
)
from openhcs.processing.backends.cellprofiler.colocalization_family.colocalization_models import (
    ColocalizationImagePairContext,
    ColocalizationMeasurementOptions,
    ColocalizationMeasurements,
    ColocalizationThresholdMaskGroupsInput,
    ColocalizationThresholdMaskRuntimeOutput,
    CostesMethod,
    _ColocalizationThresholdMaskOutputsRuntimeParameter,
)
from openhcs.processing.backends.cellprofiler.shared._backend import (
    DEFAULT_CELLPROFILER_BACKEND_SELECTION,
    BackendProviderInput,
)

logger = logging.getLogger(__name__)


runtime_profiler = RuntimeProfiler(logger)


_COLOCALIZATION_MEASUREMENT_FUNCTION = "_colocalization_measurement"


def _log_colocalization_measurement_phase(
    phase_name: str, started_at: float, **fields: object
) -> None:
    runtime_profiler.log(
        phase_name,
        time.perf_counter() - started_at,
        function=_COLOCALIZATION_MEASUREMENT_FUNCTION,
        **fields,
    )


def _colocalization_measurement(
    first_pixels: np.ndarray,
    second_pixels: np.ndarray,
    *,
    options: ColocalizationMeasurementOptions,
    valid_mask: np.ndarray | None = None,
) -> ColocalizationMeasurements:
    total_started_at = time.perf_counter()
    phase_started_at = time.perf_counter()
    corr = np.nan
    slope = np.nan
    overlap = np.nan
    k1 = np.nan
    k2 = np.nan
    m1 = np.nan
    m2 = np.nan
    rwc1 = np.nan
    rwc2 = np.nan
    c1 = np.nan
    c2 = np.nan
    thr_fi_c = np.nan
    thr_si_c = np.nan
    if valid_mask is None:
        first_array = np.asarray(first_pixels)
        second_array = np.asarray(second_pixels)
        finite_mask = np.isfinite(first_array) & np.isfinite(second_array)
        if np.any(finite_mask):
            if bool(np.all(finite_mask)):
                fi = np.ravel(first_array)
                si = np.ravel(second_array)
            else:
                fi = first_array[finite_mask]
                si = second_array[finite_mask]
        else:
            fi = np.empty(0, dtype=np.asarray(first_pixels).dtype)
            si = np.empty(0, dtype=np.asarray(second_pixels).dtype)
    else:
        mask = np.asarray(valid_mask, dtype=bool)
        if np.any(mask):
            fi = first_pixels[mask]
            si = second_pixels[mask]
        else:
            fi = np.empty(0, dtype=np.asarray(first_pixels).dtype)
            si = np.empty(0, dtype=np.asarray(second_pixels).dtype)
    _log_colocalization_measurement_phase(
        "coloc_prepare_pixels", phase_started_at, pixels=fi.size
    )
    if fi.size:
        costes_pair = (
            costes_backend(backend_provider=options.costes_backend_provider).for_pixel_pair(
                fi, si
            )
            if options.do_correlation or options.do_costes
            else None
        )
        if options.do_correlation:
            phase_started_at = time.perf_counter()
            corr, slope, _ = costes_pair.correlation_slopes()
            _log_colocalization_measurement_phase("coloc_correlation", phase_started_at)
        if any((options.do_manders, options.do_rwc, options.do_overlap)):
            phase_started_at = time.perf_counter()
            m1, m2, rwc1, rwc2, overlap, k1, k2 = thresholded_colocalization_metrics(
                np.ascontiguousarray(fi),
                np.ascontiguousarray(si),
                float(options.threshold_percent),
                bool(options.do_manders),
                bool(options.do_rwc),
                bool(options.do_overlap),
                int(options.scale_max),
                options.unit_interval_intensity_scale,
            )
            _log_colocalization_measurement_phase(
                "coloc_thresholded_metrics", phase_started_at
            )
        if options.do_costes:
            phase_started_at = time.perf_counter()
            if options.costes_method == CostesMethod.FASTER:
                thr_fi_c, thr_si_c = costes_pair.scaled_second_channel_costes(
                    options.scale_max
                )
            else:
                fast_mode = options.costes_method == CostesMethod.FAST
                thr_fi_c, thr_si_c = costes_pair.linear_costes(
                    options.scale_max, fast_mode
                )
            _log_colocalization_measurement_phase(
                "coloc_costes_thresholds",
                phase_started_at,
                method=options.costes_method.value,
            )
            phase_started_at = time.perf_counter()
            c1, c2 = _costes_manders_numba(
                np.ascontiguousarray(fi),
                np.ascontiguousarray(si),
                _pixel_dtype_threshold(fi, thr_fi_c),
                _pixel_dtype_threshold(si, thr_si_c),
            )
            _log_colocalization_measurement_phase(
                "coloc_costes_manders", phase_started_at
            )
    result = ColocalizationMeasurements(
        slice_index=0,
        correlation=float(corr) if not np.isnan(corr) else 0.0,
        slope=float(slope) if not np.isnan(slope) else 0.0,
        overlap=float(overlap) if not np.isnan(overlap) else 0.0,
        k1=float(k1) if not np.isnan(k1) else 0.0,
        k2=float(k2) if not np.isnan(k2) else 0.0,
        manders_m1=float(m1) if not np.isnan(m1) else 0.0,
        manders_m2=float(m2) if not np.isnan(m2) else 0.0,
        rwc1=float(rwc1) if not np.isnan(rwc1) else 0.0,
        rwc2=float(rwc2) if not np.isnan(rwc2) else 0.0,
        costes_m1=float(c1) if not np.isnan(c1) else 0.0,
        costes_m2=float(c2) if not np.isnan(c2) else 0.0,
        costes_threshold_1=float(thr_fi_c) if not np.isnan(thr_fi_c) else 0.0,
        costes_threshold_2=float(thr_si_c) if not np.isnan(thr_si_c) else 0.0,
    )
    _log_colocalization_measurement_phase("coloc_total", total_started_at)
    return result


@required_axis_roles(ColourAxis)
@composed_image_payload
@runtime_image_execution_mode(FullStackExecution)
@numpy(contract=FlexibleContract)
@runtime_bound_parameters(_ColocalizationThresholdMaskOutputsRuntimeParameter)
def measure_colocalization(
    image: ImagePayload,
    channel_1: int = 0,
    channel_2: int = 1,
    threshold_percent: float = 15.0,
    do_correlation: bool = True,
    do_manders: bool = True,
    do_rwc: bool = True,
    do_overlap: bool = True,
    do_costes: bool = True,
    costes_method: CostesMethod = CostesMethod.FASTER,
    scale_max: int | None = None,
    threshold_mask_groups: ColocalizationThresholdMaskGroupsInput = (),
    threshold_mask_outputs: tuple[ColocalizationThresholdMaskRuntimeOutput, ...] = (),
    costes_backend_provider: BackendProviderInput = DEFAULT_CELLPROFILER_BACKEND_SELECTION,
) -> Tuple[RuntimeArrayData | AlignedImageStack, MeasurementProjectedColumnarRows]:
    """
    Measure colocalization between two channels from an N-channel image.

    Args:
        image: Shape (N, H, W) - N channel images stacked along dim 0
        channel_1: Index of first channel to compare (default 0)
        channel_2: Index of second channel to compare (default 1)
        threshold_percent: Threshold as percentage of max intensity (0-99)
        do_correlation: Calculate Pearson correlation and slope
        do_manders: Calculate Manders coefficients
        do_rwc: Calculate Rank Weighted Colocalization coefficients
        do_overlap: Calculate Overlap coefficients
        do_costes: Calculate Manders coefficients using Costes auto threshold
        costes_method: Method for Costes thresholding (faster, fast, accurate)
        scale_max: Optional explicit maximum scale for Costes calculation. When
            omitted, OpenHCS resolves it from generic source image metadata.
        costes_backend_provider: Optional explicit Costes backend provider.

    Returns:
        Tuple of (first channel image, exact image-scoped columnar rows)

    CellProfiler Parameter Mapping:
    (CellProfiler setting -> Python parameter)
        'Select images to measure' -> (pipeline-handled)
        'Set threshold as percentage of maximum intensity for the images' -> threshold_percent
        'Run all metrics?' -> (module UI only; individual metric rows select work)
        'Calculate correlation and slope metrics?' -> do_correlation
        'Calculate the Manders coefficients?' -> do_manders
        'Calculate the Rank Weighted Colocalization coefficients?' -> do_rwc
        'Calculate the Overlap coefficients?' -> do_overlap
        'Calculate the Manders coefficients using Costes auto threshold?' -> do_costes
        'Method for Costes thresholding' -> costes_method"""
    total_started_at = time.perf_counter()
    phase_started_at = time.perf_counter()
    image_data = image.data
    if channel_1 >= image_data.shape[0] or channel_2 >= image_data.shape[0]:
        raise ValueError(
            f"Channel indices ({channel_1}, {channel_2}) out of range for image with {image_data.shape[0]} channels"
        )
    runtime_profiler.log(
        "measure_coloc_input",
        time.perf_counter() - phase_started_at,
        function="measure_colocalization",
    )
    phase_started_at = time.perf_counter()
    options = ColocalizationMeasurementOptions.from_options(
        threshold_percent=threshold_percent,
        do_correlation=do_correlation,
        do_manders=do_manders,
        do_rwc=do_rwc,
        do_overlap=do_overlap,
        do_costes=do_costes,
        costes_method=costes_method,
        scale_max=(
            int(scale_max)
            if scale_max is not None
            else ColocalizationCostesThresholdRequest.inferred_scale_max_for_image_pair(
                image, image_data, channel_1, channel_2
            )
        ),
        unit_interval_intensity_scale=_colocalization_unit_interval_scale(
            image, channel_1, channel_2
        ),
        costes_backend_provider=costes_backend_provider,
    )
    runtime_profiler.log(
        "measure_coloc_options",
        time.perf_counter() - phase_started_at,
        function="measure_colocalization",
        scale_max=options.scale_max,
        source_plane_intensity_scales=(
            image.metadata.source_plane_intensity_scales
        ),
        intensity_scale=image.metadata.intensity_scale,
        payload_type=type(image).__name__,
    )
    phase_started_at = time.perf_counter()
    image_float = _cellprofiler_float_pixels(image_data)
    valid_mask = ColocalizationImagePairContext.valid_mask(
        image, image_float, channel_1, channel_2
    )
    runtime_profiler.log(
        "measure_coloc_prepare_arrays",
        time.perf_counter() - phase_started_at,
        function="measure_colocalization",
        full_valid=valid_mask is None,
    )
    phase_started_at = time.perf_counter()
    measurements = _colocalization_measurement(
        image_float[channel_1],
        image_float[channel_2],
        options=options,
        valid_mask=valid_mask,
    )
    runtime_profiler.log(
        "measure_coloc_metrics",
        time.perf_counter() - phase_started_at,
        function="measure_colocalization",
    )
    phase_started_at = time.perf_counter()
    output = _colocalization_threshold_mask_canonical_output(
        image,
        threshold_mask_groups=threshold_mask_groups,
        threshold_mask_outputs=threshold_mask_outputs,
        fallback_channel_index=channel_1,
    )
    runtime_profiler.log(
        "measure_coloc_output_payload",
        time.perf_counter() - phase_started_at,
        function="measure_colocalization",
    )
    runtime_profiler.log(
        "measure_coloc_total",
        time.perf_counter() - total_started_at,
        function="measure_colocalization",
    )
    return (output, _colocalization_image_measurement_rows(measurements))


def _prepare_measure_colocalization() -> None:
    """Compile image-colocalization kernels before measured execution."""
    first_pixels = np.linspace(0.0, 1.0, 64, dtype=np.float32)
    second_pixels = np.linspace(1.0, 0.0, 64, dtype=np.float32)
    costes_backend().prepare_backend()
    options = ColocalizationMeasurementOptions.from_options(
        threshold_percent=15.0,
        do_correlation=True,
        do_manders=True,
        do_rwc=True,
        do_overlap=True,
        do_costes=True,
        costes_method=CostesMethod.FASTER,
        scale_max=255,
    )
    _colocalization_measurement(first_pixels, second_pixels, options=options)
measure_colocalization.__arraypipe_prepare__ = _prepare_measure_colocalization
