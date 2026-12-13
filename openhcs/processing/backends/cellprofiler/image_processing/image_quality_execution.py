from __future__ import annotations

import time
from dataclasses import dataclass
from typing import Annotated

import numpy as np
from arraypipe.callable.processing_contracts import Pure2DContract
from arraypipe.measurements.concatenated_columnar_rows import ConcatenatedColumnarRows
from arraypipe.measurements.measurement_row_materialization import DataclassMeasurementColumnarRows
from arraypipe.measurements.runtime_measurements import MeasurementRowAxisField
from arraypipe.memory.decorators import numpy
from arraypipe.payload.runtime_image_values import ImagePayload
from arraypipe.payload.runtime_tabular_values import ColumnarRows

from openhcs.interop.cellprofiler.runtime.field_derived_measurement_features import MeasurementFeatureRecord
from openhcs.processing.backends.cellprofiler.shared.field_mixins import (
    AnnotatedFeatureSliceRowFieldsMixin,
)
from openhcs.processing.backends.cellprofiler.image_processing.image_quality import runtime_profiler
from openhcs.processing.backends.cellprofiler.image_processing.image_quality_backend import (
    image_quality_focus_score,
    image_quality_haralick_correlation,
    image_quality_local_focus_score,
    image_quality_power_spectrum_slope,
)
from openhcs.processing.backends.cellprofiler.image_processing.image_quality_thresholds import (
    ImageQualityOtsuObjective,
    ImageQualityThresholdMethod,
    image_quality_threshold,
)
from openhcs.processing.backends.cellprofiler.shared._backend import (
    DEFAULT_CELLPROFILER_BACKEND_SELECTION,
    BackendProviderInput,
)
from openhcs.processing.backends.cellprofiler.thresholding_family.threshold_primitives import (
    CellProfilerOtsuMethod,
    CellProfilerThresholdAssignment,
)


class ImageQualityMeasurementRecord(MeasurementFeatureRecord):
    """Producer-owned image-quality feature record."""


@dataclass
class ImageQualityIntensityMetrics(ImageQualityMeasurementRecord):
    """Intensity feature family emitted only when intensity metrics are enabled."""

    slice_index: Annotated[int, MeasurementRowAxisField.SLICE_INDEX] = 0
    total_area: float = 0.0
    total_intensity: float = 0.0
    mean_intensity: float = 0.0
    median_intensity: float = 0.0
    std_intensity: float = 0.0
    mad_intensity: float = 0.0
    min_intensity: float = 0.0
    max_intensity: float = 0.0


@dataclass
class ImageQualityBlurSummaryMetrics(ImageQualityMeasurementRecord):
    """Blur features without an indexed native descriptor."""

    slice_index: Annotated[int, MeasurementRowAxisField.SLICE_INDEX] = 0
    focus_score: float = 0.0
    power_log_log_slope: float = 0.0


@dataclass
class ImageQualitySaturationMetrics(ImageQualityMeasurementRecord):
    """Saturation feature family emitted only when explicitly enabled."""

    slice_index: Annotated[int, MeasurementRowAxisField.SLICE_INDEX] = 0
    percent_maximal: float = 0.0
    percent_minimal: float = 0.0


@dataclass
class ImageQualityScalingMetrics(ImageQualityMeasurementRecord):
    """Source intensity scale emitted only when explicitly enabled."""

    slice_index: Annotated[int, MeasurementRowAxisField.SLICE_INDEX] = 0
    scaling: float = float("nan")


@dataclass
class ImageQualityBlurMetrics(ImageQualityMeasurementRecord):
    """Blur features qualified by their native spatial scale."""

    slice_index: Annotated[int, MeasurementRowAxisField.SLICE_INDEX] = 0
    scale: Annotated[str | None, MeasurementRowAxisField.SCALE] = "20"
    local_focus_score: float = 0.0
    correlation: float = 0.0


@dataclass(frozen=True)
class ImageQualityThresholdMetrics(
    AnnotatedFeatureSliceRowFieldsMixin,
    ImageQualityMeasurementRecord,
):
    """One threshold feature with its method-owned native descriptor."""

    scale: Annotated[str | None, MeasurementRowAxisField.SCALE]
    result_value: float = 0.0


def image_quality_saturation(pixel_data: np.ndarray) -> tuple[float, float]:
    """Calculate percent of pixels at max and min values."""
    if pixel_data.size == 0:
        return (0.0, 0.0)
    pixel_count = pixel_data.size
    max_val = np.max(pixel_data)
    min_val = np.min(pixel_data)
    num_maximal = np.sum(pixel_data == max_val)
    num_minimal = np.sum(pixel_data == min_val)
    return (
        100.0 * float(num_maximal) / float(pixel_count),
        100.0 * float(num_minimal) / float(pixel_count),
    )


def image_quality_intensity_metrics(
    pixel_data: np.ndarray,
) -> ImageQualityIntensityMetrics:
    """Calculate intensity-based image quality metrics."""
    if pixel_data.size == 0:
        return ImageQualityIntensityMetrics(
            total_area=0.0,
            total_intensity=0.0,
            mean_intensity=0.0,
            median_intensity=0.0,
            std_intensity=0.0,
            mad_intensity=0.0,
            min_intensity=0.0,
            max_intensity=0.0,
        )
    pixel_median = np.median(pixel_data)
    return ImageQualityIntensityMetrics(
        total_area=float(pixel_data.size),
        total_intensity=float(np.sum(pixel_data)),
        mean_intensity=float(np.mean(pixel_data)),
        median_intensity=float(pixel_median),
        std_intensity=float(np.std(pixel_data)),
        mad_intensity=float(np.median(np.abs(pixel_data - pixel_median))),
        min_intensity=float(np.min(pixel_data)),
        max_intensity=float(np.max(pixel_data)),
    )


@numpy(contract=Pure2DContract)
def measure_image_quality(
    image: ImagePayload,
    include_scaling: bool = True,
    calculate_blur: bool = True,
    calculate_saturation: bool = True,
    calculate_intensity: bool = True,
    calculate_threshold: bool = True,
    object_fraction: float = 0.1,
    blur_scales: tuple[int, ...] = (20,),
    threshold_method: ImageQualityThresholdMethod = ImageQualityThresholdMethod.OTSU,
    otsu_class_count: CellProfilerOtsuMethod = CellProfilerOtsuMethod.TWO_CLASS,
    otsu_objective: ImageQualityOtsuObjective = (
        ImageQualityOtsuObjective.WEIGHTED_VARIANCE
    ),
    assign_middle_to_foreground: CellProfilerThresholdAssignment = (
        CellProfilerThresholdAssignment.FOREGROUND
    ),
    backend_provider: BackendProviderInput = DEFAULT_CELLPROFILER_BACKEND_SELECTION,
) -> tuple[np.ndarray, ColumnarRows]:
    """Measure CellProfiler-compatible image-quality metrics."""
    total_started_at = time.perf_counter()
    records: list[ImageQualityMeasurementRecord] = []
    phase_started_at = time.perf_counter()
    intensity_scale = image.intensity_scale()
    pixel_data = np.asarray(image, dtype=np.float32)
    runtime_profiler.log(
        "miq_prepare_image",
        time.perf_counter() - phase_started_at,
        function="measure_image_quality",
    )
    if include_scaling:
        records.append(
            ImageQualityScalingMetrics(
                slice_index=0,
                scaling=(
                    float(intensity_scale)
                    if intensity_scale is not None
                    else float("nan")
                ),
            )
        )
    if calculate_blur:
        blur_summary = ImageQualityBlurSummaryMetrics(slice_index=0)
        phase_started_at = time.perf_counter()
        blur_summary.focus_score = image_quality_focus_score(pixel_data)
        runtime_profiler.log(
            "miq_focus_score",
            time.perf_counter() - phase_started_at,
            function="measure_image_quality",
        )
        for blur_scale in blur_scales:
            blur_metrics = ImageQualityBlurMetrics(
                slice_index=0,
                scale=str(int(blur_scale)),
            )
            phase_started_at = time.perf_counter()
            blur_metrics.local_focus_score = image_quality_local_focus_score(
                pixel_data, blur_scale
            )
            runtime_profiler.log(
                "miq_local_focus_score",
                time.perf_counter() - phase_started_at,
                function="measure_image_quality",
                scale=int(blur_scale),
            )
            phase_started_at = time.perf_counter()
            blur_metrics.correlation = image_quality_haralick_correlation(
                pixel_data, blur_scale, backend_provider=backend_provider
            )
            runtime_profiler.log(
                "miq_correlation",
                time.perf_counter() - phase_started_at,
                function="measure_image_quality",
                scale=int(blur_scale),
            )
            records.append(blur_metrics)
        phase_started_at = time.perf_counter()
        blur_summary.power_log_log_slope = image_quality_power_spectrum_slope(
            pixel_data, backend_provider=backend_provider
        )
        runtime_profiler.log(
            "miq_power_log_log_slope",
            time.perf_counter() - phase_started_at,
            function="measure_image_quality",
        )
        records.insert(0, blur_summary)
    if calculate_saturation:
        saturation_metrics = ImageQualitySaturationMetrics(slice_index=0)
        phase_started_at = time.perf_counter()
        (
            saturation_metrics.percent_maximal,
            saturation_metrics.percent_minimal,
        ) = image_quality_saturation(pixel_data)
        runtime_profiler.log(
            "miq_saturation",
            time.perf_counter() - phase_started_at,
            function="measure_image_quality",
        )
        records.append(saturation_metrics)
    if calculate_intensity:
        phase_started_at = time.perf_counter()
        intensity_metrics = image_quality_intensity_metrics(pixel_data)
        runtime_profiler.log(
            "miq_intensity",
            time.perf_counter() - phase_started_at,
            function="measure_image_quality",
        )
        records.append(intensity_metrics)
    if calculate_threshold:
        phase_started_at = time.perf_counter()
        threshold_metrics = ImageQualityThresholdMetrics(
            slice_index=0,
            feature_name=threshold_method.feature_field_name,
            scale=threshold_method.descriptor_scale(
                otsu_class_count=otsu_class_count,
                otsu_objective=otsu_objective,
                assign_middle_to_foreground=assign_middle_to_foreground,
            ),
            result_value=image_quality_threshold(
                pixel_data,
                threshold_method,
                object_fraction=object_fraction,
                otsu_class_count=otsu_class_count,
                otsu_objective=otsu_objective,
                assign_middle_to_foreground=assign_middle_to_foreground,
            ),
        )
        runtime_profiler.log(
            "miq_threshold",
            time.perf_counter() - phase_started_at,
            function="measure_image_quality",
            method=threshold_method.value,
        )
        records.append(threshold_metrics)
    runtime_profiler.log(
        "miq_total",
        time.perf_counter() - total_started_at,
        function="measure_image_quality",
    )
    return (
        image,
        ConcatenatedColumnarRows(
            tuple(
                DataclassMeasurementColumnarRows((record,), row_type=type(record))
                for record in records
            )
        ),
    )


def _prepare_measure_image_quality() -> None:
    sample = (
        (np.arange(64 * 64, dtype=np.uint16) % 256).astype(np.float32).reshape((64, 64))
    )
    measure_image_quality.__wrapped__(sample)


measure_image_quality.__arraypipe_prepare__ = _prepare_measure_image_quality
