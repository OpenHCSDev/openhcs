from __future__ import annotations

import logging
import time
from abc import abstractmethod
from collections.abc import Callable, Mapping
from dataclasses import dataclass, field, replace
from types import MappingProxyType
from typing import ClassVar, Tuple

import numpy as np
from arraypipe.axes.axis_declarations import ColourAxis
from arraypipe.callable.callable_declarations import KeywordRuntimeParameter
from arraypipe.callable.callable_decorators import runtime_image_execution_mode
from arraypipe.callable.object_label_execution_modes import SliceAlignedLabels
from arraypipe.callable.processing_contracts import FlexibleContract
from arraypipe.callable.runtime_batch_contracts import RuntimeBatchInvocationRequest
from arraypipe.callable.runtime_batch_executors import measurement_image_batch_executor
from arraypipe.measurements.concatenated_columnar_rows import ConcatenatedColumnarRows
from arraypipe.measurements.measurement_row_materialization import (
    MeasurementProjectedColumnarRows,
    ObjectMeasurementColumnarRows,
)
from arraypipe.measurements.runtime_measurements import (
    MeasurementRowAxisField,
    MeasurementScope,
)
from arraypipe.memory import numpy
from arraypipe.object_labels.runtime_object_labels import ObjectLabelValue
from arraypipe.payload.aligned_image_execution_modes import FullStackExecution
from arraypipe.payload.aligned_image_stacks import AlignedImageStack
from arraypipe.payload.field_spec import FieldSpec
from arraypipe.payload.runtime_array_values import RuntimeArrayData
from arraypipe.payload.runtime_image_values import ImagePayload
from arraypipe.payload.runtime_plane_projection import RuntimeSliceInvariantValue
from arraypipe.payload.runtime_profile import RuntimeProfiler
from arraypipe.payload.runtime_tabular_values import ColumnarRows
from arraypipe.pipeline.function_contracts import (
    composed_image_payload,
    object_label_input_execution_mode,
    required_axis_roles,
    runtime_bound_parameters,
    special_inputs,
)

from openhcs.interop.cellprofiler.measurement_scope import (
    CellProfilerMeasurementTargetScope,
    coerce_cellprofiler_measurement_target_scope,
)
from openhcs.processing.backends.cellprofiler.colocalization_family.colocalization import ObjectColocalizationMeasurements
from openhcs.processing.backends.cellprofiler.colocalization_family.colocalization_costes import (
    UnitIntervalDenseRankSemantics,
    _costes_manders_numba,
    object_colocalization_base_reductions,
    object_colocalization_correlation_reductions,
    object_colocalization_rwc_reductions,
    object_colocalization_threshold_reductions,
    thresholded_colocalization_metrics,
)
from openhcs.processing.backends.cellprofiler.colocalization_family.colocalization_costes_backend import (
    ColocalizationCostesBackendStrategy,
    costes_backend,
)
from openhcs.processing.backends.cellprofiler.colocalization_family.colocalization_costes_batch import (
    ColocalizationCostesThresholdBatch,
    ColocalizationCostesThresholdRequest,
)
from openhcs.processing.backends.cellprofiler.colocalization_family.colocalization_helpers import (
    _cellprofiler_float_pixels,
    _colocalization_image_measurement_rows,
    _colocalization_threshold_mask_canonical_output,
    _colocalization_unit_interval_scale,
    _divide_measurements,
    _pixel_dtype_threshold,
)
from openhcs.processing.backends.cellprofiler.colocalization_family.colocalization_models import (
    ColocalizationCostesThresholds,
    ColocalizationImagePairContext,
    ColocalizationMeasurementOptions,
    ColocalizationMeasurements,
    ColocalizationObjectLabelContext,
    ColocalizationThresholdMaskGroupsInput,
    ColocalizationThresholdMaskRuntimeOutput,
    CostesMethod,
    ImageImageDataMixin,
    ObjectColocalizationRankCacheKey,
    SliceIndexColumnsMixin,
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


@dataclass(frozen=True)
class ObjectColocalizationRequestContext(ImageImageDataMixin):
    """Resolved object-colocalization request state shared by all metric stages."""

    image_pair: ColocalizationImagePairContext
    labels: ColocalizationObjectLabelContext
    options: ColocalizationMeasurementOptions
    provided_costes_thresholds: ColocalizationCostesThresholds | None = None

    @property
    def has_labels(self) -> bool:
        return self.labels.max_label > 0

    @property
    def has_object_pixels(self) -> bool:
        return bool(self.labels.object_labels.size)

    @property
    def has_provided_costes_thresholds(self) -> bool:
        return self.provided_costes_thresholds is not None

    def costes_threshold_request(self) -> ColocalizationCostesThresholdRequest:
        """Use the object call's already-selected full image-pair pixels."""
        return ColocalizationCostesThresholdRequest(
            image=self.image,
            image_data=self.image_data,
            channel_1=self.channel_1,
            channel_2=self.channel_2,
            method=self.options.costes_method,
            scale_max=self.options.scale_max,
            backend_provider=self.options.costes_backend_provider,
            image_pair_context=self.image_pair,
        )

    def resolve_costes_thresholds(
        self,
        base: ObjectColocalizationBaseStage,
        metrics: ObjectColocalizationMetricArrays,
        threshold_batch: ColocalizationCostesThresholdBatch | None = None,
    ) -> ColocalizationCostesThresholds | None:
        if not (self.options.do_costes and base.full_first_pixels.size):
            return None
        if self.provided_costes_thresholds is not None:
            resolved = self.provided_costes_thresholds
        else:
            request = self.costes_threshold_request()
            resolved = (
                threshold_batch.resolve(request)
                if threshold_batch is not None
                else request.thresholds()
            )
        metrics.costes_threshold_1.fill(resolved.first)
        metrics.costes_threshold_2.fill(resolved.second)
        return resolved


@dataclass(frozen=True)
class ObjectColocalizationBaseStage:
    """Per-object base reductions used by all downstream object metrics."""

    first_pixels: np.ndarray
    second_pixels: np.ndarray
    object_labels: np.ndarray
    full_first_pixels: np.ndarray
    full_second_pixels: np.ndarray
    object_counts: np.ndarray
    sum1: np.ndarray
    sum2: np.ndarray
    sum1_sq: np.ndarray
    sum2_sq: np.ndarray
    product_sum: np.ndarray
    max1: np.ndarray
    max2: np.ndarray

    @classmethod
    def from_context(
        cls, context: ObjectColocalizationRequestContext
    ) -> ObjectColocalizationBaseStage:
        labels = context.labels
        first_pixels = context.image_pair.first_image[labels.object_mask]
        second_pixels = context.image_pair.second_image[labels.object_mask]
        object_counts, sum1, sum2, sum1_sq, sum2_sq, product_sum, max1, max2 = (
            object_colocalization_base_reductions(
                first_pixels, second_pixels, labels.object_labels, labels.max_label
            )
        )
        return cls(
            first_pixels=first_pixels,
            second_pixels=second_pixels,
            object_labels=labels.object_labels,
            full_first_pixels=context.image_pair.full_first_pixels,
            full_second_pixels=context.image_pair.full_second_pixels,
            object_counts=object_counts,
            sum1=sum1,
            sum2=sum2,
            sum1_sq=sum1_sq,
            sum2_sq=sum2_sq,
            product_sum=product_sum,
            max1=max1,
            max2=max2,
        )


class ObjectColocalizationRankProvider(RuntimeSliceInvariantValue):
    """Resolve RWC dense ranks for one object-colocalization channel."""

    @abstractmethod
    def ranks(
        self,
        context: ObjectColocalizationRequestContext,
        pixels: np.ndarray,
        *,
        channel_index: int,
    ) -> np.ndarray:
        """Return dense CellProfiler RWC ranks for the supplied object pixels."""


class DirectObjectColocalizationRankProvider(ObjectColocalizationRankProvider):
    """Compute RWC ranks directly for one scalar colocalization call."""

    def ranks(
        self,
        context: ObjectColocalizationRequestContext,
        pixels: np.ndarray,
        *,
        channel_index: int,
    ) -> np.ndarray:
        del channel_index
        return UnitIntervalDenseRankSemantics.ranks(
            pixels,
            preferred_scale=context.options.scale_max,
            proven_unit_interval_scale=context.options.unit_interval_intensity_scale,
        )


_DIRECT_OBJECT_COLOCALIZATION_RANK_PROVIDER = DirectObjectColocalizationRankProvider()


class _ObjectColocalizationRankProviderRuntimeParameter(KeywordRuntimeParameter):
    """Batch-supplied rank provider for object colocalization."""

    parameter_name = "rank_provider"
    annotation_type = ObjectColocalizationRankProvider
    parameter_default = _DIRECT_OBJECT_COLOCALIZATION_RANK_PROVIDER


class _ColocalizationCostesThresholdBatchRuntimeParameter(KeywordRuntimeParameter):
    """Step-owned Costes cache supplied by the CellProfiler module executor."""

    parameter_name = "costes_threshold_batch"
    annotation_type = RuntimeSliceInvariantValue
    parameter_default = None


@dataclass(slots=True)
class CachedObjectColocalizationRankProvider(ObjectColocalizationRankProvider):
    """Share RWC ranks across source-pair calls in one measurement-image batch."""

    ranks_by_key: dict[ObjectColocalizationRankCacheKey, np.ndarray] = field(
        default_factory=dict
    )

    def ranks(
        self,
        context: ObjectColocalizationRequestContext,
        pixels: np.ndarray,
        *,
        channel_index: int,
    ) -> np.ndarray:
        key = ObjectColocalizationRankCacheKey(
            labels_id=id(context.labels),
            image_data_id=id(context.image_data),
            channel_index=int(channel_index),
            scale_max=int(context.options.scale_max),
            unit_interval_intensity_scale=context.options.unit_interval_intensity_scale,
        )
        ranks = self.ranks_by_key.get(key)
        if ranks is None:
            ranks = UnitIntervalDenseRankSemantics.ranks(
                pixels,
                preferred_scale=context.options.scale_max,
                proven_unit_interval_scale=context.options.unit_interval_intensity_scale,
            )
            self.ranks_by_key[key] = ranks
        return ranks


@dataclass
class ObjectColocalizationMetricArrays:
    """Mutable metric arrays populated by object-colocalization stages."""

    correlation: np.ndarray
    overlap: np.ndarray
    k1: np.ndarray
    k2: np.ndarray
    manders_m1: np.ndarray
    manders_m2: np.ndarray
    rwc1: np.ndarray
    rwc2: np.ndarray
    costes_m1: np.ndarray
    costes_m2: np.ndarray
    costes_threshold_1: np.ndarray
    costes_threshold_2: np.ndarray

    @classmethod
    def empty(cls, max_label: int) -> ObjectColocalizationMetricArrays:
        axis_field_names = MeasurementRowAxisField.field_names()
        return cls(
            **{
                field_spec.name: np.zeros(max_label, dtype=float)
                for field_spec in FieldSpec.from_dataclass_type(
                    ObjectColocalizationMeasurements
                )
                if field_spec.name not in axis_field_names
            }
        )

    def rows_for(
        self, label_range: np.ndarray, *, slice_index: int = 0
    ) -> ObjectColocalizationColumnarMeasurements:
        return ObjectColocalizationColumnarMeasurements(
            object_labels=np.asarray(label_range, dtype=np.int32),
            metrics=self,
            slice_index=int(slice_index),
        )

    def columns_for(
        self, object_labels: np.ndarray, *, slice_index: int = 0
    ) -> Mapping[str, np.ndarray]:
        metric_columns = {
            field_name: np.asarray(values, dtype=float)
            for field_name, values in vars(self).items()
        }
        declared_columns = {
            MeasurementRowAxisField.SLICE_INDEX.value: np.full(
                len(object_labels), int(slice_index), dtype=np.int32
            ),
            MeasurementRowAxisField.OBJECT_LABEL.value: object_labels,
            **metric_columns,
        }
        return MappingProxyType(
            {
                field_spec.name: declared_columns[field_spec.name]
                for field_spec in FieldSpec.from_dataclass_type(
                    ObjectColocalizationMeasurements
                )
            }
        )


@dataclass(frozen=True, kw_only=True)
class ObjectColocalizationColumnarMeasurements(
    SliceIndexColumnsMixin,
    ObjectMeasurementColumnarRows,
):
    """Columnar object-colocalization rows preserving direct row iteration."""

    fields: ClassVar[tuple[FieldSpec, ...]] = FieldSpec.from_dataclass_type(
        ObjectColocalizationMeasurements
    )
    object_labels: np.ndarray
    metrics: ObjectColocalizationMetricArrays

    def __post_init__(self) -> None:
        columns = self.metrics.columns_for(
            self.object_labels,
            slice_index=self.slice_index,
        )
        object.__setattr__(
            self,
            "_columns",
            columns,
        )
        self.validate_fields()

    def __len__(self) -> int:
        return len(self.object_labels)

    def __iter__(self):
        for row_index in range(len(self)):
            yield ObjectColocalizationMeasurements(
                **{
                    field_spec.name: self.columns[field_spec.name][row_index]
                    for field_spec in self.fields
                }
            )


@dataclass(frozen=True)
class ObjectColocalizationThresholdStage:
    """Threshold masks and reductions for object Manders/RWC/overlap metrics."""

    threshold_1: np.ndarray
    threshold_2: np.ndarray
    threshold_counts: np.ndarray
    combined_threshold_has_values: bool
    combined_costes_has_values: bool
    total_first_threshold: np.ndarray
    total_second_threshold: np.ndarray
    threshold_sum1: np.ndarray
    threshold_sum2: np.ndarray
    threshold_sum1_sq: np.ndarray
    threshold_sum2_sq: np.ndarray
    threshold_product_sum: np.ndarray
    total_first_costes: np.ndarray
    total_second_costes: np.ndarray
    costes_sum1: np.ndarray
    costes_sum2: np.ndarray

    @classmethod
    def from_base(
        cls,
        context: ObjectColocalizationRequestContext,
        base: ObjectColocalizationBaseStage,
        costes_threshold_pair: tuple[float, float],
    ) -> ObjectColocalizationThresholdStage:
        max_label = context.labels.max_label
        options = context.options
        threshold_metrics_requested = any(
            (options.do_manders, options.do_rwc, options.do_overlap)
        )
        if threshold_metrics_requested:
            first_threshold_scale = np.asarray(
                options.threshold_percent / 100,
                dtype=base.first_pixels.dtype,
            )
            second_threshold_scale = np.asarray(
                options.threshold_percent / 100,
                dtype=base.second_pixels.dtype,
            )
            threshold_1 = first_threshold_scale * np.asarray(
                base.max1,
                dtype=base.first_pixels.dtype,
            )
            threshold_2 = second_threshold_scale * np.asarray(
                base.max2,
                dtype=base.second_pixels.dtype,
            )
        else:
            threshold_1 = np.zeros(max_label, dtype=float)
            threshold_2 = np.zeros(max_label, dtype=float)
        threshold_reductions_requested = threshold_metrics_requested or (
            options.do_costes and base.full_first_pixels.size
        )
        if threshold_reductions_requested:
            first_costes_threshold, second_costes_threshold = costes_threshold_pair
            (
                total_first_threshold,
                total_second_threshold,
                threshold_sum1,
                threshold_sum2,
                threshold_sum1_sq,
                threshold_sum2_sq,
                threshold_product_sum,
                threshold_counts,
                combined_costes_has_values,
                total_first_costes,
                total_second_costes,
                costes_sum1,
                costes_sum2,
            ) = object_colocalization_threshold_reductions(
                base.first_pixels,
                base.second_pixels,
                base.object_labels,
                threshold_1,
                threshold_2,
                first_costes_threshold,
                second_costes_threshold,
                max_label,
            )
        else:
            empty = np.zeros(max_label, dtype=float)
            total_first_threshold = empty
            total_second_threshold = empty.copy()
            threshold_sum1 = empty.copy()
            threshold_sum2 = empty.copy()
            threshold_sum1_sq = empty.copy()
            threshold_sum2_sq = empty.copy()
            threshold_product_sum = empty.copy()
            threshold_counts = empty.copy()
            combined_costes_has_values = False
            total_first_costes = empty.copy()
            total_second_costes = empty.copy()
            costes_sum1 = empty.copy()
            costes_sum2 = empty.copy()
        return cls(
            threshold_1=threshold_1,
            threshold_2=threshold_2,
            threshold_counts=threshold_counts,
            combined_threshold_has_values=bool(np.any(threshold_counts > 0.0)),
            combined_costes_has_values=combined_costes_has_values,
            total_first_threshold=total_first_threshold,
            total_second_threshold=total_second_threshold,
            threshold_sum1=threshold_sum1,
            threshold_sum2=threshold_sum2,
            threshold_sum1_sq=threshold_sum1_sq,
            threshold_sum2_sq=threshold_sum2_sq,
            threshold_product_sum=threshold_product_sum,
            total_first_costes=total_first_costes,
            total_second_costes=total_second_costes,
            costes_sum1=costes_sum1,
            costes_sum2=costes_sum2,
        )


def _prepare_object_colocalization_context(
    image: object,
    labels: ObjectLabelValue,
    *,
    channel_1: int,
    channel_2: int,
    threshold_percent: float,
    do_correlation: bool,
    do_manders: bool,
    do_rwc: bool,
    do_overlap: bool,
    do_costes: bool,
    costes_method: CostesMethod,
    scale_max: int,
    costes_backend_provider: BackendProviderInput,
    image_pair_context: ColocalizationImagePairContext,
    object_label_context: ColocalizationObjectLabelContext,
) -> ObjectColocalizationRequestContext:
    image = ImagePayload.of(image)
    image_data = image_pair_context.image_data
    options = ColocalizationMeasurementOptions.from_options(
        threshold_percent=threshold_percent,
        do_correlation=do_correlation,
        do_manders=do_manders,
        do_rwc=do_rwc,
        do_overlap=do_overlap,
        do_costes=do_costes,
        costes_method=costes_method,
        scale_max=scale_max,
        costes_backend_provider=costes_backend_provider,
    )
    return ObjectColocalizationRequestContext(
        image=image,
        image_data=image_data,
        channel_1=channel_1,
        channel_2=channel_2,
        image_pair=image_pair_context,
        labels=object_label_context,
        options=options,
    )


def _empty_object_colocalization_rows(
    label_range: np.ndarray, *, slice_index: int = 0
) -> ObjectColocalizationColumnarMeasurements:
    return ObjectColocalizationMetricArrays.empty(len(label_range)).rows_for(
        label_range, slice_index=slice_index
    )


def _populate_object_correlation_metrics(
    options: ColocalizationMeasurementOptions,
    base: ObjectColocalizationBaseStage,
    metrics: ObjectColocalizationMetricArrays,
) -> None:
    if not options.do_correlation:
        return
    metrics.correlation = object_colocalization_correlation_reductions(
        base.first_pixels,
        base.second_pixels,
        base.object_labels,
        base.object_counts,
        base.sum1,
        base.sum2,
        len(base.object_counts),
    )
    metrics.correlation[~np.isfinite(metrics.correlation)] = 0.0


def _populate_object_threshold_metrics(
    context: ObjectColocalizationRequestContext,
    base: ObjectColocalizationBaseStage,
    threshold: ObjectColocalizationThresholdStage,
    metrics: ObjectColocalizationMetricArrays,
    rank_provider: ObjectColocalizationRankProvider,
) -> None:
    options = context.options
    if options.do_manders and threshold.combined_threshold_has_values:
        metrics.manders_m1 = _divide_measurements(
            threshold.threshold_sum1, threshold.total_first_threshold
        )
        metrics.manders_m2 = _divide_measurements(
            threshold.threshold_sum2, threshold.total_second_threshold
        )
    if options.do_rwc:
        rank_image_1 = rank_provider.ranks(
            context, base.first_pixels, channel_index=context.channel_1
        )
        rank_image_2 = rank_provider.ranks(
            context, base.second_pixels, channel_index=context.channel_2
        )
        max_rank = max(rank_image_1.max(), rank_image_2.max()) + 1
        if threshold.combined_threshold_has_values:
            weighted_first, weighted_second = object_colocalization_rwc_reductions(
                base.first_pixels,
                base.second_pixels,
                base.object_labels,
                threshold.threshold_1,
                threshold.threshold_2,
                rank_image_1,
                rank_image_2,
                int(max_rank),
                len(threshold.threshold_1),
            )
            metrics.rwc1 = _divide_measurements(
                weighted_first, threshold.total_first_threshold
            )
            metrics.rwc2 = _divide_measurements(
                weighted_second, threshold.total_second_threshold
            )
    if options.do_overlap and threshold.combined_threshold_has_values:
        metrics.overlap = _divide_measurements(
            threshold.threshold_product_sum,
            np.sqrt(threshold.threshold_sum1_sq * threshold.threshold_sum2_sq),
        )
        metrics.k1 = _divide_measurements(
            threshold.threshold_product_sum, threshold.threshold_sum1_sq
        )
        metrics.k2 = _divide_measurements(
            threshold.threshold_product_sum, threshold.threshold_sum2_sq
        )


def _populate_object_costes_metrics(
    options: ColocalizationMeasurementOptions,
    base: ObjectColocalizationBaseStage,
    threshold: ObjectColocalizationThresholdStage,
    metrics: ObjectColocalizationMetricArrays,
) -> None:
    if not (
        options.do_costes
        and base.full_first_pixels.size
        and threshold.combined_costes_has_values
    ):
        return
    metrics.costes_m1 = _divide_measurements(
        threshold.costes_sum1, threshold.total_first_costes
    )
    metrics.costes_m2 = _divide_measurements(
        threshold.costes_sum2, threshold.total_second_costes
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
        if options.do_correlation:
            phase_started_at = time.perf_counter()
            corr, slope, _ = ColocalizationCostesBackendStrategy.for_memory_type(
                backend_provider=options.costes_backend_provider
            ).correlation_slopes(fi, si)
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
                thr_fi_c, thr_si_c = costes_backend(
                    backend_provider=options.costes_backend_provider
                ).scaled_second_channel_costes(fi, si, options.scale_max)
            else:
                fast_mode = options.costes_method == CostesMethod.FAST
                thr_fi_c, thr_si_c = costes_backend(
                    backend_provider=options.costes_backend_provider
                ).linear_costes(fi, si, options.scale_max, fast_mode)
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


def _measure_colocalization_objects_core(
    context: ObjectColocalizationRequestContext,
    *,
    rank_provider: ObjectColocalizationRankProvider = DirectObjectColocalizationRankProvider(),
    threshold_batch: ColocalizationCostesThresholdBatch | None = None,
) -> Tuple[RuntimeArrayData, ObjectColocalizationColumnarMeasurements]:
    """Measure colocalization between two channels within labeled objects."""
    total_started_at = time.perf_counter()
    phase_started_at = time.perf_counter()
    runtime_profiler.log(
        "coloc_object_prepare_context",
        time.perf_counter() - phase_started_at,
        function="measure_colocalization_objects",
        channel_1=context.channel_1,
        channel_2=context.channel_2,
        objects=context.labels.max_label,
        object_pixels=int(context.labels.object_labels.size),
    )
    if not context.has_labels:
        return (
            context.image.metadata.project_channel_payload(
                context.image, context.image_data, context.channel_1
            ),
            _empty_object_colocalization_rows(
                context.labels.label_range,
                slice_index=context.labels.slice_index,
            ),
        )
    if not context.has_object_pixels:
        return (
            context.image.metadata.project_channel_payload(
                context.image, context.image_data, context.channel_1
            ),
            _empty_object_colocalization_rows(
                context.labels.label_range, slice_index=context.labels.slice_index
            ),
        )
    phase_started_at = time.perf_counter()
    base = ObjectColocalizationBaseStage.from_context(context)
    runtime_profiler.log(
        "coloc_object_base_reductions",
        time.perf_counter() - phase_started_at,
        function="measure_colocalization_objects",
        channel_1=context.channel_1,
        channel_2=context.channel_2,
        pixels=int(base.object_labels.size),
    )
    phase_started_at = time.perf_counter()
    metrics = ObjectColocalizationMetricArrays.empty(context.labels.max_label)
    _populate_object_correlation_metrics(context.options, base, metrics)
    runtime_profiler.log(
        "coloc_object_correlation_metrics",
        time.perf_counter() - phase_started_at,
        function="measure_colocalization_objects",
        channel_1=context.channel_1,
        channel_2=context.channel_2,
    )
    phase_started_at = time.perf_counter()
    resolved_costes_thresholds = context.resolve_costes_thresholds(
        base, metrics, threshold_batch
    )
    runtime_profiler.log(
        "coloc_object_costes_thresholds",
        time.perf_counter() - phase_started_at,
        function="measure_colocalization_objects",
        channel_1=context.channel_1,
        channel_2=context.channel_2,
        provided=context.has_provided_costes_thresholds,
    )
    phase_started_at = time.perf_counter()
    costes_threshold_pair = (
        (0.0, 0.0)
        if resolved_costes_thresholds is None
        else (
            _pixel_dtype_threshold(
                base.first_pixels, resolved_costes_thresholds.first
            ),
            _pixel_dtype_threshold(
                base.second_pixels, resolved_costes_thresholds.second
            ),
        )
    )
    threshold = ObjectColocalizationThresholdStage.from_base(
        context, base, costes_threshold_pair
    )
    runtime_profiler.log(
        "coloc_object_threshold_stage",
        time.perf_counter() - phase_started_at,
        function="measure_colocalization_objects",
        channel_1=context.channel_1,
        channel_2=context.channel_2,
        thresholds=threshold.combined_threshold_has_values,
    )
    phase_started_at = time.perf_counter()
    _populate_object_threshold_metrics(context, base, threshold, metrics, rank_provider)
    runtime_profiler.log(
        "coloc_object_threshold_metrics",
        time.perf_counter() - phase_started_at,
        function="measure_colocalization_objects",
        channel_1=context.channel_1,
        channel_2=context.channel_2,
    )
    phase_started_at = time.perf_counter()
    _populate_object_costes_metrics(context.options, base, threshold, metrics)
    runtime_profiler.log(
        "coloc_object_costes_metrics",
        time.perf_counter() - phase_started_at,
        function="measure_colocalization_objects",
        channel_1=context.channel_1,
        channel_2=context.channel_2,
    )
    phase_started_at = time.perf_counter()
    rows = metrics.rows_for(
        context.labels.label_range, slice_index=context.labels.slice_index
    )
    runtime_profiler.log(
        "coloc_object_rows",
        time.perf_counter() - phase_started_at,
        function="measure_colocalization_objects",
        channel_1=context.channel_1,
        channel_2=context.channel_2,
        rows=len(rows),
    )
    runtime_profiler.log(
        "coloc_object_total",
        time.perf_counter() - total_started_at,
        function="measure_colocalization_objects",
        channel_1=context.channel_1,
        channel_2=context.channel_2,
    )
    return (
        context.image.metadata.project_channel_payload(
            context.image, context.image_data, context.channel_1
        ),
        rows,
    )


@required_axis_roles(ColourAxis)
@composed_image_payload
@numpy(contract=FlexibleContract)
@special_inputs("labels")
@object_label_input_execution_mode(SliceAlignedLabels)
@runtime_bound_parameters(
    _ObjectColocalizationRankProviderRuntimeParameter,
    _ColocalizationThresholdMaskOutputsRuntimeParameter,
    _ColocalizationCostesThresholdBatchRuntimeParameter,
)
def measure_colocalization_objects(
    image: ImagePayload,
    labels: ObjectLabelValue,
    measurement_scope: CellProfilerMeasurementTargetScope = CellProfilerMeasurementTargetScope.OBJECT,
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
    costes_backend_provider: BackendProviderInput = DEFAULT_CELLPROFILER_BACKEND_SELECTION,
    costes_thresholds: ColocalizationCostesThresholds | None = None,
    image_pair_context: ColocalizationImagePairContext | None = None,
    object_label_context: ColocalizationObjectLabelContext | None = None,
    threshold_mask_groups: ColocalizationThresholdMaskGroupsInput = (),
    threshold_mask_outputs: tuple[ColocalizationThresholdMaskRuntimeOutput, ...] = (),
    *,
    rank_provider: ObjectColocalizationRankProvider = _DIRECT_OBJECT_COLOCALIZATION_RANK_PROVIDER,
    costes_threshold_batch: RuntimeSliceInvariantValue | None = None,
) -> Tuple[RuntimeArrayData | AlignedImageStack, ColumnarRows]:
    """Measure image and/or object colocalization through one declared callable.

    Args:
        labels: Object-label plane defining the regions that receive separate
            colocalization measurements.
        channel_1: Zero-based index of the first image channel to compare.
        channel_2: Zero-based index of the second image channel to compare.
        scale_max: Maximum integer intensity scale used by the Costes threshold
            search; omit it to infer the scale from source-image metadata.
        costes_thresholds: Precomputed Costes thresholds for this image pair;
            leave unset to calculate them from the selected channels.
        image_pair_context: Prepared selected-channel pixels and validity mask for
            repeated object measurements; leave unset for ordinary calls.
        object_label_context: Prepared label reductions aligned to the selected
            image pair; leave unset for ordinary calls.
    """
    target_scope = coerce_cellprofiler_measurement_target_scope(
        measurement_scope,
        CellProfilerMeasurementTargetScope.OBJECT,
    ).measurement_scope_selection
    if costes_threshold_batch is not None and not isinstance(
        costes_threshold_batch, ColocalizationCostesThresholdBatch
    ):
        raise TypeError("Costes threshold batch must be a runtime cache instance.")
    image_payload = ImagePayload.of(image)
    resolved_image_pair = (
        ColocalizationImagePairContext.from_request(
            image_payload, channel_1=channel_1, channel_2=channel_2
        )
        if image_pair_context is None
        else image_pair_context
    )
    resolved_labels = (
        ColocalizationObjectLabelContext.from_labels(
            labels,
            image_pair=resolved_image_pair,
        )
        if object_label_context is None
        else object_label_context
    )
    resolved_scale_max = (
        int(scale_max)
        if scale_max is not None
        else ColocalizationCostesThresholdRequest.inferred_scale_max_for_image_pair(
            image_payload, resolved_image_pair.image_data, channel_1, channel_2
        )
    )
    context = replace(
        _prepare_object_colocalization_context(
            image_payload,
            labels,
            channel_1=channel_1,
            channel_2=channel_2,
            threshold_percent=threshold_percent,
            do_correlation=do_correlation,
            do_manders=do_manders,
            do_rwc=do_rwc,
            do_overlap=do_overlap,
            do_costes=do_costes,
            costes_method=costes_method,
            scale_max=resolved_scale_max,
            costes_backend_provider=costes_backend_provider,
            image_pair_context=resolved_image_pair,
            object_label_context=resolved_labels,
        ),
        provided_costes_thresholds=costes_thresholds,
    )
    output, object_rows = _measure_colocalization_objects_core(
        context,
        rank_provider=rank_provider,
        threshold_batch=costes_threshold_batch,
    )
    output = _colocalization_threshold_mask_canonical_output(
        image,
        threshold_mask_groups=threshold_mask_groups,
        threshold_mask_outputs=threshold_mask_outputs,
        fallback_channel_index=channel_1,
    )
    if not target_scope.includes(MeasurementScope.SAMPLE):
        return (output, object_rows)
    image_row = _colocalization_measurement(
        context.image_pair.first_image,
        context.image_pair.second_image,
        options=context.options,
        valid_mask=context.image_pair.pair_valid_mask,
    )
    image_rows = _colocalization_image_measurement_rows(image_row)
    if not target_scope.includes(MeasurementScope.OBJECT):
        return (output, image_rows)
    return (output, ConcatenatedColumnarRows((image_rows, object_rows)))


def measure_colocalization_objects_batch(
    func: Callable[..., object],
    requests: tuple[RuntimeBatchInvocationRequest, ...],
    execute_request: Callable[
        [Callable[..., object], RuntimeBatchInvocationRequest], object
    ],
) -> list[object]:
    """Batch object colocalization over shared image-pair thresholds and ranks."""
    threshold_batch = ColocalizationCostesThresholdBatch()
    rank_provider = CachedObjectColocalizationRankProvider()
    outputs: list[object] = []
    profile_enabled = runtime_profiler.enabled()
    for request in requests:
        request_started_at = time.perf_counter() if profile_enabled else 0.0
        phase_started_at = time.perf_counter() if profile_enabled else 0.0
        prepared_kwargs = {
            **threshold_batch.request_kwargs(request),
            "rank_provider": rank_provider,
        }
        if profile_enabled:
            runtime_profiler.log(
                "coloc_object_batch_prepare",
                time.perf_counter() - phase_started_at,
                function="measure_colocalization_objects",
            )
        phase_started_at = time.perf_counter() if profile_enabled else 0.0
        outputs.append(execute_request(func, replace(request, kwargs=prepared_kwargs)))
        if profile_enabled:
            runtime_profiler.log(
                "coloc_object_batch_fallback",
                time.perf_counter() - phase_started_at,
                function="measure_colocalization_objects",
            )
            runtime_profiler.log(
                "coloc_object_batch_request",
                time.perf_counter() - request_started_at,
                function="measure_colocalization_objects",
            )
    return outputs


def _prepare_measure_colocalization_objects() -> None:
    """Compile object-colocalization reduction kernels before measured execution."""
    _prepare_measure_colocalization()
    first_image = np.linspace(0.0, 1.0, 16, dtype=np.float32).reshape(4, 4)
    second_image = np.linspace(1.0, 0.0, 16, dtype=np.float32).reshape(4, 4)
    image = np.stack((first_image, second_image))
    labels = np.repeat(np.arange(1, 5, dtype=np.int32), 4).reshape(4, 4)
    image_payload = ImagePayload.of(image)
    image_pair_context = ColocalizationImagePairContext.from_request(
        image_payload, channel_1=0, channel_2=1
    )
    object_label_context = ColocalizationObjectLabelContext.from_labels(
        labels, image_pair=image_pair_context
    )
    for threshold_metrics in (False, True):
        context = _prepare_object_colocalization_context(
            image_payload,
            labels,
            channel_1=0,
            channel_2=1,
            threshold_percent=15.0,
            do_correlation=True,
            do_manders=threshold_metrics,
            do_rwc=threshold_metrics,
            do_overlap=threshold_metrics,
            do_costes=True,
            costes_method=CostesMethod.FASTER,
            scale_max=255,
            costes_backend_provider=DEFAULT_CELLPROFILER_BACKEND_SELECTION,
            image_pair_context=image_pair_context,
            object_label_context=object_label_context,
        )
        _measure_colocalization_objects_core(context)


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


measurement_image_batch_executor(measure_colocalization_objects_batch)(
    measure_colocalization_objects
)
measure_colocalization.__arraypipe_prepare__ = _prepare_measure_colocalization
measure_colocalization_objects.__arraypipe_prepare__ = (
    _prepare_measure_colocalization_objects
)
