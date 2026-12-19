from __future__ import annotations

import time
from collections.abc import Callable
from dataclasses import replace
from typing import Tuple

import numpy as np
from arraypipe.axes.axis_declarations import ColourAxis
from arraypipe.callable.callable_declarations import KeywordRuntimeParameter
from arraypipe.memory.decorators import processing_prepare
from arraypipe.array_callable.object_label_execution_modes import SliceAlignedLabels
from arraypipe.array_callable.processing_contracts import FlexibleContract
from arraypipe.orchestrator.dataset_step_execution import RuntimeBatchInvocationRequest
from arraypipe.callable.runtime_batch_executors import measurement_image_batch_executor
from arraypipe.measurements.concatenated_columnar_rows import ConcatenatedColumnarRows
from arraypipe.measurements.runtime_measurements import MeasurementScope
from arraypipe.memory import numpy
from arraypipe.object_labels.runtime_object_labels import ObjectLabelValue
from arraypipe.payload.aligned_image_stacks import AlignedImageStack
from arraypipe.payload.runtime_array_values import RuntimeArrayData
from arraypipe.payload.runtime_image_values import ImagePayload
from arraypipe.payload.runtime_plane_projection import RuntimeSliceInvariantValue
from arraypipe.payload.runtime_tabular_values import ColumnarRows
from arraypipe.array_callable.object_label_execution_modes import object_label_input_execution_mode
from arraypipe.payload.aligned_image_payload import composed_image_payload
from arraypipe.callable.function_contracts import (
    required_axis_roles,
    runtime_bound_parameters,
    special_inputs,
)

from openhcs.interop.cellprofiler.measurement_scope import (
    CellProfilerMeasurementTargetScope,
    coerce_cellprofiler_measurement_target_scope,
)
from openhcs.processing.backends.cellprofiler.colocalization_family.colocalization_costes import (
    object_colocalization_correlation_reductions,
    object_colocalization_rwc_reductions,
)
from openhcs.processing.backends.cellprofiler.colocalization_family.colocalization_costes_batch import (
    ColocalizationCostesThresholdBatch,
    ColocalizationCostesThresholdRequest,
)
from openhcs.processing.backends.cellprofiler.colocalization_family.colocalization_execution import (
    _colocalization_measurement,
    _prepare_measure_colocalization,
    runtime_profiler,
)
from openhcs.processing.backends.cellprofiler.colocalization_family.colocalization_helpers import (
    _colocalization_image_measurement_rows,
    _colocalization_threshold_mask_canonical_output,
    _divide_measurements,
    _pixel_dtype_threshold,
)
from openhcs.processing.backends.cellprofiler.colocalization_family.colocalization_models import (
    ColocalizationCostesThresholds,
    ColocalizationImagePairContext,
    ColocalizationMeasurementOptions,
    ColocalizationObjectLabelContext,
    ColocalizationThresholdMaskGroupsInput,
    ColocalizationThresholdMaskRuntimeOutput,
    CostesMethod,
    _ColocalizationThresholdMaskOutputsRuntimeParameter,
)
from collections.abc import Mapping
from dataclasses import field
from types import MappingProxyType
from typing import ClassVar
from arraypipe.measurements.measurement_row_materialization import ObjectMeasurementColumnarRows
from arraypipe.measurements.runtime_measurements import MeasurementRowAxisField
from arraypipe.util.field_spec import FieldSpec
from openhcs.processing.backends.cellprofiler.colocalization_family.colocalization import ObjectColocalizationMeasurements
from openhcs.processing.backends.cellprofiler.colocalization_family.colocalization_costes import (
    object_colocalization_base_reductions,
    object_colocalization_threshold_reductions,
)
from openhcs.processing.backends.cellprofiler.colocalization_family.colocalization_costes_prefix import (
    UnitIntervalDenseRankSemantics,
)
from openhcs.processing.backends.cellprofiler.colocalization_family.colocalization_models import (
    ColocalizationFullPairPixelsMixin,
    ColocalizationObjectLabelArraysMixin,
    ImageImageDataMixin,
    ObjectColocalizationRankCacheKey,
    SliceIndexColumnsMixin,
)
from openhcs.processing.backends.cellprofiler.shared._backend import (
    DEFAULT_CELLPROFILER_BACKEND_SELECTION,
    BackendProviderInput,
)
from dataclasses import dataclass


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

@dataclass(frozen=True, kw_only=True)
class ObjectColocalizationBaseStage(
    ColocalizationFullPairPixelsMixin,
    ColocalizationObjectLabelArraysMixin,
):
    """Per-object base reductions used by all downstream object metrics."""

    first_pixels: np.ndarray
    second_pixels: np.ndarray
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

    def ranks(
        self,
        context: ObjectColocalizationRequestContext,
        pixels: np.ndarray,
        *,
        channel_index: int,
    ) -> np.ndarray:
        """Return dense CellProfiler RWC ranks for the supplied object pixels."""
        del channel_index
        return UnitIntervalDenseRankSemantics(pixels).ranks(
            preferred_scale=context.options.scale_max,
            proven_unit_interval_scale=context.options.unit_interval_intensity_scale,
        )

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
            ranks = super().ranks(context, pixels, channel_index=channel_index)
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



_DIRECT_OBJECT_COLOCALIZATION_RANK_PROVIDER = ObjectColocalizationRankProvider()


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
    options = ColocalizationMeasurementOptions(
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


def _measure_colocalization_objects_core(
    context: ObjectColocalizationRequestContext,
    *,
    rank_provider: ObjectColocalizationRankProvider = _DIRECT_OBJECT_COLOCALIZATION_RANK_PROVIDER,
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


@processing_prepare(measure_colocalization_objects)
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


measurement_image_batch_executor(measure_colocalization_objects_batch)(
    measure_colocalization_objects
)
