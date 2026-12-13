from __future__ import annotations

from abc import abstractmethod
from collections.abc import Mapping
from dataclasses import dataclass, field
from types import MappingProxyType
from typing import ClassVar

import numpy as np
from arraypipe.measurements.measurement_row_materialization import ObjectMeasurementColumnarRows
from arraypipe.measurements.runtime_measurements import MeasurementRowAxisField
from arraypipe.payload.field_spec import FieldSpec
from arraypipe.payload.runtime_plane_projection import RuntimeSliceInvariantValue

from openhcs.processing.backends.cellprofiler.colocalization_family.colocalization import ObjectColocalizationMeasurements
from openhcs.processing.backends.cellprofiler.colocalization_family.colocalization_costes import (
    object_colocalization_base_reductions,
    object_colocalization_threshold_reductions,
)
from openhcs.processing.backends.cellprofiler.colocalization_family.colocalization_costes_prefix import (
    UnitIntervalDenseRankSemantics,
)
from openhcs.processing.backends.cellprofiler.colocalization_family.colocalization_costes_batch import (
    ColocalizationCostesThresholdBatch,
    ColocalizationCostesThresholdRequest,
)
from openhcs.processing.backends.cellprofiler.colocalization_family.colocalization_models import (
    ColocalizationCostesThresholds,
    ColocalizationFullPairPixelsMixin,
    ColocalizationImagePairContext,
    ColocalizationMeasurementOptions,
    ColocalizationObjectLabelArraysMixin,
    ColocalizationObjectLabelContext,
    ImageImageDataMixin,
    ObjectColocalizationRankCacheKey,
    SliceIndexColumnsMixin,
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
            ranks = UnitIntervalDenseRankSemantics(pixels).ranks(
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
