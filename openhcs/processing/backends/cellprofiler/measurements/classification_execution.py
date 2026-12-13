from __future__ import annotations

import json
from dataclasses import dataclass

import numpy as np
from arraypipe.callable.processing_contracts import Pure2DContract
from arraypipe.callable.runtime_batch_contracts import SliceIndexRuntimeParameter
from arraypipe.measurements.measurement_row_materialization import DataclassMeasurementColumnarRows
from arraypipe.memory.decorators import numpy
from arraypipe.object_labels.object_label_storage import object_label_dense_array
from arraypipe.object_labels.runtime_object_labels import ObjectLabelValue
from arraypipe.payload.aligned_image_payload import pack_aligned_image_outputs
from arraypipe.payload.aligned_image_stacks import AlignedImageStack
from arraypipe.payload.payload_axes import ColourSampleAxisSpec
from arraypipe.payload.runtime_array_values import RuntimeArrayData
from arraypipe.payload.runtime_image_values import ImagePayload
from arraypipe.pipeline.function_contracts import (
    runtime_bound_parameters,
    special_inputs,
)

from openhcs.processing.backends.cellprofiler.measurements.classification import (
    ClassificationResult,
    _ClassificationMeasurement1ValuesRuntimeParameter,
    _ClassificationMeasurement2ValuesRuntimeParameter,
    _ClassificationMeasurementValuesRuntimeParameter,
)
from openhcs.processing.backends.cellprofiler.measurements.classification_backend import (
    ObjectClassificationBackendStrategy,
    object_classification_backend,
)
from openhcs.processing.backends.cellprofiler.measurements.classification_parameters import (
    _ClassificationRuleValuesRuntimeParameter,
    _ClassifiedImageRuleIndicesRuntimeParameter,
    classification_rgb_image,
)
from openhcs.processing.backends.cellprofiler.measurements.classification_types import (
    ClassificationBinChoice,
    ClassificationMeasurementVector,
    ClassificationThresholdMethod,
    SingleMeasurementClassificationRule,
    classification_threshold,
)
from openhcs.processing.backends.cellprofiler.shared._backend import (
    DEFAULT_CELLPROFILER_BACKEND_SELECTION,
    BackendProviderInput,
)


@dataclass(frozen=True, slots=True)
class SingleMeasurementClassificationRequest:
    """Semantic request for single-measurement object classification."""

    rule: SingleMeasurementClassificationRule
    measurement_values: np.ndarray | None = None

    def classify(
        self,
        image: np.ndarray,
        labels: np.ndarray,
        backend: ObjectClassificationBackendStrategy,
    ) -> tuple[np.ndarray, ClassificationResult]:
        bound_labels = backend.for_labels(labels)
        unique_labels = bound_labels.positive_label_ids()
        num_objects = len(unique_labels)
        if self.rule.bin_choice is ClassificationBinChoice.EVEN:
            low_threshold = self.rule.low_threshold
            high_threshold = self.rule.high_threshold
            if low_threshold >= high_threshold:
                low_threshold, high_threshold = (high_threshold, low_threshold)
            thresholds = np.linspace(
                low_threshold,
                high_threshold,
                self.rule.bin_count + 1,
            )
        else:
            thresholds = np.asarray(self.rule.custom_thresholds, dtype=float)
        threshold_list = []
        if self.rule.wants_low_bin:
            threshold_list.append(-np.inf)
        threshold_list.extend(thresholds.tolist())
        if self.rule.wants_high_bin:
            threshold_list.append(np.inf)
        thresholds = np.array(threshold_list)
        num_bins = len(thresholds) - 1
        if self.rule.bin_names is not None:
            names = list(self.rule.bin_names)
        else:
            names = [f"Bin_{index + 1}" for index in range(num_bins)]
        while len(names) < num_bins:
            names.append(f"Bin_{len(names) + 1}")
        if num_objects == 0:
            return (
                np.zeros_like(labels, dtype=np.int32),
                classification_result_from_bins(
                    unique_labels,
                    np.zeros(0, dtype=np.int32),
                    names,
                ),
            )
        if self.measurement_values is None:
            values = bound_labels.mean_intensity_values(image, unique_labels)
        else:
            values = ClassificationMeasurementVector.from_value(
                self.measurement_values
            ).aligned_to_labels(unique_labels)
        object_bins = np.zeros(num_objects, dtype=np.int32)
        for index, value in enumerate(values):
            if np.isnan(value):
                object_bins[index] = 0
            else:
                for bin_index in range(num_bins):
                    if thresholds[bin_index] < value <= thresholds[bin_index + 1]:
                        object_bins[index] = bin_index + 1
                        break
        return (
            bound_labels.apply_object_bins(unique_labels, object_bins),
            classification_result_from_bins(unique_labels, object_bins, names),
        )


@dataclass(frozen=True, slots=True)
class TwoMeasurementClassificationRequest:
    """Semantic request for two-measurement object classification."""

    measurement1_values: np.ndarray | None = None
    measurement2_values: np.ndarray | None = None
    threshold1_method: ClassificationThresholdMethod = (
        ClassificationThresholdMethod.MEAN
    )
    threshold1_value: float = 0.5
    threshold2_method: ClassificationThresholdMethod = (
        ClassificationThresholdMethod.MEAN
    )
    threshold2_value: float = 0.5
    low_low_name: str = "low_low"
    low_high_name: str = "low_high"
    high_low_name: str = "high_low"
    high_high_name: str = "high_high"

    def classify(
        self,
        image: np.ndarray,
        labels: np.ndarray,
        backend: ObjectClassificationBackendStrategy,
    ) -> tuple[np.ndarray, ClassificationResult]:
        bound_labels = backend.for_labels(labels)
        unique_labels = bound_labels.positive_label_ids()
        num_objects = len(unique_labels)
        names = [
            self.low_low_name,
            self.high_low_name,
            self.low_high_name,
            self.high_high_name,
        ]
        if num_objects == 0:
            return (
                labels,
                classification_result_from_bins(
                    unique_labels,
                    np.zeros(0, dtype=np.int32),
                    names,
                ),
            )
        if self.measurement1_values is None:
            values1 = bound_labels.mean_intensity_values(image, unique_labels)
        else:
            values1 = ClassificationMeasurementVector.from_value(
                self.measurement1_values
            ).aligned_to_labels(unique_labels)
        if self.measurement2_values is None:
            values2 = np.bincount(
                labels.astype(np.intp, copy=False).ravel(),
                minlength=int(unique_labels[-1]) + 1 if num_objects else 1,
            )[unique_labels].astype(float)
        else:
            values2 = ClassificationMeasurementVector.from_value(
                self.measurement2_values
            ).aligned_to_labels(unique_labels)
        t1 = classification_threshold(
            values1,
            self.threshold1_method,
            self.threshold1_value,
        )
        t2 = classification_threshold(
            values2,
            self.threshold2_method,
            self.threshold2_value,
        )
        high1 = values1 >= t1
        high2 = values2 >= t2
        has_nan = np.isnan(values1) | np.isnan(values2)
        object_class = np.zeros(num_objects, dtype=np.int32)
        object_class[~high1 & ~high2 & ~has_nan] = 1
        object_class[high1 & ~high2 & ~has_nan] = 2
        object_class[~high1 & high2 & ~has_nan] = 3
        object_class[high1 & high2 & ~has_nan] = 4
        return (
            labels,
            classification_result_from_bins(unique_labels, object_class, names),
        )


@dataclass(frozen=True, slots=True)
class IntensityBinsClassificationRequest:
    """Semantic request for intensity-bin object classification."""

    num_bins: int = 3
    use_percentiles: bool = True

    def classify(
        self,
        image: np.ndarray,
        labels: np.ndarray,
        backend: ObjectClassificationBackendStrategy,
    ) -> tuple[np.ndarray, ClassificationResult]:
        bound_labels = backend.for_labels(labels)
        unique_labels = bound_labels.positive_label_ids()
        num_objects = len(unique_labels)
        bin_names = [f"Intensity_Bin_{index + 1}" for index in range(self.num_bins)]
        if num_objects == 0:
            return (
                labels,
                classification_result_from_bins(
                    unique_labels,
                    np.zeros(0, dtype=np.int32),
                    bin_names,
                ),
            )
        values = bound_labels.mean_intensity_values(image, unique_labels)
        valid_mask = ~np.isnan(values)
        valid_values = values[valid_mask]
        if len(valid_values) == 0:
            return (
                labels,
                classification_result_from_bins(
                    unique_labels,
                    np.zeros(num_objects, dtype=np.int32),
                    bin_names,
                ),
            )
        if self.use_percentiles:
            percentiles = np.linspace(0, 100, self.num_bins + 1)
            thresholds = np.percentile(valid_values, percentiles)
        else:
            thresholds = np.linspace(
                np.min(valid_values), np.max(valid_values), self.num_bins + 1
            )
        object_bins = np.zeros(num_objects, dtype=np.int32)
        for index, value in enumerate(values):
            if np.isnan(value):
                continue
            for bin_index in range(self.num_bins):
                if bin_index == self.num_bins - 1:
                    if thresholds[bin_index] <= value <= thresholds[bin_index + 1]:
                        object_bins[index] = bin_index + 1
                elif thresholds[bin_index] <= value < thresholds[bin_index + 1]:
                    object_bins[index] = bin_index + 1
                    break
        return (
            labels,
            classification_result_from_bins(unique_labels, object_bins, bin_names),
        )


def classification_result_from_bins(
    unique_labels: np.ndarray, object_bins: np.ndarray, names: list[str]
) -> ClassificationResult:
    """Return serialized ClassifyObjects measurement rows from bin ids."""
    num_objects = len(unique_labels)
    bin_counts: dict[str, int] = {}
    bin_percentages: dict[str, float] = {}
    for bin_index, name in enumerate(names):
        count = np.sum(object_bins == bin_index + 1)
        bin_counts[name] = int(count)
        bin_percentages[name] = (
            float(count / num_objects * 100) if num_objects > 0 else 0.0
        )
    object_classes: dict[int, str] = {}
    for index, label_value in enumerate(unique_labels):
        if object_bins[index] > 0:
            object_classes[int(label_value)] = names[object_bins[index] - 1]
    return ClassificationResult(
        total_objects=num_objects,
        bin_counts=json.dumps(bin_counts),
        bin_percentages=json.dumps(bin_percentages),
        object_classes=json.dumps(object_classes),
    )


@numpy(contract=Pure2DContract)
@special_inputs("labels")
@runtime_bound_parameters(
    _ClassificationMeasurementValuesRuntimeParameter,
    _ClassificationRuleValuesRuntimeParameter,
    _ClassifiedImageRuleIndicesRuntimeParameter,
    SliceIndexRuntimeParameter,
)
def classify_objects_single_measurement(
    image: ImagePayload,
    labels: ObjectLabelValue,
    measurement_feature: str = "",
    measurement_values: np.ndarray | None = None,
    measurement_values_by_rule: tuple[np.ndarray, ...] = (),
    classification_rules: tuple[SingleMeasurementClassificationRule, ...] = (),
    bin_choice: ClassificationBinChoice = ClassificationBinChoice.EVEN,
    bin_count: int = 3,
    low_threshold: float = 0.0,
    high_threshold: float = 1.0,
    wants_low_bin: bool = False,
    wants_high_bin: bool = False,
    custom_thresholds: tuple[float, ...] = (0.0, 1.0),
    bin_names: tuple[str, ...] | None = None,
    retained_image_name: str | None = None,
    classified_image_rule_indices: tuple[int, ...] = (),
    classification_backend_provider: BackendProviderInput = DEFAULT_CELLPROFILER_BACKEND_SELECTION,
) -> tuple[RuntimeArrayData | AlignedImageStack, DataclassMeasurementColumnarRows]:
    """Classify objects based on one measurement or declared rule rows.

    Args:
        labels: Object regions assigned to measurement bins or rule classes.
        classification_rules: Ordered typed rules; each rule may override the
            single-measurement bin controls for one classified output.
        bin_choice: Use evenly spaced boundaries or explicit custom limits.
        bin_count: Number of equal-width bins between the low and high thresholds.
        low_threshold: Lower edge of the evenly spaced classification range.
        high_threshold: Upper edge of the evenly spaced classification range.
        wants_low_bin: Add a bin for values at or below the configured range.
        wants_high_bin: Add a bin for values above the configured range.
        custom_thresholds: Ascending bin boundaries used by the custom bin policy.
        bin_names: Optional display names in resulting bin order.
    """
    labels = object_label_dense_array(labels, dtype=np.int32)
    image_array = np.asarray(image)
    if labels.ndim != 2:
        raise ValueError(
            "ClassifyObjects requires labels already projected to one 2-D plane, "
            f"got {labels.shape!r}."
        )
    requires_intensity_image = (
        any(
            rule_index >= len(measurement_values_by_rule)
            or measurement_values_by_rule[rule_index] is None
            for rule_index in range(len(classification_rules))
        )
        if classification_rules
        else measurement_values is None
    )
    if requires_intensity_image and (
        image_array.ndim != 2 or labels.shape != image_array.shape
    ):
        raise ValueError(
            "ClassifyObjects intensity image and projected labels must be 2-D and "
            "share a shape; got "
            f"image {image_array.shape!r} and labels {labels.shape!r}."
        )
    backend = object_classification_backend(
        backend_provider=classification_backend_provider
    )
    classified_image_metadata = image.metadata.with_axis(ColourSampleAxisSpec(), -1)
    if classification_rules:
        results: list[ClassificationResult] = []
        classified_images: list[RuntimeArrayData] = []
        for rule_index, rule in enumerate(classification_rules):
            rule_values = (
                measurement_values_by_rule[rule_index]
                if rule_index < len(measurement_values_by_rule)
                else None
            )
            classified_labels, result = SingleMeasurementClassificationRequest(
                rule=rule,
                measurement_values=rule_values,
            ).classify(image, labels, backend)
            classified_images.append(
                image.with_pixels(classification_rgb_image(classified_labels),
                    metadata=classified_image_metadata,)
            )
            results.append(result)
        configured_output_indices = tuple(
            output_index
            for rule_index, rule in enumerate(classification_rules)
            for output_index in rule.retained_image_rule_indices(rule_index)
        )
        if classified_image_rule_indices != configured_output_indices:
            raise ValueError(
                "ClassifyObjects declared image outputs do not match active "
                "classification rules: "
                f"{classified_image_rule_indices!r} != {configured_output_indices!r}."
            )
        output = (
            pack_aligned_image_outputs(
                tuple(
                    classified_images[index] for index in classified_image_rule_indices
                )
            )
            if classified_image_rule_indices
            else labels
        )
        return (output, ClassificationResult.columnar(tuple(results)))
    classified_labels, result = SingleMeasurementClassificationRequest(
        rule=SingleMeasurementClassificationRule(
            measurement_feature=measurement_feature,
            bin_choice=bin_choice,
            bin_count=bin_count,
            low_threshold=low_threshold,
            high_threshold=high_threshold,
            wants_low_bin=wants_low_bin,
            wants_high_bin=wants_high_bin,
            custom_thresholds=custom_thresholds,
            bin_names=bin_names,
            retained_image_name=retained_image_name,
        ),
        measurement_values=measurement_values,
    ).classify(image, labels, backend)
    configured_output_indices = () if retained_image_name is None else (0,)
    if classified_image_rule_indices != configured_output_indices:
        raise ValueError(
            "ClassifyObjects declared image outputs do not match the active "
            f"classification rule: {classified_image_rule_indices!r} != "
            f"{configured_output_indices!r}."
        )
    output = (
        image.with_pixels(classification_rgb_image(classified_labels),
            metadata=classified_image_metadata,)
        if classified_image_rule_indices
        else labels
    )
    return (output, ClassificationResult.columnar(result))


@numpy(contract=Pure2DContract)
@special_inputs("labels")
@runtime_bound_parameters(
    _ClassificationMeasurement1ValuesRuntimeParameter,
    _ClassificationMeasurement2ValuesRuntimeParameter,
)
def classify_objects_two_measurements(
    image: np.ndarray,
    labels: ObjectLabelValue,
    measurement1_feature: str = "",
    measurement2_feature: str = "",
    measurement1_values: np.ndarray | None = None,
    measurement2_values: np.ndarray | None = None,
    threshold1_method: ClassificationThresholdMethod = ClassificationThresholdMethod.MEAN,
    threshold1_value: float = 0.5,
    threshold2_method: ClassificationThresholdMethod = ClassificationThresholdMethod.MEAN,
    threshold2_value: float = 0.5,
    low_low_name: str = "low_low",
    low_high_name: str = "low_high",
    high_low_name: str = "high_low",
    high_high_name: str = "high_high",
    classification_backend_provider: BackendProviderInput = DEFAULT_CELLPROFILER_BACKEND_SELECTION,
) -> tuple[np.ndarray, DataclassMeasurementColumnarRows]:
    """Classify objects from two measurements into four quadrants.

    Args:
        labels: Object regions assigned to one of four measurement quadrants.
        threshold1_method: Statistic or fixed-value policy for the first
            measurement split.
        threshold1_value: Explicit first split value when its policy uses a
            user-provided threshold.
        threshold2_method: Statistic or fixed-value policy for the second
            measurement split.
        threshold2_value: Explicit second split value when its policy uses a
            user-provided threshold.
        low_low_name: Name for objects below both measurement thresholds.
        low_high_name: Name for objects below the first and at or above the second
            threshold.
        high_low_name: Name for objects at or above the first and below the second
            threshold.
        high_high_name: Name for objects at or above both measurement thresholds.
    """
    labels = object_label_dense_array(labels, dtype=np.int32)
    image_array = np.asarray(image)
    if labels.ndim != 2:
        raise ValueError(
            "ClassifyObjects requires labels already projected to one 2-D plane, "
            f"got {labels.shape!r}."
        )
    if measurement1_values is None and (
        image_array.ndim != 2 or labels.shape != image_array.shape
    ):
        raise ValueError(
            "ClassifyObjects intensity image and projected labels must be 2-D and "
            "share a shape; got "
            f"image {image_array.shape!r} and labels {labels.shape!r}."
        )
    classified_labels, result = TwoMeasurementClassificationRequest(
        measurement1_values=measurement1_values,
        measurement2_values=measurement2_values,
        threshold1_method=threshold1_method,
        threshold1_value=threshold1_value,
        threshold2_method=threshold2_method,
        threshold2_value=threshold2_value,
        low_low_name=low_low_name,
        low_high_name=low_high_name,
        high_low_name=high_low_name,
        high_high_name=high_high_name,
    ).classify(
        image_array,
        labels,
        object_classification_backend(backend_provider=classification_backend_provider),
    )
    return (classified_labels, ClassificationResult.columnar(result))


@numpy(contract=Pure2DContract)
@special_inputs("labels")
def classify_objects_by_intensity_bins(
    image: np.ndarray,
    labels: ObjectLabelValue,
    num_bins: int = 3,
    use_percentiles: bool = True,
    classification_backend_provider: BackendProviderInput = DEFAULT_CELLPROFILER_BACKEND_SELECTION,
) -> tuple[np.ndarray, DataclassMeasurementColumnarRows]:
    """Classify objects by mean intensity into evenly distributed bins."""
    labels = object_label_dense_array(labels, dtype=np.int32)
    image_array = np.asarray(image)
    if labels.ndim != 2 or image_array.ndim != 2:
        raise ValueError(
            "ClassifyObjects requires image and labels already projected to one "
            f"2-D plane, got image {image_array.shape!r} and labels {labels.shape!r}."
        )
    if labels.shape != image_array.shape:
        raise ValueError(
            "ClassifyObjects image and projected labels must share a shape; got "
            f"image {image_array.shape!r} and labels {labels.shape!r}."
        )
    classified_labels, result = IntensityBinsClassificationRequest(
        num_bins=num_bins, use_percentiles=use_percentiles
    ).classify(
        image_array,
        labels,
        object_classification_backend(backend_provider=classification_backend_provider),
    )
    return (classified_labels, ClassificationResult.columnar(result))
