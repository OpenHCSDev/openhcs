from __future__ import annotations

from abc import ABC, abstractmethod
from dataclasses import dataclass
from enum import Enum
from typing import ClassVar

import numpy as np
from metaclass_registry import AutoRegisterMeta
from metaclass_registry.strategies import enum_member_with_payload

from openhcs.core.artifacts.kinds import ImageArtifactType
from openhcs.core.artifacts.relations import SourceStackLineageSourceRelation
from openhcs.core.artifacts.specs import ArtifactSpec
from openhcs.core.callable.callable_declarations import KeywordRuntimeParameter
from openhcs.core.measurements.object_label_measurement_values import ObjectLabelMeasurementValues
from openhcs.core.object_labels.runtime_object_labels import ObjectLabelValue
from openhcs.core.payload.runtime_plane_projection import RuntimeSliceInvariantValue
from openhcs.core.steps.function_runtime import RuntimeCallableArgument
from openhcs.interop.cellprofiler.cellprofiler_literals import CellProfilerLiteralEnumMixin
from openhcs.interop.cellprofiler.runtime.artifact_binding import RuntimeInputBindingRequest
from openhcs.interop.cellprofiler.runtime.object_input_policies import LabelsObjectInputPolicy
from openhcs.interop.cellprofiler.runtime.primary_image_input_policies import ObjectLabelDrivenPrimaryImageInputPolicy


@dataclass(frozen=True, slots=True)
class ClassifiedImageOutput:
    """One active classified-image output owned by a single rule group."""

    rule_index: int
    name: str


@dataclass(frozen=True)
class ClassifiedImageSourceRelation(SourceStackLineageSourceRelation):
    """Tie one classified image to its exact repeated classification rule."""

    relation_key: ClassVar[str] = "classify_objects_classified_image_source"
    target_artifact_type = ImageArtifactType

    rule_index: int

    def __post_init__(self) -> None:
        super().__post_init__()
        if self.rule_index < 0:
            raise ValueError("Classified image rule_index must be non-negative.")


class _ClassificationRuntimeInputParameter(KeywordRuntimeParameter):
    """One declaration-owned contribution to classification runtime inputs."""

    @classmethod
    def bind_runtime_inputs(
        cls, request: RuntimeInputBindingRequest, object_spec: ArtifactSpec,
        labels: ObjectLabelValue,
    ) -> dict[str, RuntimeCallableArgument]:
        if not cls.runtime_binding_active(request):
            return {}
        return cls.runtime_input_values(request, object_spec, labels)

    @classmethod
    def runtime_binding_active(cls, request: RuntimeInputBindingRequest) -> bool:
        return True

    @classmethod
    def _runtime_input_value_present(cls, request: RuntimeInputBindingRequest) -> bool:
        del request
        return True

    @classmethod
    @abstractmethod
    def _runtime_input_value(
        cls,
        request: RuntimeInputBindingRequest,
        object_spec: ArtifactSpec,
        labels: ObjectLabelValue,
    ) -> RuntimeCallableArgument:
        """Compute the bound argument value for this declaration."""

    @classmethod
    def runtime_input_values(
        cls, request: RuntimeInputBindingRequest, object_spec: ArtifactSpec,
        labels: ObjectLabelValue,
    ) -> dict[str, RuntimeCallableArgument]:
        """Bind this declaration's contribution, cooperatively where composed."""
        if not cls._runtime_input_value_present(request):
            return {}
        return {
            cls.require_parameter_name(): cls._runtime_input_value(
                request, object_spec, labels
            )
        }


class ClassifyObjectsMeasurementInputPolicy(
    ObjectLabelDrivenPrimaryImageInputPolicy,
    LabelsObjectInputPolicy,
):
    """Resolve ClassifyObjects label and measurement-vector inputs."""

    @classmethod
    def bind_runtime_inputs(
        cls,
        request: RuntimeInputBindingRequest,
    ) -> dict[str, RuntimeCallableArgument]:
        object_inputs = request.object_inputs
        object_spec = object_inputs[0]
        special_inputs = super().bind_runtime_inputs(request)
        if len(special_inputs) != 1:
            raise ValueError(
                f"{request.adapter.request.require_callable_contract().module_name} requires one special object-label "
                f"parameter, got {tuple(special_inputs)!r}."
            )
        labels_parameter, labels = next(iter(special_inputs.items()))
        measurement_labels = request.label_payload_for(object_spec)
        bound_values = {
            name: value
            for parameter_type in request.adapter.request.require_callable_contract().runtime_bound_parameter_types
            if issubclass(parameter_type, _ClassificationRuntimeInputParameter)
            for name, value in parameter_type.bind_runtime_inputs(
                request, object_spec, measurement_labels
            ).items()
        }
        return {labels_parameter: labels, **bound_values}


class ClassificationThresholdMethod(CellProfilerLiteralEnumMixin, Enum):
    """CellProfiler ClassifyObjects threshold selection mode."""

    def __new__(
        cls, absorbed_value: str, *cellprofiler_literals: str
    ) -> ClassificationThresholdMethod:
        return enum_member_with_payload(
            cls,
            absorbed_value,
            payload_attribute="cellprofiler_literals",
            payload=(absorbed_value, *cellprofiler_literals),
        )

    MEAN = ("mean", "Mean")
    MEDIAN = ("median", "Median")
    CUSTOM = ("custom", "Custom")


class ClassificationBinChoice(CellProfilerLiteralEnumMixin, Enum):
    """CellProfiler ClassifyObjects bin spacing mode."""

    def __new__(
        cls, absorbed_value: str, *cellprofiler_literals: str
    ) -> ClassificationBinChoice:
        return enum_member_with_payload(
            cls,
            absorbed_value,
            payload_attribute="cellprofiler_literals",
            payload=(absorbed_value, *cellprofiler_literals),
        )

    EVEN = ("even", "Evenly spaced bins")
    CUSTOM = ("custom", "Custom-defined bins")


@dataclass(frozen=True, slots=True)
class SingleMeasurementClassificationRule(RuntimeSliceInvariantValue):
    """One typed ClassifyObjects single-measurement policy."""

    measurement_feature: str
    bin_choice: ClassificationBinChoice = ClassificationBinChoice.EVEN
    bin_count: int = 3
    low_threshold: float = 0.0
    high_threshold: float = 1.0
    wants_low_bin: bool = False
    wants_high_bin: bool = False
    custom_thresholds: tuple[float, ...] = (0.0, 1.0)
    bin_names: tuple[str, ...] | None = None
    retained_image_name: str | None = None

    def __post_init__(self) -> None:
        if not self.custom_thresholds:
            raise ValueError(
                "SingleMeasurementClassificationRule requires at least one "
                "custom threshold."
            )
        if self.bin_names is not None and any(
            not name.strip() for name in self.bin_names
        ):
            raise ValueError(
                "SingleMeasurementClassificationRule bin names must not be blank."
            )

    @classmethod
    def coerce_optional_tuple(
        cls,
        raw: object,
    ) -> tuple[SingleMeasurementClassificationRule, ...] | None:
        """Validate optional serialized single-measurement classification rules."""
        if raw is None:
            return None
        if not isinstance(raw, tuple) or any(not isinstance(rule, cls) for rule in raw):
            raise TypeError(
                "ClassifyObjects classification_rules must be a tuple of "
                "SingleMeasurementClassificationRule values."
            )
        return raw

    def retained_image_rule_indices(self, rule_index: int) -> tuple[int, ...]:
        """Return ``(rule_index,)`` when this rule retains a classified image."""
        return () if self.retained_image_name is None else (rule_index,)


class ClassificationThresholdStrategy(ABC, metaclass=AutoRegisterMeta):
    """Threshold calculation strategy for ClassifyObjects measurement vectors."""

    __registry_key__ = "method"
    __skip_if_no_key__ = True
    method: ClassVar[ClassificationThresholdMethod | None] = None

    @classmethod
    def for_method(
        cls, method: ClassificationThresholdMethod
    ) -> ClassificationThresholdStrategy:
        return cls.__registry__[method]()

    def threshold(self, values: np.ndarray, custom_value: float) -> float:
        valid_values = values[~np.isnan(values)]
        if len(valid_values) == 0:
            return custom_value
        return self._threshold(valid_values, custom_value)

    @abstractmethod
    def _threshold(self, valid_values: np.ndarray, custom_value: float) -> float:
        """Return a threshold for finite measurement values."""


class MeanClassificationThresholdStrategy(ClassificationThresholdStrategy):
    """Mean-based ClassifyObjects threshold."""

    method = ClassificationThresholdMethod.MEAN

    def _threshold(self, valid_values: np.ndarray, custom_value: float) -> float:
        del custom_value
        return float(np.mean(valid_values))


class MedianClassificationThresholdStrategy(ClassificationThresholdStrategy):
    """Median-based ClassifyObjects threshold."""

    method = ClassificationThresholdMethod.MEDIAN

    def _threshold(self, valid_values: np.ndarray, custom_value: float) -> float:
        del custom_value
        return float(np.median(valid_values))


class CustomClassificationThresholdStrategy(ClassificationThresholdStrategy):
    """User-specified ClassifyObjects threshold."""

    method = ClassificationThresholdMethod.CUSTOM

    def _threshold(self, valid_values: np.ndarray, custom_value: float) -> float:
        del valid_values
        return custom_value


class _ClassificationResultFieldRole(str, Enum):
    """Routing roles carried by the classification producer row schema."""

    OBJECT_DOMAIN_SIZE = "object_domain_size"


@dataclass(frozen=True, slots=True)
class ClassificationMeasurementVector:
    """Measurement vector normalized to the current object-label domain."""

    values: np.ndarray

    @classmethod
    def from_value(cls, values: np.ndarray) -> ClassificationMeasurementVector:
        return cls(np.asarray(values, dtype=np.float64).reshape(-1))

    def aligned_to_labels(self, label_ids: np.ndarray) -> np.ndarray:
        """Return values ordered like the materially present object labels."""
        if label_ids.size == 0:
            return np.zeros(0, dtype=np.float64)
        if self.values.size == label_ids.size:
            return self.values.copy()
        max_label = int(label_ids[-1])
        if self.values.size >= max_label and max_label > label_ids.size:
            return ObjectLabelMeasurementValues.from_label_indexed_values(
                tuple((int(label_id) for label_id in label_ids)), self.values
            ).values
        aligned = np.full(label_ids.size, np.nan, dtype=np.float64)
        copied = min(self.values.size, aligned.size)
        if copied:
            aligned[:copied] = self.values[:copied]
        return aligned


def classification_threshold(
    values: np.ndarray, method: ClassificationThresholdMethod, custom_value: float
) -> float:
    """Return the threshold for one ClassifyObjects measurement vector."""
    return ClassificationThresholdStrategy.for_method(method).threshold(
        values, custom_value
    )
