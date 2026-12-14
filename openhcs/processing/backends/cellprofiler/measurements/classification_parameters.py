from __future__ import annotations

from abc import ABC, abstractmethod

import numpy as np
from arraypipe.artifacts.payload_kinds import ImageArtifactType
from arraypipe.steps.function_runtime import RuntimeCallableArgument

from openhcs.interop.cellprofiler.runtime.object_input_policies import OptionalArrayRuntimeParameter
from openhcs.interop.cellprofiler.runtime.object_measurement_vectors import CellProfilerObjectMeasurementVectorBinding
from openhcs.interop.cellprofiler.settings_binder import (
    MeasurementFeatureSettingBinding,
    SettingToKeywordBinding,
)
from openhcs.processing.backends.cellprofiler.measurements.classification_types import (
    ClassifiedImageSourceRelation,
    SingleMeasurementClassificationRule,
    _ClassificationRuntimeInputParameter,
)
import matplotlib
from matplotlib.cm import ScalarMappable


class _ClassifiedImageRuleIndicesRuntimeParameter(_ClassificationRuntimeInputParameter):
    """Runtime-bound classification rules ordered by declared image outputs."""

    parameter_name = "classified_image_rule_indices"
    annotation_type = tuple[int, ...]
    parameter_default = ()

    def _runtime_input_value(self) -> RuntimeCallableArgument:
        image_outputs = self.request.adapter.request.require_callable_contract().artifact_outputs.of_artifact_type(
            ImageArtifactType
        )
        indices: list[int] = []
        for output in image_outputs:
            relations = tuple(
                relation
                for relation in output.relations
                if isinstance(relation, ClassifiedImageSourceRelation)
            )
            if len(relations) != 1:
                raise ValueError(
                    "ClassifyObjects classified image outputs require one exact "
                    f"ClassifiedImageSourceRelation, got {relations!r} for "
                    f"{output.name!r}."
                )
            indices.append(relations[0].rule_index)
        return tuple(indices)


class _ClassificationMeasurementVectorRuntimeParameter(
    OptionalArrayRuntimeParameter,
    _ClassificationRuntimeInputParameter,
):
    """Bind a declared feature through the original object-vector authority."""

    @classmethod
    @abstractmethod
    def measurement_feature_binding(cls) -> MeasurementFeatureSettingBinding:
        """Return this vector's original authoring declaration."""

    def _runtime_input_value_present(self) -> bool:
        return (
            self.measurement_feature_binding().require_parameter_name()
            in self.request.kwargs
        )

    def _runtime_input_value(self) -> RuntimeCallableArgument:
        feature_name = self.measurement_feature_binding().require_parameter_name()
        return (
            CellProfilerObjectMeasurementVectorBinding.for_object(
                self.request,
                object_ref=self.object_spec,
                feature_name=self.request.require_string_kwarg(feature_name),
                labels=self.labels,
            )
            .vector()
            .runtime_value
        )


class _SingleClassifiedImageOutputRuntimeBinding(ABC):
    """Cooperatively restore one scalar output selector consumed at compile time."""

    @classmethod
    @abstractmethod
    def classified_image_output_binding(cls) -> SettingToKeywordBinding:
        """Return the original scalar image-output declaration."""

    def runtime_input_values(self) -> dict[str, RuntimeCallableArgument]:
        bound = super().runtime_input_values()
        binding = self.classified_image_output_binding()
        outputs = self.request.adapter.request.require_callable_contract().artifact_outputs.of_artifact_type(
            binding.require_artifact_type()
        )
        if len(outputs) > 1:
            raise ValueError(
                "Scalar classification requires at most one declared image output."
            )
        bound[binding.require_parameter_name()] = outputs[0].name if outputs else None
        return bound


class _ClassificationRuleValuesRuntimeParameter(_ClassificationRuntimeInputParameter):
    """Runtime-bound vectors for imported classification rules."""

    parameter_name = "measurement_values_by_rule"
    annotation_type = tuple[np.ndarray, ...]
    parameter_default = ()

    def rules_for_request(self):
        rules = self.request.kwargs.get("classification_rules", ())
        if not isinstance(rules, (tuple, list)):
            raise ValueError(
                f"{self.request.adapter.request.require_callable_contract().module_name} classification_rules must be an ordered tuple or list."
            )
        return rules

    def runtime_binding_active(self) -> bool:
        return bool(self.rules_for_request())

    def _runtime_input_value(self) -> RuntimeCallableArgument:
        return tuple(
            CellProfilerObjectMeasurementVectorBinding.for_object(
                self.request,
                object_ref=self.object_spec,
                feature_name=_classification_rule_measurement_feature(
                    rule,
                    self.request.adapter.request.require_callable_contract().module_name,
                ),
                labels=self.labels,
            ).vector().runtime_value
            for rule in self.rules_for_request()
        )


def _classification_rule_measurement_feature(
    rule: RuntimeCallableArgument, module_name: str
) -> str:
    if not isinstance(rule, SingleMeasurementClassificationRule):
        raise ValueError(
            f"{module_name} classification rule must be a "
            "SingleMeasurementClassificationRule."
        )
    if not rule.measurement_feature.strip():
        raise ValueError(
            f"{module_name} classification rule requires a measurement feature."
        )
    return rule.measurement_feature


def classification_rgb_image(classified_labels: np.ndarray) -> np.ndarray:
    """Render CP's zero-background classified-label colormap image."""


    labels = np.asarray(classified_labels, dtype=np.int32)
    bin_count = int(labels.max()) if labels.size else 0
    if bin_count <= 0:
        return np.zeros((*labels.shape, 3), dtype=float)
    scalar_mappable = ScalarMappable(cmap=matplotlib.colormaps["viridis"])
    colors = scalar_mappable.to_rgba(np.arange(bin_count) + 1)[:, :3]
    color_table = np.vstack((np.zeros((1, 3), dtype=colors.dtype), colors))
    return color_table[labels]
