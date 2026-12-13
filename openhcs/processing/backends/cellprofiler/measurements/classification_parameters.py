from __future__ import annotations

from abc import ABC, abstractmethod

import numpy as np
from arraypipe.artifacts.payload_kinds import ImageArtifactType
from arraypipe.artifacts.specs import ArtifactSpec
from arraypipe.object_labels.runtime_object_labels import ObjectLabelValue
from arraypipe.steps.function_runtime import RuntimeCallableArgument

from openhcs.interop.cellprofiler.runtime.artifact_binding import RuntimeInputBindingRequest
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


class _ClassifiedImageRuleIndicesRuntimeParameter(_ClassificationRuntimeInputParameter):
    """Runtime-bound classification rules ordered by declared image outputs."""

    parameter_name = "classified_image_rule_indices"
    annotation_type = tuple[int, ...]
    parameter_default = ()

    @classmethod
    def _runtime_input_value(
        cls, request: RuntimeInputBindingRequest, object_spec: ArtifactSpec,
        labels: ObjectLabelValue,
    ) -> RuntimeCallableArgument:
        del object_spec, labels
        image_outputs = request.adapter.request.require_callable_contract().artifact_outputs.of_artifact_type(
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

    @classmethod
    def _runtime_input_value_present(cls, request: RuntimeInputBindingRequest) -> bool:
        return cls.measurement_feature_binding().require_parameter_name() in request.kwargs

    @classmethod
    def _runtime_input_value(
        cls,
        request: RuntimeInputBindingRequest,
        object_spec: ArtifactSpec,
        labels: ObjectLabelValue,
    ) -> RuntimeCallableArgument:
        feature_name = cls.measurement_feature_binding().require_parameter_name()
        return (
            CellProfilerObjectMeasurementVectorBinding.for_object(
                request,
                object_ref=object_spec,
                feature_name=request.require_string_kwarg(feature_name),
                labels=labels,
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

    @classmethod
    def runtime_input_values(
        cls,
        request: RuntimeInputBindingRequest,
        object_spec: ArtifactSpec,
        labels: ObjectLabelValue,
    ) -> dict[str, RuntimeCallableArgument]:
        bound = super().runtime_input_values(request, object_spec, labels)
        binding = cls.classified_image_output_binding()
        outputs = request.adapter.request.require_callable_contract().artifact_outputs.of_artifact_type(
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

    @classmethod
    def rules_for_request(cls, request: RuntimeInputBindingRequest):
        rules = request.kwargs.get("classification_rules", ())
        if not isinstance(rules, (tuple, list)):
            raise ValueError(
                f"{request.adapter.request.require_callable_contract().module_name} classification_rules must be an ordered tuple or list."
            )
        return rules

    @classmethod
    def runtime_binding_active(cls, request: RuntimeInputBindingRequest) -> bool:
        return bool(cls.rules_for_request(request))

    @classmethod
    def _runtime_input_value(
        cls, request: RuntimeInputBindingRequest, object_spec: ArtifactSpec,
        labels: ObjectLabelValue,
    ) -> RuntimeCallableArgument:
        return tuple(
            CellProfilerObjectMeasurementVectorBinding.for_object(
                request,
                object_ref=object_spec,
                feature_name=_classification_rule_measurement_feature(
                    rule, request.adapter.request.require_callable_contract().module_name
                ),
                labels=labels,
            ).vector().runtime_value
            for rule in cls.rules_for_request(request)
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

    import matplotlib
    from matplotlib.cm import ScalarMappable

    labels = np.asarray(classified_labels, dtype=np.int32)
    bin_count = int(labels.max()) if labels.size else 0
    if bin_count <= 0:
        return np.zeros((*labels.shape, 3), dtype=float)
    scalar_mappable = ScalarMappable(cmap=matplotlib.colormaps["viridis"])
    colors = scalar_mappable.to_rgba(np.arange(bin_count) + 1)[:, :3]
    color_table = np.vstack((np.zeros((1, 3), dtype=colors.dtype), colors))
    return color_table[labels]
