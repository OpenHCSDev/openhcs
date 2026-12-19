"""Classification backends for CellProfiler-compatible object measurements."""

from __future__ import annotations

import json
from abc import ABC, abstractmethod
from collections.abc import Callable, Mapping, Sequence
from dataclasses import asdict, dataclass, replace
from enum import Enum
from typing import Annotated, ClassVar

from arraypipe.array_artifacts.payload_kinds import (
    ImageArtifactType,
    ObjectLabelsArtifactType,
)
from arraypipe.artifacts.relations import SourceStackLineageSourceRelation
from arraypipe.artifacts.specs import ArtifactSpecCollection
from arraypipe.array_callable.callable_contract import CallableContract
from arraypipe.array_callable.function_pattern_syntax import NormalizedFunctionItem
from arraypipe.dataset_sources.source_bindings_config import StepSourceBindingsConfig
from arraypipe.measurements.measurement_row_materialization import (
    DataclassMeasurementColumnarRows,
)
from arraypipe.measurements.measurement_sparse_columnar_rows import (
    MeasurementSparseColumnarRows,
)
from arraypipe.measurements.runtime_measurements import MeasurementRowAxisField
from arraypipe.util.field_spec import FieldSpec
from arraypipe.array_steps.function_runtime import (
    RuntimeCallableArgument,
    RuntimeCallableKwargs,
)

from openhcs.core.boundary_coercion import coerce_numeric_float, coerce_numeric_int
from openhcs.interop.cellprofiler.cellprofiler_literals import (
    CellProfilerLiteralEnumMixin,
)
from openhcs.interop.cellprofiler.module_artifact_declarations import (
    ObjectArtifactInputModule,
    ObjectMeasurementArtifactOutputModule,
)
from openhcs.interop.cellprofiler.module_measurement_features import (
    FormattingMeasurementFeatureTemplate,
)
from openhcs.interop.cellprofiler.module_prior_measurement_declarations import (
    PriorMeasurementArtifactInputModule,
)
from openhcs.interop.cellprofiler.parser_models import ModuleBlock, ModuleSetting
from openhcs.interop.cellprofiler.runtime.artifact_binding import (
    RuntimeInputBindingRequest,
)
from openhcs.interop.cellprofiler.runtime.measurement_record_mixins import (
    NoObjectNameMeasurementRecordMixin,
)
from openhcs.interop.cellprofiler.runtime.measurement_rows import (
    ModuleOwnedResultMeasurementRows,
)
from openhcs.interop.cellprofiler.runtime.object_input_policies import (
    LabelsObjectInputPolicy,
)
from openhcs.interop.cellprofiler.runtime.primary_image_input_policies import (
    ObjectLabelDrivenPrimaryImageInputPolicy,
)
from openhcs.interop.cellprofiler.setting_names import (
    SettingNameFamily,
    block_setting_value,
    normalized_symbol_name,
    repeating_setting_blocks,
    setting_name_matches,
    setting_values,
)
from openhcs.interop.cellprofiler.settings_binder import (
    MeasurementFeatureSettingBinding,
    SettingToKeywordBinding,
    SettingsBinder,
    cellprofiler_setting_literal,
    coerce_cellprofiler_enum,
    parse_cellprofiler_bool,
)
from openhcs.processing.backends.cellprofiler.measurements.classification_parameters import (
    _ClassificationMeasurementVectorRuntimeParameter,
    _ClassificationRuleValuesRuntimeParameter,
)
from openhcs.processing.backends.cellprofiler.measurements.classification_types import (
    ClassificationBinChoice,
    ClassificationThresholdMethod,
    ClassifiedImageOutput,
    ClassifiedImageSourceRelation,
    SingleMeasurementClassificationRule,
    _ClassificationResultFieldRole,
    _ClassificationRuntimeInputParameter,
)


class _ClassificationModeRuntimeParameter(ABC):
    """Declare the parsed measurement-count mode independently of binding."""

    @classmethod
    @abstractmethod
    def classification_method(cls) -> ClassificationMethod:
        """Return the existing parsed-mode member owned by this declaration."""


class _ClassificationMeasurementValuesRuntimeParameter(
    _ClassificationMeasurementVectorRuntimeParameter,
    _ClassificationModeRuntimeParameter,
):
    """A single-measurement vector AND its scalar retained-image selector."""

    parameter_name = "measurement_values"

    @classmethod
    def classification_method(cls) -> ClassificationMethod:
        return ClassificationMethod.SINGLE_MEASUREMENT

    def runtime_binding_active(self) -> bool:
        return not _ClassificationRuleValuesRuntimeParameter(
            self.request, self.object_spec, self.labels
        ).runtime_binding_active()

    @classmethod
    def measurement_feature_binding(cls) -> MeasurementFeatureSettingBinding:
        return ClassifyObjectsSingleMeasurementModule.single_measurement_feature_binding

    @classmethod
    def classified_image_output_binding(cls) -> SettingToKeywordBinding:
        return ClassifyObjectsSingleMeasurementModule.output_image_binding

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


class ClassificationMethodClassificationModeRuntimeParameter(
    _ClassificationModeRuntimeParameter
):
    """Shared classification_method override beneath _ClassificationModeRuntimeParameter."""

    @classmethod
    def classification_method(cls) -> ClassificationMethod:
        return ClassificationMethod.TWO_MEASUREMENTS


class _ClassificationMeasurement1ValuesRuntimeParameter(
    _ClassificationMeasurementVectorRuntimeParameter,
    ClassificationMethodClassificationModeRuntimeParameter,
):
    """Runtime-bound first vector for two-measurement classification."""

    parameter_name = "measurement1_values"

    @classmethod
    def measurement_feature_binding(cls) -> MeasurementFeatureSettingBinding:
        return ClassifyObjectsSingleMeasurementModule.first_measurement_feature_binding


class _ClassificationMeasurement2ValuesRuntimeParameter(
    _ClassificationMeasurementVectorRuntimeParameter,
    ClassificationMethodClassificationModeRuntimeParameter,
):
    """Runtime-bound second vector for two-measurement classification."""

    parameter_name = "measurement2_values"

    @classmethod
    def measurement_feature_binding(cls) -> MeasurementFeatureSettingBinding:
        return ClassifyObjectsSingleMeasurementModule.second_measurement_feature_binding


class ClassifyObjectsSingleMeasurementModule(
    NoObjectNameMeasurementRecordMixin,
    ObjectLabelDrivenPrimaryImageInputPolicy,
    LabelsObjectInputPolicy,
    ObjectArtifactInputModule,
    PriorMeasurementArtifactInputModule,
    ObjectMeasurementArtifactOutputModule,
):
    module_name = "ClassifyObjectsSingleMeasurement"
    function_name = "classify_objects_single_measurement"
    function_variants = ("classify_objects_two_measurements",)
    aliases = ("ClassifyObjects", "ClassifyObjectsTwoMeasurements")
    confidence = 0.0
    measurement_category_prefixes = (("classify",),)
    ignored_settings = ("Hidden",)
    classification_decision_count_setting = SettingNameFamily(
        "Make each classification decision on how many measurements?"
    )
    input_objects_setting: ClassVar[SettingNameFamily] = SettingNameFamily(
        "Select the object to be classified",
        aliases=("Select the object name",),
    )
    input_objects_binding = SettingToKeywordBinding.input(
        input_objects_setting, ObjectLabelsArtifactType, runtime_parameter_name="labels"
    )
    single_measurement_feature_setting = SettingNameFamily(
        "Select the measurement to classify by"
    )
    single_measurement_feature_binding = MeasurementFeatureSettingBinding(
        single_measurement_feature_setting,
        "measurement_feature",
    )
    first_measurement_feature_setting = SettingNameFamily(
        "Select the first measurement"
    )
    first_measurement_feature_binding = MeasurementFeatureSettingBinding(
        first_measurement_feature_setting,
        "measurement1_feature",
    )
    second_measurement_feature_setting = SettingNameFamily(
        "Select the second measurement"
    )
    second_measurement_feature_binding = MeasurementFeatureSettingBinding(
        second_measurement_feature_setting,
        "measurement2_feature",
    )
    bin_spacing_setting = SettingNameFamily("Select bin spacing")
    bin_count_setting = SettingNameFamily("Number of bins")
    low_threshold_setting = SettingNameFamily("Lower threshold")
    high_threshold_setting = SettingNameFamily("Upper threshold")
    wants_low_bin_setting = SettingNameFamily(
        "Use a bin for objects below the threshold?"
    )
    wants_high_bin_setting = SettingNameFamily(
        "Use a bin for objects above the threshold?"
    )
    custom_thresholds_setting = SettingNameFamily(
        "Enter the custom thresholds separating the values between bins"
    )
    bin_names_setting = SettingNameFamily("Enter the bin names separated by commas")
    give_bin_names_setting = SettingNameFamily(
        "Give each bin a name?",
        aliases=("Use custom names for the bins?",),
    )
    threshold_method_setting = SettingNameFamily("Method to select the cutoff")
    threshold_value_setting = SettingNameFamily("Enter the cutoff value")
    low_low_bin_name_setting = SettingNameFamily("Enter the low-low bin name")
    low_high_bin_name_setting = SettingNameFamily("Enter the low-high bin name")
    high_low_bin_name_setting = SettingNameFamily("Enter the high-low bin name")
    high_high_bin_name_setting = SettingNameFamily("Enter the high-high bin name")
    retain_image_setting = SettingNameFamily(
        "Retain an image of the classified objects?"
    )
    output_image_setting = SettingNameFamily(
        "Name the output image",
        aliases=("Enter the image name",),
    )
    output_image_binding = SettingToKeywordBinding.output(
        output_image_setting,
        ImageArtifactType,
        "retained_image_name",
        repeated=True,
    )
    setting_bindings: ClassVar[tuple[SettingToKeywordBinding, ...]] = (
        input_objects_binding,
        single_measurement_feature_binding,
        first_measurement_feature_binding,
        second_measurement_feature_binding,
        output_image_binding,
    )
    classification_decision_default = "Single measurement"
    measurement_feature_default = ""
    bin_spacing_default = "Evenly spaced bins"

    bin_count_default = "3"
    low_threshold_default = "0.0"
    high_threshold_default = "1.0"
    wants_low_bin_default = "No"
    wants_high_bin_default = "No"
    custom_thresholds_default = "0,1"
    bin_names_default = ""
    threshold_method_default = "Mean"
    threshold_value_default = "0.5"
    low_low_bin_name_default = "low_low"
    low_high_bin_name_default = "low_high"
    high_low_bin_name_default = "high_low"
    high_high_bin_name_default = "high_high"

    class MeasurementFeatureTemplate(FormattingMeasurementFeatureTemplate):
        """Templated CellProfiler ClassifyObjects measurement features."""

        OBJECTS_PER_BIN = ("Classify_{bin_name}_NumObjectsPerBin", int)
        PERCENT_PER_BIN = ("Classify_{bin_name}_PctObjectsPerBin", float)
        OBJECT_CLASS = ("Classify_{bin_name}", int)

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
            for name, value in parameter_type(
                request, object_spec, measurement_labels
            )
            .bind_runtime_inputs()
            .items()
        }
        return {labels_parameter: labels, **bound_values}

    @classmethod
    def indexed_setting_value(
        cls,
        module: ModuleBlock,
        setting_name: str | SettingNameFamily,
        *,
        default: str,
        value_index: int = 0,
    ) -> str:
        values = setting_values(module, setting_name)
        if not values:
            return default
        if value_index < len(values):
            return values[value_index]
        return values[-1]

    @classmethod
    def _block_with_scalar_classification_output(
        cls,
        block: ModuleBlock,
        *,
        retained_image_name: str | None = None,
    ) -> ModuleBlock:
        records = tuple(
            record
            for record in block.iter_settings()
            if not setting_name_matches(record.name, "Hidden")
            and not setting_name_matches(record.name, cls.retain_image_setting)
            and not setting_name_matches(record.name, cls.output_image_setting)
        )
        tail = [
            ModuleSetting("Hidden", "1"),
            ModuleSetting(
                cls.retain_image_setting.canonical,
                "Yes" if retained_image_name is not None else "No",
            ),
        ]
        if retained_image_name is not None:
            tail.append(
                ModuleSetting(cls.output_image_setting.canonical, retained_image_name)
            )
        return replace(block, setting_records=[*records, *tail])

    @classmethod
    def _single_group_setting_name(cls, name: str) -> bool:
        return any(
            setting_name_matches(name, setting)
            for setting in (
                cls.single_measurement_feature_setting,
                cls.bin_spacing_setting,
                cls.bin_count_setting,
                cls.low_threshold_setting,
                cls.high_threshold_setting,
                cls.wants_low_bin_setting,
                cls.wants_high_bin_setting,
                cls.custom_thresholds_setting,
                cls.give_bin_names_setting,
                cls.bin_names_setting,
                cls.retain_image_setting,
                cls.output_image_setting,
            )
        )

    @classmethod
    def _single_rule_setting_records(
        cls,
        rule: SingleMeasurementClassificationRule,
    ) -> tuple[ModuleSetting, ...]:
        literal_fields = (
            (cls.bin_count_setting, rule.bin_count),
            (cls.low_threshold_setting, rule.low_threshold),
            (cls.wants_low_bin_setting, rule.wants_low_bin),
            (cls.high_threshold_setting, rule.high_threshold),
            (cls.wants_high_bin_setting, rule.wants_high_bin),
        )
        bin_names = rule.bin_names
        retained_image_name = rule.retained_image_name
        records: list[ModuleSetting] = [
            ModuleSetting(
                cls.single_measurement_feature_setting.canonical,
                rule.measurement_feature,
            ),
            ModuleSetting(
                cls.bin_spacing_setting.canonical,
                (
                    "Custom-defined bins"
                    if rule.bin_choice is ClassificationBinChoice.CUSTOM
                    else "Evenly spaced bins"
                ),
            ),
            *(
                ModuleSetting(setting.canonical, cellprofiler_setting_literal(value))
                for setting, value in literal_fields
            ),
            ModuleSetting(
                cls.custom_thresholds_setting.canonical,
                ",".join(
                    cellprofiler_setting_literal(value)
                    for value in rule.custom_thresholds
                ),
            ),
            ModuleSetting(
                cls.give_bin_names_setting.canonical,
                "Yes" if bin_names else "No",
            ),
            ModuleSetting(
                cls.bin_names_setting.canonical,
                "" if bin_names is None else ",".join(bin_names),
            ),
            ModuleSetting(
                cls.retain_image_setting.canonical,
                "Yes" if retained_image_name is not None else "No",
            ),
        ]
        if retained_image_name is not None:
            records.append(
                ModuleSetting(
                    cls.output_image_setting.canonical,
                    retained_image_name,
                )
            )
        return tuple(records)

    @staticmethod
    def _canonical_setting_name(setting_name: str | SettingNameFamily) -> str:
        if isinstance(setting_name, SettingNameFamily):
            return setting_name.canonical
        return setting_name

    @classmethod
    def _typed_setting_value(
        cls,
        module: ModuleBlock,
        binder: SettingsBinder,
        setting_name: str | SettingNameFamily,
        *,
        default: str,
        value_index: int = 0,
    ) -> object:
        return binder.parse_value(
            cls._canonical_setting_name(setting_name),
            cls.indexed_setting_value(
                module, setting_name, default=default, value_index=value_index
            ),
        )

    @classmethod
    def _required_indexed_setting_value(
        cls,
        module: ModuleBlock,
        setting_name: str | SettingNameFamily,
        *,
        default: str,
        value_index: int = 0,
    ) -> str:
        value = cls.indexed_setting_value(
            module, setting_name, default=default, value_index=value_index
        ).strip()
        if not value:
            raise ValueError(f"ClassifyObjects requires setting {setting_name!r}.")
        return value

    @staticmethod
    def _bin_choice(value: str) -> ClassificationBinChoice:
        return coerce_cellprofiler_enum(ClassificationBinChoice, value)

    @staticmethod
    def _threshold_method(value: str) -> ClassificationThresholdMethod:
        return coerce_cellprofiler_enum(ClassificationThresholdMethod, value)

    @classmethod
    def _single_measurement_kwargs(
        cls, module: ModuleBlock, binder: SettingsBinder
    ) -> Mapping[str, object]:
        measurement_features = setting_values(
            module, cls.single_measurement_feature_setting
        )
        if len(measurement_features) > 1:
            return {
                "classification_rules": tuple(
                    (
                        cls._single_measurement_rule(module, binder, index)
                        for index in range(len(measurement_features))
                    )
                )
            }
        return asdict(cls._single_measurement_rule(module, binder, 0))

    @classmethod
    def _single_measurement_rule(
        cls, module: ModuleBlock, binder: SettingsBinder, value_index: int
    ) -> SingleMeasurementClassificationRule:
        def raw(setting: SettingNameFamily, default: str) -> str:
            return cls.indexed_setting_value(
                module, setting, default=default, value_index=value_index
            )

        def typed(setting: SettingNameFamily, default: str) -> object:
            return cls._typed_setting_value(
                module, binder, setting, default=default, value_index=value_index
            )

        bin_names = raw(cls.bin_names_setting, cls.bin_names_default)
        give_bin_names = bool(
            typed(cls.give_bin_names_setting, "Yes" if bin_names else "No")
        )
        custom_thresholds = tuple(
            float(value.strip())
            for value in raw(
                cls.custom_thresholds_setting, cls.custom_thresholds_default
            ).split(",")
            if value.strip()
        )
        parsed_bin_names = (
            tuple(name.strip() for name in bin_names.split(",") if name.strip())
            if give_bin_names and bin_names
            else None
        )
        return SingleMeasurementClassificationRule(
            measurement_feature=cls._required_indexed_setting_value(
                module,
                cls.single_measurement_feature_setting,
                default=cls.measurement_feature_default,
                value_index=value_index,
            ),
            bin_choice=cls._bin_choice(
                raw(cls.bin_spacing_setting, cls.bin_spacing_default)
            ),
            bin_count=int(str(typed(cls.bin_count_setting, cls.bin_count_default))),
            low_threshold=float(str(typed(cls.low_threshold_setting, cls.low_threshold_default))),
            high_threshold=float(str(typed(cls.high_threshold_setting, cls.high_threshold_default))),
            wants_low_bin=bool(typed(cls.wants_low_bin_setting, cls.wants_low_bin_default)),
            wants_high_bin=bool(typed(cls.wants_high_bin_setting, cls.wants_high_bin_default)),
            custom_thresholds=custom_thresholds,
            bin_names=parsed_bin_names,
            retained_image_name=cls._single_measurement_retained_image_name(
                module,
                value_index,
            ),
        )

    @classmethod
    def _single_measurement_retained_image_name(
        cls,
        module: ModuleBlock,
        value_index: int,
    ) -> str | None:
        retain_values = setting_values(module, cls.retain_image_setting)
        output_names = setting_values(module, cls.output_image_setting)
        if value_index >= len(retain_values):
            return None
        if not parse_cellprofiler_bool(retain_values[value_index]):
            return None
        if value_index >= len(output_names):
            raise ValueError(
                "ClassifyObjects retained classification group "
                f"{value_index + 1} has no output image name."
            )
        output_name = normalized_symbol_name(output_names[value_index])
        if output_name is None:
            raise ValueError(
                "ClassifyObjects retained classification group "
                f"{value_index + 1} has a blank output image name."
            )
        return output_name

    @classmethod
    def _two_measurement_kwargs(
        cls, module: ModuleBlock, binder: SettingsBinder
    ) -> Mapping[str, object]:
        bin_name_specs = (
            ("low_low_name", cls.low_low_bin_name_setting, cls.low_low_bin_name_default),
            ("low_high_name", cls.low_high_bin_name_setting, cls.low_high_bin_name_default),
            ("high_low_name", cls.high_low_bin_name_setting, cls.high_low_bin_name_default),
            ("high_high_name", cls.high_high_bin_name_setting, cls.high_high_bin_name_default),
        )
        return {
            "measurement1_feature": cls._required_indexed_setting_value(
                module,
                cls.first_measurement_feature_setting,
                default=cls.measurement_feature_default,
            ),
            "measurement2_feature": cls._required_indexed_setting_value(
                module,
                cls.second_measurement_feature_setting,
                default=cls.measurement_feature_default,
            ),
            "threshold1_method": cls._threshold_method(
                cls.indexed_setting_value(
                    module,
                    cls.threshold_method_setting,
                    default=cls.threshold_method_default,
                )
            ),
            "threshold1_value": cls._typed_setting_value(
                module,
                binder,
                cls.threshold_value_setting,
                default=cls.threshold_value_default,
            ),
            "threshold2_method": cls._threshold_method(
                cls.indexed_setting_value(
                    module,
                    cls.threshold_method_setting,
                    default=cls.threshold_method_default,
                    value_index=-1,
                )
            ),
            "threshold2_value": cls._typed_setting_value(
                module,
                binder,
                cls.threshold_value_setting,
                default=cls.threshold_value_default,
                value_index=-1,
            ),
            **{
                key: cls.indexed_setting_value(module, setting, default=default)
                for key, setting, default in bin_name_specs
            },
        }

    @classmethod
    def _single_measurement_classified_image_outputs(
        cls, module: ModuleBlock
    ) -> tuple[ClassifiedImageOutput, ...]:
        records = module.iter_settings()
        if records:
            blocks = repeating_setting_blocks(
                records,
                start_name=cls.single_measurement_feature_setting,
            )
            hidden_counts = setting_values(module, "Hidden")
            if hidden_counts:
                declared_count = int(float(hidden_counts[0]))
                if len(blocks) != declared_count:
                    raise ValueError(
                        "ClassifyObjects repeated classification settings do not "
                        f"match their declared count: {len(blocks)} != "
                        f"{declared_count}."
                    )
            return tuple(
                output
                for rule_index, block in enumerate(blocks)
                if (
                    output := cls._classified_image_output_from_block(
                        block,
                        rule_index=rule_index,
                    )
                )
                is not None
            )
        measurement_features = setting_values(
            module,
            cls.single_measurement_feature_setting,
        )
        return tuple(
            ClassifiedImageOutput(rule_index, output_name)
            for rule_index in range(len(measurement_features))
            if (
                output_name := cls._single_measurement_retained_image_name(
                    module,
                    rule_index,
                )
            )
            is not None
        )

    @classmethod
    def _classified_image_output_from_block(
        cls,
        block: Sequence[ModuleSetting],
        *,
        rule_index: int,
    ) -> ClassifiedImageOutput | None:
        retain_literal = block_setting_value(block, cls.retain_image_setting)
        if not retain_literal or not parse_cellprofiler_bool(retain_literal):
            return None
        output_name = normalized_symbol_name(
            block_setting_value(block, cls.output_image_setting)
        )
        if output_name is None:
            raise ValueError(
                "ClassifyObjects retained classification group "
                f"{rule_index + 1} has no output image name."
            )
        return ClassifiedImageOutput(rule_index, output_name)

    @classmethod
    def _two_measurement_classified_image_outputs(
        cls,
        module: ModuleBlock,
    ) -> tuple[ClassifiedImageOutput, ...]:
        records = module.iter_settings()
        if records:
            blocks = repeating_setting_blocks(
                records,
                start_name="Select the object name",
            )
            if not blocks:
                return ()
            output = cls._classified_image_output_from_block(
                blocks[0],
                rule_index=0,
            )
            return () if output is None else (output,)
        retain_values = setting_values(module, cls.retain_image_setting)
        output_values = setting_values(module, cls.output_image_setting)
        if not retain_values or not parse_cellprofiler_bool(retain_values[-1]):
            return ()
        output_name = normalized_symbol_name(output_values[-1] if output_values else "")
        if output_name is None:
            raise ValueError(
                "ClassifyObjects two-measurement retained image has no output name."
            )
        return (ClassifiedImageOutput(0, output_name),)

    @dataclass(frozen=True, slots=True)
    class MeasurementRows(ModuleOwnedResultMeasurementRows):
        """Project absorbed ClassifyObjects results into CP measurement rows."""

        object_name: str | None

        @classmethod
        def for_request(cls, module_type, request):
            return cls(
                request.output_value,
                module_type=module_type,
                object_name=module_type.runtime_object_measurement_row_policy().table_object_owner(
                    request.callable_contract.artifact_inputs.specs
                ),
            )

        def rows(self) -> MeasurementSparseColumnarRows:
            rows: list[dict[str, object]] = []
            slice_field = self.producer_field_annotated_by(
                ClassificationResult,
                MeasurementRowAxisField.SLICE_INDEX,
            )
            total_objects_field = self.producer_field_annotated_by(
                ClassificationResult,
                _ClassificationResultFieldRole.OBJECT_DOMAIN_SIZE,
            )
            feature_fields = {
                template: field_spec
                for field_spec, template in self.producer_fields_annotated_with(
                    ClassificationResult,
                    FormattingMeasurementFeatureTemplate,
                )
            }
            feature_template = self.feature_template_type
            declared_templates = frozenset(feature_template)
            if frozenset(feature_fields) != declared_templates:
                raise TypeError(
                    "ClassificationResult feature annotations must exactly match "
                    f"{feature_template.__name__}: got {tuple(feature_fields)!r}."
                )
            bin_counts_field = feature_fields[feature_template.OBJECTS_PER_BIN]
            bin_percentages_field = feature_fields[feature_template.PERCENT_PER_BIN]
            object_classes_field = feature_fields[feature_template.OBJECT_CLASS]
            fields: list[FieldSpec] = [
                slice_field,
                FieldSpec(
                    MeasurementRowAxisField.OBJECT_NAME.value,
                    str,
                    required=False,
                ),
                FieldSpec(
                    MeasurementRowAxisField.OBJECT_LABEL.value,
                    int,
                    required=False,
                ),
            ]
            for result in self.results.iter_row_mappings():
                bin_counts = self.json_object_mapping(result[bin_counts_field.name])
                bin_percentages = self.json_object_mapping(
                    result[bin_percentages_field.name]
                )
                object_classes = self.json_object_mapping(
                    result[object_classes_field.name]
                )
                slice_index = coerce_numeric_int(result[slice_field.name], slice_field.name)
                total_objects = coerce_numeric_int(result[total_objects_field.name], total_objects_field.name)
                bin_names = tuple(str(name) for name in bin_counts)
                summary_row: dict[str, object] = {
                    slice_field.name: slice_index,
                }
                for bin_name, count in bin_counts.items():
                    count_feature = feature_template.OBJECTS_PER_BIN.feature_name(
                        bin_name=str(bin_name)
                    )
                    percent_feature = feature_template.PERCENT_PER_BIN.feature_name(
                        bin_name=str(bin_name)
                    )
                    summary_row[count_feature] = coerce_numeric_int(count, count_feature)
                    summary_row[percent_feature] = coerce_numeric_float(bin_percentages[bin_name], percent_feature)
                    fields.extend(
                        (
                            feature_template.OBJECTS_PER_BIN.field_spec(count_feature),
                            feature_template.PERCENT_PER_BIN.field_spec(
                                percent_feature
                            ),
                        )
                    )
                rows.append(summary_row)
                rows.extend(
                    self.object_class_rows(
                        object_classes=object_classes,
                        bin_names=bin_names,
                        slice_index=slice_index,
                        total_objects=total_objects,
                    )
                )
                fields.extend(
                    feature_template.OBJECT_CLASS.field_spec(
                        feature_template.OBJECT_CLASS.feature_name(bin_name=bin_name)
                    )
                    for bin_name in bin_names
                )
            return MeasurementSparseColumnarRows.from_rows(
                rows,
                fields=FieldSpec.merge_exact(
                    (fields,),
                    context="ClassifyObjects fields",
                ),
            )

        def object_class_rows(
            self,
            *,
            object_classes: Mapping[str, object],
            bin_names: tuple[str, ...],
            slice_index: int,
            total_objects: int,
        ) -> list[dict[str, object]]:
            if self.object_name is None:
                return []
            feature_template = self.feature_template_type
            class_labels = tuple(sorted(int(label) for label in object_classes))
            dense_labels = tuple(range(1, total_objects + 1))
            object_labels = tuple(dict.fromkeys((*dense_labels, *class_labels)))
            return [
                {
                    MeasurementRowAxisField.OBJECT_NAME.value: self.object_name,
                    MeasurementRowAxisField.OBJECT_LABEL.value: object_label,
                    MeasurementRowAxisField.SLICE_INDEX.value: slice_index,
                    **{
                        feature_template.OBJECT_CLASS.feature_name(
                            bin_name=bin_name
                        ): int(
                            str(object_label) in object_classes
                            and object_classes[str(object_label)] == bin_name
                        )
                        for bin_name in bin_names
                    },
                }
                for object_label in object_labels
            ]

    @classmethod
    def _classification_method(
        cls,
        module: ModuleBlock,
    ) -> ClassificationMethod:
        return coerce_cellprofiler_enum(
            ClassificationMethod,
            cls.indexed_setting_value(
                module,
                cls.classification_decision_count_setting,
                default=cls.classification_decision_default,
            ),
        )

    @classmethod
    def _classification_kwargs(
        cls, module: ModuleBlock, binder: SettingsBinder
    ) -> Mapping[str, object]:
        return cls._classification_method(module).bind_settings(cls, module, binder)

    @classmethod
    def bind_settings(cls, module, *, binder):
        """Bind scalar identities and the module's conditional classification rows."""

        bound = cls._bind_declared_settings(module, binder=binder)
        settings_kwargs = cls._classification_kwargs(module, binder)
        bound_kwargs = dict(bound.kwargs)
        if "classification_rules" in settings_kwargs:
            bound_kwargs.pop(
                cls.single_measurement_feature_binding.require_parameter_name(),
                None,
            )
        bound = bound.with_replaced_kwargs({**bound_kwargs, **settings_kwargs})
        bound = bound.with_consumed_settings(
            cls.classification_decision_count_setting,
            cls.single_measurement_feature_setting,
            cls.first_measurement_feature_setting,
            cls.second_measurement_feature_setting,
            cls.bin_spacing_setting,
            cls.bin_count_setting,
            cls.low_threshold_setting,
            cls.high_threshold_setting,
            cls.wants_low_bin_setting,
            cls.wants_high_bin_setting,
            cls.custom_thresholds_setting,
            cls.bin_names_setting,
            cls.give_bin_names_setting,
            cls.threshold_method_setting,
            cls.threshold_value_setting,
            cls.low_low_bin_name_setting,
            cls.low_high_bin_name_setting,
            cls.high_low_bin_name_setting,
            cls.high_high_bin_name_setting,
            cls.retain_image_setting,
        )
        return cls._finalize_bound_settings(module, binder=binder, bound=bound)

    @classmethod
    def resolve_function(
        cls,
        module: ModuleBlock,
        *,
        contract: CallableContract,
        source_bindings: StepSourceBindingsConfig,
    ) -> Callable[..., object]:
        del contract, source_bindings
        return cls._classification_method(module).require_callable(cls)

    @classmethod
    def finalize_module_blocks_for_invocation(
        cls,
        blocks,
        *,
        invocation,
        step_context,
    ) -> tuple[ModuleBlock, ...]:
        """Restore complete repeated classification groups from public behavior."""

        blocks = super().finalize_module_blocks_for_invocation(
            blocks,
            invocation=invocation,
            step_context=step_context,
        )
        return ClassificationMethod.from_callable_contract(
            invocation.contract
        ).finalize_module_blocks(cls, blocks, invocation)

    @classmethod
    def active_artifact_bindings(cls, module=None, *, invocation_key=None):
        bindings = super().active_artifact_bindings(
            module,
            invocation_key=invocation_key,
        )
        if module is None:
            return bindings
        return tuple(
            binding
            for binding in bindings
            if cls.classified_image_outputs(module)
            or binding is not cls.output_image_binding
        )

    @classmethod
    def classified_image_outputs(
        cls,
        module: ModuleBlock,
    ) -> tuple[ClassifiedImageOutput, ...]:
        """Return every active repeated classified-image row in rule order."""

        return cls._classification_method(module).classified_image_outputs(cls, module)

    @classmethod
    def artifact_names_for_binding(cls, module, binding):
        if binding is cls.output_image_binding:
            return tuple(output.name for output in cls.classified_image_outputs(module))
        return super().artifact_names_for_binding(module, binding)

    @classmethod
    def artifact_output_relations(
        cls,
        module,
        *,
        invocation_key,
        step_context,
        binding,
        name,
        artifact_inputs: ArtifactSpecCollection,
        output_position: int,
    ):
        inherited = super().artifact_output_relations(
            module,
            invocation_key=invocation_key,
            step_context=step_context,
            binding=binding,
            name=name,
            artifact_inputs=artifact_inputs,
            output_position=output_position,
        )
        source_relations = tuple(
            relation
            for relation in inherited
            if isinstance(relation, SourceStackLineageSourceRelation)
        )
        if len(source_relations) != 1:
            raise ValueError(
                "ClassifyObjects classified images require one exact source "
                f"lineage relation, got {source_relations!r}."
            )
        outputs = cls.classified_image_outputs(module)
        if output_position >= len(outputs) or outputs[output_position].name != name:
            raise ValueError(
                "ClassifyObjects image output position does not match its repeated "
                f"rule declaration: position={output_position}, name={name!r}, "
                f"outputs={outputs!r}."
            )
        source_relation = source_relations[0]
        return (
            *(relation for relation in inherited if relation is not source_relation),
            ClassifiedImageSourceRelation(
                source=source_relation.source,
                rule_index=outputs[output_position].rule_index,
            ),
        )


def _bind_single_measurement_settings(
    module_type: type[ClassifyObjectsSingleMeasurementModule],
    module: ModuleBlock,
    binder: SettingsBinder,
) -> Mapping[str, object]:
    return module_type._single_measurement_kwargs(module, binder)


def _bind_two_measurement_settings(
    module_type: type[ClassifyObjectsSingleMeasurementModule],
    module: ModuleBlock,
    binder: SettingsBinder,
) -> Mapping[str, object]:
    return module_type._two_measurement_kwargs(module, binder)


def _single_measurement_classified_image_outputs(
    module_type: type[ClassifyObjectsSingleMeasurementModule],
    module: ModuleBlock,
) -> tuple[ClassifiedImageOutput, ...]:
    return module_type._single_measurement_classified_image_outputs(module)


def _two_measurement_classified_image_outputs(
    module_type: type[ClassifyObjectsSingleMeasurementModule],
    module: ModuleBlock,
) -> tuple[ClassifiedImageOutput, ...]:
    return module_type._two_measurement_classified_image_outputs(module)


def _finalize_single_measurement_blocks(
    module_type: type[ClassifyObjectsSingleMeasurementModule],
    blocks: tuple[ModuleBlock, ...],
    invocation: NormalizedFunctionItem,
) -> tuple[ModuleBlock, ...]:
    rules = SingleMeasurementClassificationRule.coerce_optional_tuple(
        invocation.kwargs_dict.get("classification_rules")
    )
    if not rules:
        retained_image_name = normalized_symbol_name(
            str(invocation.kwargs_dict.get("retained_image_name") or "")
        )
        return tuple(
            module_type._block_with_scalar_classification_output(
                block, retained_image_name=retained_image_name
            )
            for block in blocks
        )
    return tuple(
        replace(
            block,
            setting_records=[
                *(
                    record
                    for record in block.iter_settings()
                    if not module_type._single_group_setting_name(record.name)
                    and not setting_name_matches(record.name, "Hidden")
                ),
                ModuleSetting("Hidden", str(len(rules))),
                *(
                    record
                    for rule in rules
                    for record in module_type._single_rule_setting_records(rule)
                ),
            ],
        )
        for block in blocks
    )


def _finalize_two_measurement_blocks(
    module_type: type[ClassifyObjectsSingleMeasurementModule],
    blocks: tuple[ModuleBlock, ...],
    invocation: NormalizedFunctionItem,
) -> tuple[ModuleBlock, ...]:
    del module_type, invocation
    return blocks


class ClassificationMethod(CellProfilerLiteralEnumMixin, Enum):
    """CellProfiler ClassifyObjects measurement-count mode."""

    _bind_settings_fn: Callable[
        [type[ClassifyObjectsSingleMeasurementModule], ModuleBlock, SettingsBinder],
        Mapping[str, object],
    ]
    _classified_image_outputs_fn: Callable[
        [type[ClassifyObjectsSingleMeasurementModule], ModuleBlock],
        tuple[ClassifiedImageOutput, ...],
    ]
    _finalize_mode_blocks_fn: Callable[
        [
            type[ClassifyObjectsSingleMeasurementModule],
            tuple[ModuleBlock, ...],
            NormalizedFunctionItem,
        ],
        tuple[ModuleBlock, ...],
    ]
    cellprofiler_literals: tuple[str, ...]

    def __new__(
        cls,
        absorbed_value: str,
        bind_settings_fn: Callable[
            [type[ClassifyObjectsSingleMeasurementModule], ModuleBlock, SettingsBinder],
            Mapping[str, object],
        ],
        classified_image_outputs_fn: Callable[
            [type[ClassifyObjectsSingleMeasurementModule], ModuleBlock],
            tuple[ClassifiedImageOutput, ...],
        ],
        finalize_mode_blocks_fn: Callable[
            [
                type[ClassifyObjectsSingleMeasurementModule],
                tuple[ModuleBlock, ...],
                NormalizedFunctionItem,
            ],
            tuple[ModuleBlock, ...],
        ],
        *cellprofiler_literals: str,
    ) -> ClassificationMethod:
        member = object.__new__(cls)
        member._value_ = absorbed_value
        member.cellprofiler_literals = (absorbed_value, *cellprofiler_literals)
        member._bind_settings_fn = bind_settings_fn
        member._classified_image_outputs_fn = classified_image_outputs_fn
        member._finalize_mode_blocks_fn = finalize_mode_blocks_fn
        return member

    SINGLE_MEASUREMENT = (
        "single_measurement",
        _bind_single_measurement_settings,
        _single_measurement_classified_image_outputs,
        _finalize_single_measurement_blocks,
        "Single measurement",
    )
    TWO_MEASUREMENTS = (
        "two_measurements",
        _bind_two_measurement_settings,
        _two_measurement_classified_image_outputs,
        _finalize_two_measurement_blocks,
        "Pair of measurements",
        "Two measurements",
    )

    @classmethod
    def from_callable_contract(cls, contract: CallableContract) -> ClassificationMethod:
        methods = frozenset(
            parameter.classification_method()
            for parameter in contract.runtime_bound_parameter_types
            if issubclass(parameter, _ClassificationModeRuntimeParameter)
        )
        if len(methods) != 1:
            raise ValueError(
                f"Classification requires one declared measurement-count mode, got {methods!r}."
            )
        return next(iter(methods))

    def bind_settings(
        self,
        module_type: type[ClassifyObjectsSingleMeasurementModule],
        module: ModuleBlock,
        binder: SettingsBinder,
    ) -> Mapping[str, object]:
        return self._bind_settings_fn(module_type, module, binder)

    def classified_image_outputs(
        self,
        module_type: type[ClassifyObjectsSingleMeasurementModule],
        module: ModuleBlock,
    ) -> tuple[ClassifiedImageOutput, ...]:
        return self._classified_image_outputs_fn(module_type, module)

    def require_callable(
        self,
        module_type: type[ClassifyObjectsSingleMeasurementModule],
    ) -> Callable[..., object]:
        matches = tuple(
            func
            for name in module_type.declared_function_names()
            if ClassificationMethod.from_callable_contract(
                CallableContract.from_callable(
                    func := module_type.require_callable(name)
                )
            )
            is self
        )
        if len(matches) != 1:
            raise ValueError(
                f"{module_type.module_name} requires one callable for "
                f"{self.value!r}, got {matches!r}."
            )
        return matches[0]

    def finalize_module_blocks(
        self,
        module_type: type[ClassifyObjectsSingleMeasurementModule],
        blocks: tuple[ModuleBlock, ...],
        invocation: NormalizedFunctionItem,
    ) -> tuple[ModuleBlock, ...]:
        blocks = tuple(
            replace(
                block,
                setting_records=[
                    ModuleSetting(
                        module_type.classification_decision_count_setting.canonical,
                        cellprofiler_setting_literal(self.cellprofiler_literals[1]),
                    ),
                    *(
                        record
                        for record in block.iter_settings()
                        if not setting_name_matches(
                            record.name,
                            module_type.classification_decision_count_setting,
                        )
                    ),
                ],
            )
            for block in blocks
        )
        return self._finalize_mode_blocks_fn(module_type, blocks, invocation)


@dataclass(frozen=True, slots=True)
class ClassificationResult:
    """Results from object classification."""

    total_objects: Annotated[
        int,
        _ClassificationResultFieldRole.OBJECT_DOMAIN_SIZE,
    ]
    bin_counts: Annotated[
        str,
        ClassifyObjectsSingleMeasurementModule.MeasurementFeatureTemplate.OBJECTS_PER_BIN,
    ]
    bin_percentages: Annotated[
        str,
        ClassifyObjectsSingleMeasurementModule.MeasurementFeatureTemplate.PERCENT_PER_BIN,
    ]
    object_classes: Annotated[
        str,
        ClassifyObjectsSingleMeasurementModule.MeasurementFeatureTemplate.OBJECT_CLASS,
    ] = "{}"
    slice_index: Annotated[int, MeasurementRowAxisField.SLICE_INDEX] = 0

    @classmethod
    def empty(cls, *, total_objects: int = 0) -> ClassificationResult:
        """Return an empty classification result row."""
        return cls(
            total_objects=total_objects,
            bin_counts=json.dumps({}),
            bin_percentages=json.dumps({}),
        )

    @classmethod
    def columnar(
        cls,
        results: ClassificationResult | tuple[ClassificationResult, ...],
    ) -> DataclassMeasurementColumnarRows:
        """Return exact raw classification fields for runtime aggregation."""

        rows = results if isinstance(results, tuple) else (results,)
        return DataclassMeasurementColumnarRows(rows, row_type=cls)
