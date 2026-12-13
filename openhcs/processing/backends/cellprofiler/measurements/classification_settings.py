"""Setting declarations, parsing, and block-reconstruction base for ClassifyObjects."""

from __future__ import annotations

from collections.abc import Mapping, Sequence
from dataclasses import asdict, replace
from typing import Any, ClassVar

from arraypipe.artifacts.payload_kinds import (
    ImageArtifactType,
    ObjectLabelsArtifactType,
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
from openhcs.interop.cellprofiler.runtime.measurement_record_mixins import (
    NoObjectNameMeasurementRecordMixin,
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
from openhcs.processing.backends.cellprofiler.measurements.classification_types import (
    ClassificationBinChoice,
    ClassificationThresholdMethod,
    ClassifiedImageOutput,
    ClassifyObjectsMeasurementInputPolicy,
    SingleMeasurementClassificationRule,
)


class ClassifyObjectsSettingsMixin(
    NoObjectNameMeasurementRecordMixin,
    ClassifyObjectsMeasurementInputPolicy,
    ObjectArtifactInputModule,
    PriorMeasurementArtifactInputModule,
    ObjectMeasurementArtifactOutputModule,
):
    """Declared ClassifyObjects settings, parsing, and repeated-rule helpers."""

    validated = True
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
    def _block_with_scalar_classification_output(cls, block: ModuleBlock) -> ModuleBlock:
        records = tuple(
            record
            for record in block.iter_settings()
            if not setting_name_matches(record.name, "Hidden")
            and not setting_name_matches(record.name, cls.retain_image_setting)
            and not setting_name_matches(record.name, cls.output_image_setting)
        )
        return replace(
            block,
            setting_records=[
                *records,
                ModuleSetting("Hidden", "1"),
                ModuleSetting(cls.retain_image_setting.canonical, "No"),
            ],
        )

    @classmethod
    def _block_with_retained_scalar_classification_output(
        cls,
        block: ModuleBlock,
        *,
        retained_image_name: str,
    ) -> ModuleBlock:
        records = tuple(
            record
            for record in block.iter_settings()
            if not setting_name_matches(record.name, "Hidden")
            and not setting_name_matches(record.name, cls.retain_image_setting)
            and not setting_name_matches(record.name, cls.output_image_setting)
        )
        return replace(
            block,
            setting_records=[
                *records,
                ModuleSetting("Hidden", "1"),
                ModuleSetting(cls.retain_image_setting.canonical, "Yes"),
                ModuleSetting(cls.output_image_setting.canonical, retained_image_name),
            ],
        )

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
        feature_name = rule.measurement_feature
        bin_choice = rule.bin_choice
        bin_names = rule.bin_names
        retained_image_name = rule.retained_image_name
        return (
            ModuleSetting(
                cls.single_measurement_feature_setting.canonical, feature_name
            ),
            ModuleSetting(
                cls.bin_spacing_setting.canonical,
                (
                    "Custom-defined bins"
                    if bin_choice is ClassificationBinChoice.CUSTOM
                    else "Evenly spaced bins"
                ),
            ),
            ModuleSetting(
                cls.bin_count_setting.canonical,
                cellprofiler_setting_literal(rule.bin_count),
            ),
            ModuleSetting(
                cls.low_threshold_setting.canonical,
                cellprofiler_setting_literal(rule.low_threshold),
            ),
            ModuleSetting(
                cls.wants_low_bin_setting.canonical,
                cellprofiler_setting_literal(rule.wants_low_bin),
            ),
            ModuleSetting(
                cls.high_threshold_setting.canonical,
                cellprofiler_setting_literal(rule.high_threshold),
            ),
            ModuleSetting(
                cls.wants_high_bin_setting.canonical,
                cellprofiler_setting_literal(rule.wants_high_bin),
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
            *(
                ()
                if retained_image_name is None
                else (
                    ModuleSetting(
                        cls.output_image_setting.canonical,
                        retained_image_name,
                    ),
                )
            ),
        )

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
    ) -> Any:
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
        bin_names = cls.indexed_setting_value(
            module,
            cls.bin_names_setting,
            default=cls.bin_names_default,
            value_index=value_index,
        )
        give_bin_names = bool(
            cls._typed_setting_value(
                module,
                binder,
                cls.give_bin_names_setting,
                default="Yes" if bin_names else "No",
                value_index=value_index,
            )
        )
        custom_thresholds = tuple(
            float(value.strip())
            for value in cls.indexed_setting_value(
                module,
                cls.custom_thresholds_setting,
                default=cls.custom_thresholds_default,
                value_index=value_index,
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
                cls.indexed_setting_value(
                    module,
                    cls.bin_spacing_setting,
                    default=cls.bin_spacing_default,
                    value_index=value_index,
                )
            ),
            bin_count=cls._typed_setting_value(
                module,
                binder,
                cls.bin_count_setting,
                default=cls.bin_count_default,
                value_index=value_index,
            ),
            low_threshold=cls._typed_setting_value(
                module,
                binder,
                cls.low_threshold_setting,
                default=cls.low_threshold_default,
                value_index=value_index,
            ),
            high_threshold=cls._typed_setting_value(
                module,
                binder,
                cls.high_threshold_setting,
                default=cls.high_threshold_default,
                value_index=value_index,
            ),
            wants_low_bin=cls._typed_setting_value(
                module,
                binder,
                cls.wants_low_bin_setting,
                default=cls.wants_low_bin_default,
                value_index=value_index,
            ),
            wants_high_bin=cls._typed_setting_value(
                module,
                binder,
                cls.wants_high_bin_setting,
                default=cls.wants_high_bin_default,
                value_index=value_index,
            ),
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
            "low_low_name": cls.indexed_setting_value(
                module,
                cls.low_low_bin_name_setting,
                default=cls.low_low_bin_name_default,
            ),
            "low_high_name": cls.indexed_setting_value(
                module,
                cls.low_high_bin_name_setting,
                default=cls.low_high_bin_name_default,
            ),
            "high_low_name": cls.indexed_setting_value(
                module,
                cls.high_low_bin_name_setting,
                default=cls.high_low_bin_name_default,
            ),
            "high_high_name": cls.indexed_setting_value(
                module,
                cls.high_high_bin_name_setting,
                default=cls.high_high_bin_name_default,
            ),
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
