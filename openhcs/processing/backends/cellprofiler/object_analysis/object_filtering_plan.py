"""Typed settings, rules, and artifact-plan declarations for FilterObjects."""

from __future__ import annotations

import inspect
from collections.abc import Sequence
from dataclasses import dataclass
from typing import ClassVar

from arraypipe.artifacts.payload_kinds import (
    MeasurementsArtifactType,
    ObjectLabelsArtifactType,
)
from arraypipe.artifacts.relations import (
    ArtifactSpecRelation,
    SourceStackLineageSourceRelation,
)
from arraypipe.artifacts.specs import ArtifactSpec, ArtifactSpecCollection
from arraypipe.callable.invocation_artifacts import ArtifactDeclarationStepContext
from arraypipe.steps.function_runtime import (
    RuntimeCallableArgument,
    RuntimeCallableKwargs,
)

from openhcs.interop.cellprofiler.measurement_lookup import (
    CellProfilerMeasurementFeature,
)
from openhcs.interop.cellprofiler.module_artifact_declarations import (
    ObjectArtifactInputModule,
)
from openhcs.interop.cellprofiler.module_declarations import PlannedCellProfilerModule
from openhcs.interop.cellprofiler.module_object_artifact_declarations import (
    ObjectArtifactOutputModule,
)
from openhcs.interop.cellprofiler.module_object_lineage_declarations import (
    ObjectLabelsSourceStackLineageSourceRelation,
    ParentChildLineageArtifactOutputModule,
)
from openhcs.interop.cellprofiler.module_prior_measurement_declarations import (
    PriorMeasurementArtifactInputModule,
)
from openhcs.interop.cellprofiler.parser_models import ModuleBlock, ModuleSetting
from openhcs.interop.cellprofiler.runtime.object_input_policies import (
    ObjectLabelsRuntimeParameter,
)
from openhcs.interop.cellprofiler.setting_names import (
    RepeatedSettingSequence,
    SettingNameFamily,
    block_setting_value,
    normalized_symbol_name,
    optional_setting_value,
    repeating_setting_blocks,
    required_setting_value,
    setting_names,
    setting_values,
)
from openhcs.interop.cellprofiler.settings_binder import (
    MeasurementFeatureSettingBinding,
    SettingToKeywordBinding,
    coerce_cellprofiler_enum,
    parse_cellprofiler_bool,
)
from openhcs.processing.backends.cellprofiler.object_analysis.object_filtering_execution import (
    _FilterEnclosingLabelsRuntimeParameter,
)
from openhcs.processing.backends.cellprofiler.object_analysis.object_filtering_strategies import (
    FilterMethod,
    FilterMode,
    MeasurementLimitBoundsFields,
)


class FilterObjectsRemovedObjectSourceRelation(
    ObjectLabelsSourceStackLineageSourceRelation
):
    """Mark the complementary FilterObjects output derived from one input set."""

    relation_key: ClassVar[str] = "filter_objects_removed_object_source"


class FilterObjectsPlanMixin(
    ObjectArtifactInputModule,
    ObjectArtifactOutputModule,
    ParentChildLineageArtifactOutputModule,
    PriorMeasurementArtifactInputModule,
    PlannedCellProfilerModule,
):
    """Declared FilterObjects settings, rule parsing, and typed compile plan."""

    input_setting = SettingNameFamily(
        "Select the object to filter",
        aliases=("Select the objects to filter", "Select the input objects"),
    )
    output_setting = "Name the output objects"
    mode_setting = SettingNameFamily(
        "Filter using classifier rules or measurements?",
        aliases=("Select the filtering mode",),
    )
    method_setting = "Select the filtering method"
    measurement_setting = "Select the measurement to filter by"
    use_minimum_setting = "Filter using a minimum measurement value?"
    minimum_setting = "Minimum value"
    use_maximum_setting = "Filter using a maximum measurement value?"
    maximum_setting = "Maximum value"
    measurement_feature_binding = MeasurementFeatureSettingBinding(
        measurement_setting,
        "measurement_features",
    )
    measurement_minimum_binding = SettingToKeywordBinding(
        minimum_setting,
        "measurement_min_values",
    )
    measurement_maximum_binding = SettingToKeywordBinding(
        maximum_setting,
        "measurement_max_values",
    )
    measurement_use_minimum_binding = SettingToKeywordBinding(
        use_minimum_setting,
        "measurement_use_minimum",
    )
    measurement_use_maximum_binding = SettingToKeywordBinding(
        use_maximum_setting,
        "measurement_use_maximum",
    )
    measurement_rule_bindings = (
        measurement_feature_binding,
        measurement_minimum_binding,
        measurement_maximum_binding,
        measurement_use_minimum_binding,
        measurement_use_maximum_binding,
    )
    additional_input_setting = "Select additional object to relabel"
    additional_output_setting = "Name the relabeled objects"
    enclosing_object_setting = "Select the objects that contain the filtered objects"
    per_object_assignment_setting = "Assign overlapping child to"
    measurement_count_setting = "Measurement count"
    additional_object_count_setting = "Additional object count"
    classifier_location_setting = "Select the location of the rules or classifier file"
    classifier_file_setting = "Rules or classifier file name"
    classifier_class_setting = "Class number"
    keep_removed_objects_setting = "Keep removed objects as a separate set?"
    removed_objects_name_setting = "Name the objects removed by the filter"
    ignored_settings = (
        classifier_location_setting,
        classifier_file_setting,
        classifier_class_setting,
    )
    input_binding = SettingToKeywordBinding.input(
        input_setting,
        ObjectLabelsArtifactType,
        runtime_parameter_name=ObjectLabelsRuntimeParameter.require_parameter_name(),
    )
    additional_input_binding = SettingToKeywordBinding.input(
        additional_input_setting,
        ObjectLabelsArtifactType,
        repeated=True,
        runtime_parameter_name=ObjectLabelsRuntimeParameter.require_parameter_name(),
    )
    enclosing_object_binding = SettingToKeywordBinding.input(
        enclosing_object_setting,
        ObjectLabelsArtifactType,
        runtime_parameter_name=(
            _FilterEnclosingLabelsRuntimeParameter.require_parameter_name()
        ),
    )
    output_binding = SettingToKeywordBinding.output(
        output_setting, ObjectLabelsArtifactType
    )
    additional_output_binding = SettingToKeywordBinding.output(
        additional_output_setting, ObjectLabelsArtifactType, repeated=True
    )
    removed_output_binding = SettingToKeywordBinding.output(
        removed_objects_name_setting, ObjectLabelsArtifactType
    )
    additional_object_count_binding = SettingToKeywordBinding(
        additional_object_count_setting,
        "additional_object_count",
        int,
    )
    emit_removed_objects_binding = SettingToKeywordBinding(
        keep_removed_objects_setting,
        "emit_removed_objects",
        parse_cellprofiler_bool,
    )
    setting_bindings = (
        input_binding,
        additional_input_binding,
        enclosing_object_binding,
        output_binding,
        additional_output_binding,
        removed_output_binding,
        SettingToKeywordBinding(mode_setting, "mode"),
        SettingToKeywordBinding(method_setting, "filter_method"),
        SettingToKeywordBinding(
            per_object_assignment_setting,
            "per_object_assignment",
        ),
        additional_object_count_binding,
        emit_removed_objects_binding,
    )

    @classmethod
    def _topology_parameter_value(
        cls,
        module: ModuleBlock,
        binding: SettingToKeywordBinding,
    ) -> object:
        """Resolve one topology value from its setting or public callable default."""

        values = setting_values(module, binding.setting_name)
        if len(values) > 1:
            raise ValueError(
                f"Module {module.name}({module.module_num}) declares "
                f"{len(values)} rows for scalar FilterObjects topology setting "
                f"{setting_names(binding.setting_name)[0]!r}."
            )
        if values:
            return binding.for_binding_topology_parameter_value(values)
        parameter_name = binding.require_parameter_name()
        parameter = inspect.signature(cls.require_callable()).parameters[parameter_name]
        if parameter.default is inspect.Parameter.empty:
            raise ValueError(
                f"Module {module.name}({module.module_num}) omits required "
                f"FilterObjects topology setting "
                f"{setting_names(binding.setting_name)[0]!r}."
            )
        return parameter.default

    @classmethod
    def additional_object_count(cls, module: ModuleBlock) -> int:
        """Return the exact public additional-object topology cardinality."""

        values = setting_values(
            module,
            cls.additional_object_count_binding.setting_name,
        )
        if len(values) != 1:
            raise ValueError(
                f"Module {module.name}({module.module_num}) requires exactly one "
                f"FilterObjects {cls.additional_object_count_setting!r} setting "
                f"row, got {len(values)}."
            )
        parser = cls.additional_object_count_binding.parse
        if parser is None:
            raise TypeError(
                "FilterObjects additional-object count binding requires a parser."
            )
        count = parser(values[0])
        if not isinstance(count, int):
            raise TypeError(
                "FilterObjects additional-object count must resolve to int, got "
                f"{type(count).__name__}."
            )
        if count < 0:
            raise ValueError(
                f"Module {module.name}({module.module_num}) declares a negative "
                f"FilterObjects additional-object count {count}."
            )
        return count

    @classmethod
    def emits_removed_objects(cls, module: ModuleBlock) -> bool:
        """Return whether the public invocation declares a removed-object output."""

        value = cls._topology_parameter_value(
            module,
            cls.emit_removed_objects_binding,
        )
        if not isinstance(value, bool):
            raise TypeError(
                "FilterObjects emit_removed_objects must resolve to bool, got "
                f"{type(value).__name__}."
            )
        return value

    @classmethod
    def _removed_object_name(cls, module: ModuleBlock) -> str | None:
        """Return the declared complementary output name when enabled."""

        if not cls.emits_removed_objects(module):
            return None
        name = required_setting_value(module, cls.removed_objects_name_setting)
        cls.SymbolRequirement(name, cls.removed_objects_name_setting).validate(module)
        return name

    @dataclass(frozen=True, slots=True)
    class SymbolRequirement:
        """Fail-loud FilterObjects symbol-setting validation."""

        value: str
        setting_name: str | SettingNameFamily

        def validate(self, module: ModuleBlock) -> None:
            if normalized_symbol_name(self.value) is not None:
                return
            raise ValueError(
                f"Module {module.name}({module.module_num}) has an empty FilterObjects symbol in setting {self.setting_name!r}."
            )

    @dataclass(frozen=True, slots=True)
    class ObjectPair:
        """Shared input/output object-name pair for FilterObjects rows."""

        input_object_name: str
        output_object_name: str

    @dataclass(frozen=True, slots=True)
    class AdditionalObjectRow(ObjectPair):
        """One additional object set relabeled using the primary filter mask."""

        def validated(
            self, module: ModuleBlock
        ) -> FilterObjectsPlanMixin.AdditionalObjectRow:
            FilterObjectsPlanMixin.SymbolRequirement(
                self.input_object_name, FilterObjectsPlanMixin.additional_input_setting
            ).validate(module)
            FilterObjectsPlanMixin.SymbolRequirement(
                self.output_object_name,
                FilterObjectsPlanMixin.additional_output_setting,
            ).validate(module)
            return self

    @dataclass(frozen=True, slots=True, kw_only=True)
    class MeasurementRule(MeasurementLimitBoundsFields):
        """One measurement limit rule used by FilterObjects."""

        feature_name: str

        @classmethod
        def from_block(
            cls, module: ModuleBlock, block: Sequence[ModuleSetting]
        ) -> FilterObjectsPlanMixin.MeasurementRule:
            return cls(
                feature_name=block_setting_value(
                    block, FilterObjectsPlanMixin.measurement_setting
                ),
                use_minimum=parse_cellprofiler_bool(
                    block_setting_value(
                        block,
                        FilterObjectsPlanMixin.use_minimum_setting,
                        default="No",
                    )
                ),
                min_value=FilterObjectsPlanMixin._optional_float(
                    block_setting_value(block, FilterObjectsPlanMixin.minimum_setting)
                ),
                use_maximum=parse_cellprofiler_bool(
                    block_setting_value(
                        block,
                        FilterObjectsPlanMixin.use_maximum_setting,
                        default="No",
                    )
                ),
                max_value=FilterObjectsPlanMixin._optional_float(
                    block_setting_value(block, FilterObjectsPlanMixin.maximum_setting)
                ),
            ).validated(module)

        def validated(
            self, module: ModuleBlock
        ) -> FilterObjectsPlanMixin.MeasurementRule:
            if self.feature_name.strip():
                return self
            raise ValueError(
                f"Module {module.name}({module.module_num}) has an empty FilterObjects measurement rule."
            )

    @dataclass(frozen=True, slots=True)
    class Plan(ObjectPair):
        """Complete typed FilterObjects artifact and runtime plan."""

        additional_rows: tuple[FilterObjectsPlanMixin.AdditionalObjectRow, ...]
        enclosing_object_name: str | None
        per_object_assignment: str
        removed_object_name: str | None

        @property
        def input_object_names(self) -> tuple[str, ...]:
            ordered_names = (
                *(pair.input_object_name for pair in self.object_pairs),
                *(
                    ()
                    if self.enclosing_object_name is None
                    else (self.enclosing_object_name,)
                ),
            )
            return tuple(dict.fromkeys(ordered_names))

        @property
        def object_pairs(self) -> tuple[FilterObjectsPlanMixin.ObjectPair, ...]:
            return (self, *self.additional_rows)

        def identity_kwargs(self) -> RuntimeCallableKwargs:
            """Return only topology identities that cannot follow main-flow order."""

            kwargs: dict[str, RuntimeCallableArgument] = {}
            if self.additional_rows:
                kwargs[
                    FilterObjectsPlanMixin.additional_input_binding.require_parameter_name()
                ] = tuple(row.input_object_name for row in self.additional_rows)
                kwargs[
                    FilterObjectsPlanMixin.additional_output_binding.require_parameter_name()
                ] = tuple(row.output_object_name for row in self.additional_rows)
            if self.removed_object_name is not None:
                kwargs[
                    FilterObjectsPlanMixin.removed_output_binding.require_parameter_name()
                ] = self.removed_object_name
            return kwargs

        def output_artifact_specs(
            self,
            module: ModuleBlock,
            measurement_artifact_name: str,
            artifact_inputs: ArtifactSpecCollection,
            step_context: ArtifactDeclarationStepContext,
            *,
            module_type: type[FilterObjectsPlanMixin],
        ) -> tuple[ArtifactSpec, ...]:
            object_sources = tuple(
                (
                    (
                        pair,
                        artifact_inputs.require_by_name_and_artifact_type(
                            pair.input_object_name,
                            ObjectLabelsArtifactType,
                        ),
                    )
                    for pair in self.object_pairs
                )
            )
            object_outputs = tuple(
                (
                    source,
                    ArtifactSpec.output(
                        pair.output_object_name,
                        ObjectLabelsArtifactType,
                        relations=(
                            SourceStackLineageSourceRelation(source=source.ref()),
                        ),
                    ),
                )
                for pair, source in object_sources
            )
            if self.removed_object_name is not None:
                removed_source = object_sources[0][1]
                object_outputs = (
                    *object_outputs,
                    (
                        removed_source,
                        ArtifactSpec.output(
                            self.removed_object_name,
                            ObjectLabelsArtifactType,
                            relations=(
                                FilterObjectsRemovedObjectSourceRelation(
                                    source=removed_source.ref()
                                ),
                            ),
                        ),
                    ),
                )
            relationship_outputs = tuple(
                module_type.parent_child_relationship_output_artifact(
                    module,
                    step_context=step_context,
                    parent=source,
                    child=output,
                    lineage_source=source,
                )
                for source, output in object_outputs
            )
            measurement_dependencies = (
                *(output for _source, output in object_outputs),
                *relationship_outputs,
            )
            return (
                ArtifactSpec.output(
                    measurement_artifact_name,
                    MeasurementsArtifactType,
                    measurement_feature_owner=module_type,
                    relations=(
                        SourceStackLineageSourceRelation(
                            source=object_sources[0][1].ref()
                        ),
                        *(
                            ArtifactSpecRelation(source=output.ref())
                            for output in measurement_dependencies
                        ),
                    ),
                ),
                *(output for _source, output in object_outputs),
                *relationship_outputs,
            )

        def for_plan_plan(self, module: ModuleBlock, filter_method: FilterMethod) -> None:
            """Handle plan presence for FilterObjectsModule.plan."""
            if self.enclosing_object_name is None:
                raise ValueError(
                    f"Module {module.name}({module.module_num}) uses {filter_method.value!r} filtering without an enclosing object input."
                )

    @classmethod
    def plan(cls, module: ModuleBlock) -> FilterObjectsPlanMixin.Plan:
        """Return the typed FilterObjects compile/runtime plan."""
        filter_method = cls.filter_method(module)
        plan = cls.Plan(
            input_object_name=required_setting_value(module, cls.input_setting),
            output_object_name=required_setting_value(module, cls.output_setting),
            additional_rows=cls.additional_rows(module),
            enclosing_object_name=normalized_symbol_name(
                optional_setting_value(module, cls.enclosing_object_setting) or ""
            ),
            per_object_assignment=optional_setting_value(
                module, cls.per_object_assignment_setting
            )
            or "Both parents",
            removed_object_name=cls._removed_object_name(module),
        )
        cls.SymbolRequirement(plan.input_object_name, cls.input_setting).validate(
            module
        )
        cls.SymbolRequirement(plan.output_object_name, cls.output_setting).validate(
            module
        )
        if filter_method.requires_enclosing_object:
            plan.for_plan_plan(module, filter_method)
        return plan

    @classmethod
    def filter_method(cls, module: ModuleBlock) -> FilterMethod:
        """Return the nominal filtering method declared by one module."""

        return coerce_cellprofiler_enum(
            FilterMethod,
            optional_setting_value(module, cls.method_setting) or FilterMethod.LIMITS,
        )

    @classmethod
    def additional_rows(
        cls, module: ModuleBlock
    ) -> tuple[FilterObjectsPlanMixin.AdditionalObjectRow, ...]:
        """Return ordered additional relabel rows from parsed settings."""
        row_count = cls.additional_object_count(module)
        input_names = setting_values(module, cls.additional_input_setting)
        output_names = setting_values(module, cls.additional_output_setting)
        if len(input_names) != row_count or len(output_names) != row_count:
            raise ValueError(
                f"Module {module.name}({module.module_num}) declares "
                f"additional_object_count={row_count}, but FilterObjects has "
                f"{len(input_names)} additional inputs and {len(output_names)} "
                "additional outputs."
            )
        return tuple(
            cls.AdditionalObjectRow(input_name, output_name).validated(module)
            for input_name, output_name in zip(
                input_names,
                output_names,
                strict=True,
            )
        )

    @classmethod
    def measurement_rules(
        cls, module: ModuleBlock
    ) -> tuple[FilterObjectsPlanMixin.MeasurementRule, ...]:
        """Return ordered measurement limit rules from parsed settings."""
        if module.iter_settings():
            blocks = repeating_setting_blocks(
                module.iter_settings(), start_name=cls.measurement_setting
            )
            return tuple(
                (cls.MeasurementRule.from_block(module, block) for block in blocks)
            )
        feature_names = setting_values(module, cls.measurement_setting)
        use_minimum = setting_values(module, cls.use_minimum_setting)
        min_values = setting_values(module, cls.minimum_setting)
        use_maximum = setting_values(module, cls.use_maximum_setting)
        max_values = setting_values(module, cls.maximum_setting)
        return tuple(
            (
                cls.MeasurementRule(
                    feature_name=RepeatedSettingSequence(feature_names).at(index),
                    use_minimum=parse_cellprofiler_bool(
                        RepeatedSettingSequence(use_minimum, default="No").at(index)
                    ),
                    min_value=cls._optional_float(
                        RepeatedSettingSequence(min_values).at(index)
                    ),
                    use_maximum=parse_cellprofiler_bool(
                        RepeatedSettingSequence(use_maximum, default="No").at(index)
                    ),
                    max_value=cls._optional_float(
                        RepeatedSettingSequence(max_values).at(index)
                    ),
                ).validated(module)
                for index in range(len(feature_names))
            )
        )

    @classmethod
    def child_count_object_names(cls, module: ModuleBlock) -> tuple[str, ...]:
        """Return child object names needed by Children_<object>_Count rules."""
        return CellProfilerMeasurementFeature.child_count_object_names(
            tuple((rule.feature_name for rule in cls.measurement_rules(module)))
        )

    @classmethod
    def mode_value(cls, module: ModuleBlock) -> FilterMode:
        value = optional_setting_value(module, cls.mode_setting)
        if value is None:
            return FilterMode.MEASUREMENTS
        return FilterMode(value.strip().lower())

    @staticmethod
    def _optional_float(raw_value: str) -> float | None:
        stripped = raw_value.strip()
        if not stripped:
            return None
        return float(stripped)
