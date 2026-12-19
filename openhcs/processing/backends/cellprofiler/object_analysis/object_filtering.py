"""Object-filtering semantics for CellProfiler-compatible processing."""

from __future__ import annotations


import inspect
from collections.abc import Sequence
from dataclasses import dataclass
from typing import ClassVar

from arraypipe.array_artifacts.payload_kinds import (
    MeasurementsArtifactType,
    ObjectLabelsArtifactType,
)
from arraypipe.artifacts.plans import ArtifactInputPlan, ArtifactSpecRef
from arraypipe.artifacts.relations import (
    ArtifactSpecRelation,
    GroupLineageSourceRelation,
    SourceStackLineageSourceRelation,
)
from arraypipe.artifacts.specs import ArtifactSpec, ArtifactSpecCollection
from arraypipe.array_callable.invocation_artifacts import ArtifactDeclarationStepContext
from arraypipe.measurements.runtime_measurements import MeasurementTable
from arraypipe.array_artifacts.runtime_relationships import ObjectRelationshipDeclaration
from arraypipe.array_steps.function_runtime import (
    RuntimeCallableArgument,
    RuntimeCallableKwargs,
)

from openhcs.core.boundary_coercion import coerce_sequence_or_empty
from openhcs.interop.cellprofiler.cellprofiler_literals import (
    cellprofiler_setting_literal,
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
from openhcs.interop.cellprofiler.runtime.artifact_binding import (
    RuntimeInputBindingRequest,
)
from openhcs.interop.cellprofiler.runtime.object_input_policies import (
    MeasurementTablesRuntimeParameter,
    ObjectLabelsInputBindingMixin,
    ObjectLabelsRuntimeParameter,
)
from openhcs.interop.cellprofiler.runtime.object_measurement_vectors import (
    CellProfilerObjectMeasurementVectorBinding,
)
from openhcs.interop.cellprofiler.runtime.primary_image_input_policies import (
    ObjectLabelDrivenPrimaryImageInputPolicy,
)
from openhcs.interop.cellprofiler.runtime.runtime_profile import (
    log_module_profile,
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
from openhcs.interop.cellprofiler_setting_normalization import (
    normalize_cellprofiler_setting_name,
)
from openhcs.processing.backends.cellprofiler.object_analysis.object_filtering_execution import (
    _FilterEnclosingLabelsRuntimeParameter,
    _FilterMeasurementValuesRuntimeParameter,
    _FilterParentChildRelationshipsRuntimeParameter,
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


class FilterObjectsModule(
    ObjectLabelsInputBindingMixin,
    ObjectLabelDrivenPrimaryImageInputPolicy,
    ObjectArtifactInputModule,
    ObjectArtifactOutputModule,
    ParentChildLineageArtifactOutputModule,
    PriorMeasurementArtifactInputModule,
    PlannedCellProfilerModule,
):
    """Bind ordered primary/additional object rows for FilterObjects."""

    module_name = "FilterObjects"
    function_name = "filter_objects"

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

    @staticmethod
    def _validate_symbol(
        module: ModuleBlock,
        value: str,
        setting_name: str | SettingNameFamily,
    ) -> None:
        if normalized_symbol_name(value) is None:
            raise ValueError(
                f"Module {module.name}({module.module_num}) has an empty FilterObjects symbol in setting {setting_name!r}."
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
        cls._validate_symbol(module, name, cls.removed_objects_name_setting)
        return name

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
        ) -> FilterObjectsModule.AdditionalObjectRow:
            FilterObjectsModule._validate_symbol(
                module,
                self.input_object_name,
                FilterObjectsModule.additional_input_setting,
            )
            FilterObjectsModule._validate_symbol(
                module,
                self.output_object_name,
                FilterObjectsModule.additional_output_setting,
            )
            return self

    @dataclass(frozen=True, slots=True, kw_only=True)
    class MeasurementRule(MeasurementLimitBoundsFields):
        """One measurement limit rule used by FilterObjects."""

        feature_name: str

        @classmethod
        def from_block(
            cls, module: ModuleBlock, block: Sequence[ModuleSetting]
        ) -> FilterObjectsModule.MeasurementRule:
            return cls(
                feature_name=block_setting_value(
                    block, FilterObjectsModule.measurement_setting
                ),
                use_minimum=parse_cellprofiler_bool(
                    block_setting_value(
                        block,
                        FilterObjectsModule.use_minimum_setting,
                        default="No",
                    )
                ),
                min_value=FilterObjectsModule._optional_float(
                    block_setting_value(block, FilterObjectsModule.minimum_setting)
                ),
                use_maximum=parse_cellprofiler_bool(
                    block_setting_value(
                        block,
                        FilterObjectsModule.use_maximum_setting,
                        default="No",
                    )
                ),
                max_value=FilterObjectsModule._optional_float(
                    block_setting_value(block, FilterObjectsModule.maximum_setting)
                ),
            ).validated(module)

        def validated(
            self, module: ModuleBlock
        ) -> FilterObjectsModule.MeasurementRule:
            if self.feature_name.strip():
                return self
            raise ValueError(
                f"Module {module.name}({module.module_num}) has an empty FilterObjects measurement rule."
            )

    @dataclass(frozen=True, slots=True)
    class Plan(ObjectPair):
        """Complete typed FilterObjects artifact and runtime plan."""

        additional_rows: tuple[FilterObjectsModule.AdditionalObjectRow, ...]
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
        def object_pairs(self) -> tuple[FilterObjectsModule.ObjectPair, ...]:
            return (self, *self.additional_rows)

        def identity_kwargs(self) -> RuntimeCallableKwargs:
            """Return only topology identities that cannot follow main-flow order."""

            kwargs: dict[str, RuntimeCallableArgument] = {}
            if self.additional_rows:
                kwargs[
                    FilterObjectsModule.additional_input_binding.require_parameter_name()
                ] = tuple(row.input_object_name for row in self.additional_rows)
                kwargs[
                    FilterObjectsModule.additional_output_binding.require_parameter_name()
                ] = tuple(row.output_object_name for row in self.additional_rows)
            if self.removed_object_name is not None:
                kwargs[
                    FilterObjectsModule.removed_output_binding.require_parameter_name()
                ] = self.removed_object_name
            return kwargs

        def output_artifact_specs(
            self,
            module: ModuleBlock,
            measurement_artifact_name: str,
            artifact_inputs: ArtifactSpecCollection,
            step_context: ArtifactDeclarationStepContext,
            *,
            module_type: type[FilterObjectsModule],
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
    def plan(cls, module: ModuleBlock) -> FilterObjectsModule.Plan:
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
        cls._validate_symbol(module, plan.input_object_name, cls.input_setting)
        cls._validate_symbol(module, plan.output_object_name, cls.output_setting)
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
    ) -> tuple[FilterObjectsModule.AdditionalObjectRow, ...]:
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
    ) -> tuple[FilterObjectsModule.MeasurementRule, ...]:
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

    @classmethod
    def primary_image_domain_input_binding(cls) -> SettingToKeywordBinding:
        return cls.input_binding

    @staticmethod
    def _single_object_input_lineage_source(
        spec: ArtifactSpec,
    ) -> ArtifactSpecRef | None:
        sources = tuple(
            relation.source
            for relation in spec.relations
            if isinstance(relation, GroupLineageSourceRelation)
            and relation.source.artifact_type is ObjectLabelsArtifactType
        )
        if len(sources) > 1:
            raise ValueError(
                f"Artifact {spec.name!r} has multiple object lineage sources."
            )
        return sources[0] if sources else None

    @classmethod
    def _object_specs_from_output_lineage(
        cls,
        object_inputs: tuple[ArtifactSpec, ...],
        output_specs: tuple[ArtifactSpec, ...],
        *,
        module_name: str,
    ) -> tuple[ArtifactSpec, ...]:
        output_objects = ArtifactSpecCollection(output_specs).of_artifact_type(
            ObjectLabelsArtifactType
        )
        if not output_objects:
            raise ValueError(
                f"{module_name} requires declared object output lineage to bind object inputs."
            )
        object_specs: list[ArtifactSpec] = []
        input_collection = ArtifactSpecCollection(object_inputs)
        for output_spec in output_objects:
            source = cls._single_object_input_lineage_source(output_spec)
            if source is None:
                raise ValueError(
                    f"{module_name} object output {output_spec.name!r} has no "
                    "GroupLineageSourceRelation to an input object artifact."
                )
            source_spec = input_collection.by_ref(source)
            if source_spec is None:
                raise ValueError(
                    f"{module_name} object output {output_spec.name!r} references "
                    f"input object {source.name!r}, but the runtime contract declares "
                    f"object inputs={[spec.name for spec in object_inputs]!r}."
                )
            object_specs.append(source_spec)
        return tuple(object_specs)

    @staticmethod
    def _bind_measurement_inputs(
        scoped_request: RuntimeInputBindingRequest,
        object_specs: tuple[ArtifactSpec, ...],
        measurement_features: tuple[str, ...],
    ) -> dict[str, RuntimeCallableArgument]:
        if not object_specs or not measurement_features:
            return {}
        object_spec = object_specs[0]
        labels = scoped_request.label_payload_for(object_spec)
        if len(measurement_features) == 1:
            measurement_values = (
                CellProfilerObjectMeasurementVectorBinding.for_object(
                    scoped_request,
                    object_ref=object_spec,
                    feature_name=str(measurement_features[0]),
                    labels=labels,
                )
                .vector()
                .runtime_value
            )
            return {
                _FilterMeasurementValuesRuntimeParameter.require_parameter_name(): measurement_values
            }
        tables_by_identity: dict[int, MeasurementTable] = {}
        for feature_name in measurement_features:
            binding = CellProfilerObjectMeasurementVectorBinding.for_object(
                scoped_request,
                object_ref=object_spec,
                feature_name=str(feature_name),
                labels=labels,
            )
            for table in binding.measurement_tables(match_group=False):
                tables_by_identity.setdefault(id(table), table)
        if not tables_by_identity:
            raise ValueError(
                f"{scoped_request.adapter.request.require_callable_contract().module_name} declared measurement inputs do not "
                f"provide features {measurement_features!r} for object {object_spec.name!r}."
            )
        return {
            MeasurementTablesRuntimeParameter.require_parameter_name(): tuple(
                tables_by_identity.values()
            )
        }

    @classmethod
    def bind_runtime_inputs(
        cls,
        request: RuntimeInputBindingRequest,
    ) -> dict[str, RuntimeCallableArgument]:
        declared_inputs = request.declared_inputs
        object_inputs = declared_inputs.of_artifact_type(ObjectLabelsArtifactType)
        raw_measurement_features = request.kwargs.get(
            FilterObjectsModule.measurement_feature_binding.require_parameter_name()
        )
        measurement_features = tuple(
            str(value)
            for value in coerce_sequence_or_empty(
                raw_measurement_features,
                cls.measurement_feature_binding.require_parameter_name(),
            )
        )
        contract = request.adapter.request.require_callable_contract()
        output_specs = contract.artifact_outputs
        output_objects = output_specs.of_artifact_type(ObjectLabelsArtifactType)
        removed_output_relations = tuple(
            (spec, relation)
            for spec, relation in output_specs.relation_refs(
                FilterObjectsRemovedObjectSourceRelation
            )
            if spec.artifact_type is ObjectLabelsArtifactType
        )
        if len(removed_output_relations) > 1:
            raise ValueError(
                "FilterObjects declares multiple removed-object outputs: "
                f"{tuple(spec.name for spec, _relation in removed_output_relations)!r}."
            )
        removed_refs = {spec.ref() for spec, _relation in removed_output_relations}
        object_specs = cls._object_specs_from_output_lineage(
            object_inputs,
            tuple(spec for spec in output_objects if spec.ref() not in removed_refs),
            module_name=contract.module_name,
        )
        if (
            removed_output_relations
            and removed_output_relations[0][1].source != object_specs[0].ref()
        ):
            removed_spec, removed_relation = removed_output_relations[0]
            raise ValueError(
                f"FilterObjects removed output {removed_spec.name!r} derives from "
                f"{removed_relation.source.name!r}, but the primary filtered input "
                f"is {object_specs[0].name!r}."
            )
        filtered_refs = {spec.ref() for spec in object_specs}
        remaining_object_specs = tuple(
            spec for spec in object_inputs if spec.ref() not in filtered_refs
        )
        match remaining_object_specs:
            case ():
                enclosing_spec = None
            case (enclosing_spec,):
                pass
            case _:
                raise ValueError(
                    f"{contract.module_name} cannot infer a unique enclosing object input "
                    f"from extra object inputs={[spec.name for spec in remaining_object_specs]!r}."
                )
        measurement_relationship_specs: list[ArtifactSpec] = []
        relationship_declarations = declared_inputs.relation_refs(
            ObjectRelationshipDeclaration
        )
        if object_specs:
            for (
                child_object_name
            ) in CellProfilerMeasurementFeature.child_count_object_names(
                measurement_features
            ):
                child_spec = declared_inputs.by_name_and_artifact_type(
                    child_object_name,
                    ObjectLabelsArtifactType,
                )
                if child_spec is None:
                    continue
                matches = tuple(
                    spec
                    for spec, declaration in relationship_declarations
                    if declaration.source == object_specs[0].ref()
                    and declaration.target == child_spec.ref()
                )
                if len(matches) > 1:
                    raise ValueError(
                        "FilterObjects child-count endpoints select multiple "
                        "relationship inputs: "
                        f"{tuple(spec.name for spec in matches)!r}."
                    )
                if matches:
                    measurement_relationship_specs.append(matches[0])
        unique_relationship_specs = ArtifactSpecCollection(
            measurement_relationship_specs
        ).unique(conflict_context="CellProfiler input spec")

        scoped_request = request.with_object_inputs(object_specs)
        bound = super().bind_runtime_inputs(scoped_request)
        bound.update(
            cls._bind_measurement_inputs(
                scoped_request, object_specs, measurement_features
            )
        )
        table_parameter_name = MeasurementTablesRuntimeParameter.require_parameter_name()
        measurement_tables = coerce_sequence_or_empty(
            bound.get(table_parameter_name), table_parameter_name
        )
        measurement_values = bound.get(
            _FilterMeasurementValuesRuntimeParameter.require_parameter_name()
        )
        log_module_profile(
            "filterobjects_bound_measurements",
            0.0,
            module=contract.module_name,
            table_count=len(measurement_tables),
            has_measurement_values=measurement_values is not None,
            measurement_values_type=(
                "none"
                if measurement_values is None
                else type(measurement_values).__name__
            ),
            measurement_features=len(measurement_features),
        )
        if enclosing_spec is not None:
            parameter_name = (
                _FilterEnclosingLabelsRuntimeParameter.require_parameter_name()
            )
            bound[parameter_name] = request.label_argument_for(
                enclosing_spec, parameter_name
            )
        if unique_relationship_specs:
            bound[
                _FilterParentChildRelationshipsRuntimeParameter.require_parameter_name()
            ] = tuple(
                request.current_plane_relationship_for(relationship_spec)
                for relationship_spec in unique_relationship_specs
            )
        return bound

    @classmethod
    def active_artifact_bindings(cls, module=None, *, invocation_key=None):
        """Expose only the object topology declared by this module value."""

        bindings = super().active_artifact_bindings(
            module,
            invocation_key=invocation_key,
        )
        if module is None:
            return bindings
        additional_objects = cls.additional_object_count(module)
        enclosing_objects = cls.filter_method(module).requires_enclosing_object
        removed_objects = cls.emits_removed_objects(module)
        return tuple(
            binding
            for binding in bindings
            if additional_objects
            or binding
            not in (cls.additional_input_binding, cls.additional_output_binding)
            if enclosing_objects or binding is not cls.enclosing_object_binding
            if removed_objects or binding is not cls.removed_output_binding
        )

    @classmethod
    def _filter_kwargs(cls, module: ModuleBlock) -> RuntimeCallableKwargs:
        """Return absorbed-function kwargs for a typed FilterObjects plan."""
        plan = cls.plan(module)
        measurement_rules = cls.measurement_rules(module)
        return {
            "mode": cls.mode_value(module),
            "filter_method": optional_setting_value(module, cls.method_setting)
            or "Limits",
            cls.measurement_feature_binding.require_parameter_name(): tuple(
                (rule.feature_name for rule in measurement_rules)
            ),
            cls.measurement_minimum_binding.require_parameter_name(): tuple(
                (rule.min_value for rule in measurement_rules)
            ),
            cls.measurement_maximum_binding.require_parameter_name(): tuple(
                (rule.max_value for rule in measurement_rules)
            ),
            cls.measurement_use_minimum_binding.require_parameter_name(): tuple(
                (rule.use_minimum for rule in measurement_rules)
            ),
            cls.measurement_use_maximum_binding.require_parameter_name(): tuple(
                (rule.use_maximum for rule in measurement_rules)
            ),
            "per_object_assignment": plan.per_object_assignment,
            **plan.identity_kwargs(),
        }

    @classmethod
    def bind_settings(cls, module, *, binder):
        """Bind behavior and consume the module's repeated topology rows."""

        bound = cls._bind_declared_settings(module, binder=binder)
        bound = bound.with_kwargs(cls._filter_kwargs(module)).with_consumed_settings(
            *(binding.setting_name for binding in cls.measurement_rule_bindings),
            cls.measurement_count_setting,
        )
        return cls._finalize_bound_settings(module, binder=binder, bound=bound)

    @classmethod
    def _collect_leading_derived_identity_settings(
        cls,
        records,
        *,
        invocation,
        existing_records,
        existing_names,
    ):
        """Reconstruct interleaved measurement-limit rows from public tuples."""

        del existing_records
        rule_setting_names = {
            normalize_cellprofiler_setting_name(name)
            for binding in cls.measurement_rule_bindings
            for name in setting_names(binding.setting_name)
        }
        if existing_names.intersection(rule_setting_names):
            return
        columns = tuple(
            tuple(value if isinstance(value, (tuple, list)) else (value,))
            for binding in cls.measurement_rule_bindings
            if (
                value := invocation.kwargs_dict.get(
                    binding.require_parameter_name(), ()
                )
            )
        )
        if not columns:
            return
        cardinalities = {len(column) for column in columns}
        if (
            len(columns) != len(cls.measurement_rule_bindings)
            or len(cardinalities) != 1
        ):
            raise ValueError(
                "FilterObjects measurement-rule kwargs must declare equal-length tuples."
            )
        records.extend(
            ModuleSetting(
                setting_names(binding.setting_name)[0],
                (
                    ""
                    if column[row_index] is None
                    else cellprofiler_setting_literal(column[row_index])
                ),
            )
            for row_index in range(len(columns[0]))
            for binding, column in zip(
                cls.measurement_rule_bindings, columns, strict=True
            )
        )

    @classmethod
    def artifact_contract_inputs(
        cls,
        module,
        *,
        invocation_key,
        step_context,
    ):
        plan = cls.plan(module)
        inputs = [
            *super().artifact_contract_inputs(
                module,
                invocation_key=invocation_key,
                step_context=step_context,
            ),
        ]
        available_specs = ArtifactSpecCollection(
            (
                *step_context.main_flow_artifacts.specs,
                *step_context.available_artifacts.specs,
            )
        ).unique(conflict_context="active relationship artifact")

        relationship_declarations = ArtifactSpecCollection(
            available_specs
        ).relation_refs(ObjectRelationshipDeclaration)
        source_ref = (
            ArtifactSpecCollection(inputs)
            .require_by_name_and_artifact_type(
                plan.input_object_name,
                ObjectLabelsArtifactType,
            )
            .ref()
            .for_plan_type(ArtifactInputPlan)
        )
        for target_name in cls.child_count_object_names(module):
            target_ref = ArtifactSpec.input(
                target_name,
                ObjectLabelsArtifactType,
            ).ref()
            matches = tuple(
                spec
                for spec, declaration in relationship_declarations
                if declaration.projects_parent_child_measurements()
                and declaration.source.for_plan_type(ArtifactInputPlan) == source_ref
                and declaration.target.for_plan_type(ArtifactInputPlan) == target_ref
            )
            if len(matches) > 1:
                raise ValueError(
                    "FilterObjects endpoints select multiple active relationship "
                    f"artifacts: {source_ref!r} -> {target_ref!r}: "
                    f"{tuple(spec.name for spec in matches)!r}."
                )
            if matches:
                inputs.append(matches[0].for_plan_type(ArtifactInputPlan))
        return tuple(inputs)

    @classmethod
    def artifact_contract_outputs(
        cls,
        module,
        *,
        invocation_key,
        step_context,
        artifact_inputs: ArtifactSpecCollection,
    ):
        plan = cls.plan(module)
        return plan.output_artifact_specs(
            module,
            cls.measurement_artifact_name(
                module,
                invocation_key=invocation_key,
                step_context=step_context,
            ),
            artifact_inputs,
            step_context,
            module_type=cls,
        )
