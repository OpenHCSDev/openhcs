"""Object-filtering semantics for CellProfiler-compatible processing."""

from __future__ import annotations


from arraypipe.artifacts.payload_kinds import ObjectLabelsArtifactType
from arraypipe.artifacts.plans import ArtifactInputPlan, ArtifactSpecRef
from arraypipe.artifacts.relations import GroupLineageSourceRelation
from arraypipe.artifacts.specs import ArtifactSpec, ArtifactSpecCollection
from arraypipe.measurements.runtime_measurements import MeasurementTable
from arraypipe.object_labels.runtime_relationships import (
    ObjectRelationshipDeclaration,
)
from arraypipe.steps.function_runtime import (
    RuntimeCallableArgument,
    RuntimeCallableKwargs,
)

from openhcs.interop.cellprofiler.cellprofiler_literals import (
    cellprofiler_setting_literal,
)
from openhcs.interop.cellprofiler.measurement_lookup import (
    CellProfilerMeasurementFeature,
)
from openhcs.interop.cellprofiler.parser_models import ModuleBlock, ModuleSetting
from openhcs.interop.cellprofiler.runtime.artifact_binding import (
    RuntimeInputBindingRequest,
)
from openhcs.interop.cellprofiler.runtime.object_input_policies import (
    MeasurementTablesRuntimeParameter,
    ObjectLabelsInputBindingMixin,
)
from openhcs.interop.cellprofiler.runtime.object_measurement_vectors import (
    CellProfilerObjectMeasurementVectorBinding,
)
from openhcs.interop.cellprofiler.runtime.primary_image_input_policies import (
    ObjectLabelDrivenPrimaryImageInputPolicy,
)
from openhcs.interop.cellprofiler.runtime.runtime_profile import (
    CellProfilerRuntimeProfileLogger,
)
from openhcs.interop.cellprofiler.setting_names import (
    optional_setting_value,
    setting_names,
)
from openhcs.interop.cellprofiler.settings_binder import SettingToKeywordBinding
from openhcs.interop.cellprofiler_setting_normalization import (
    normalize_cellprofiler_setting_name,
)
from openhcs.processing.backends.cellprofiler.object_analysis.object_filtering_execution import (
    _FilterEnclosingLabelsRuntimeParameter,
    _FilterMeasurementValuesRuntimeParameter,
    _FilterParentChildRelationshipsRuntimeParameter,
)
from openhcs.processing.backends.cellprofiler.object_analysis.object_filtering_plan import (
    FilterObjectsPlanMixin,
    FilterObjectsRemovedObjectSourceRelation,
)


class FilterObjectsModule(
    ObjectLabelsInputBindingMixin,
    ObjectLabelDrivenPrimaryImageInputPolicy,
    FilterObjectsPlanMixin,
):
    """Bind ordered primary/additional object rows for FilterObjects."""

    module_name = "FilterObjects"
    function_name = "filter_objects"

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
        measurement_features = (
            ()
            if raw_measurement_features is None
            else tuple(str(value) for value in raw_measurement_features)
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
        measurement_tables = tuple(
            bound.get(MeasurementTablesRuntimeParameter.require_parameter_name())
            or ()
        )
        measurement_values = bound.get(
            _FilterMeasurementValuesRuntimeParameter.require_parameter_name()
        )
        CellProfilerRuntimeProfileLogger.log_module_profile(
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
