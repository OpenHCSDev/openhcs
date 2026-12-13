"""Relationship backends for CellProfiler-compatible processing."""

from __future__ import annotations
from collections.abc import Callable
from dataclasses import dataclass, replace
from typing import Annotated

from arraypipe.artifacts.payload_kinds import (
    ObjectLabelsArtifactType,
    RelationshipsArtifactType,
)
from arraypipe.artifacts.payload_relations import InputObjectMeasurementSourceRelation
from arraypipe.artifacts.plans import ArtifactInputPlan, ArtifactOutputPlan
from arraypipe.artifacts.specs import ArtifactSpec, ArtifactSpecCollection
from arraypipe.callable.callable_contract import CallableContract
from arraypipe.callable.function_pattern_syntax import FunctionInvocationKey
from arraypipe.callable.invocation_artifacts import ArtifactDeclarationStepContext
from arraypipe.callable.runtime_batch_contracts import SliceIndexRuntimeParameter
from arraypipe.config.pipeline_config import StepSourceBindingsConfig
from arraypipe.equivalence.relationships import (
    GenericRelationshipAggregateFeatureSemantics,
    RelationshipAggregateFeatureContext,
)
from arraypipe.measurements.measurement_declarations import MeasurementStatistic
from arraypipe.measurements.runtime_measurements import RuntimeMeasurementFeatureDeclaration
from arraypipe.object_labels.runtime_relationships import ObjectRelationshipDeclaration
from arraypipe.payload.runtime_identifier import normalize_runtime_identifier
from arraypipe.pipeline.function_contracts import runtime_bound_parameters

from arraypipe.artifacts.relations import (
    ArtifactSpecRelation,
    InputGroupLineageSourceRelation,
    SourceStackLineageSourceRelation,
)
from openhcs.interop.cellprofiler.module_artifact_declarations import (
    MeasurementArtifactOutputModule,
    ObjectArtifactInputModule,
)
from openhcs.interop.cellprofiler.module_object_artifact_declarations import ObjectArtifactOutputModule
from openhcs.interop.cellprofiler.module_object_lineage_declarations import ParentChildLineageArtifactOutputModule
from openhcs.interop.cellprofiler.parser_models import ModuleBlock
from openhcs.interop.cellprofiler.setting_names import (
    SettingNameFamily,
    optional_setting_value,
    required_setting_value,
    setting_values,
)
from openhcs.interop.cellprofiler.settings_binder import (
    SettingToKeywordBinding,
    cellprofiler_enum_setting_parser,
    coerce_cellprofiler_enum,
    parse_cellprofiler_bool,
)
from openhcs.interop.cellprofiler.runtime.primary_image_input_policies import (
    ObjectLabelDrivenPrimaryImageInputPolicy,
)

from openhcs.processing.backends.cellprofiler.relations.relationship_backend import (
    RelateObjectsDistanceMethod,
    _relate_objects_result,
)
from openhcs.processing.backends.cellprofiler.relations.relationships_measurement_rows import (
    RelateObjectsChildMeanFeatureMarker,
    RelateObjectsFeatureDeclarationsMixin,
    RelateObjectsRelationshipMeasurementRows,
)


@dataclass(frozen=True)
class RelateObjectsDistanceParentInputRelation(ArtifactSpecRelation):
    """Mark an object input as a repeated distance-parent role."""

    relation_key = "relate_objects_distance_parent_input"
    target_plan_type = ArtifactInputPlan
    target_artifact_type = ObjectLabelsArtifactType


DistanceMethod = RelateObjectsDistanceMethod


@dataclass(frozen=True, slots=True)
class RelateObjectsChildMeanMeasurementFeature:
    """Nominal identity encoded by a ``Mean_<child>_<feature>`` name."""

    qualified_child_feature_parts: tuple[str, ...]

    def __post_init__(self) -> None:
        if len(self.qualified_child_feature_parts) < 2 or any(
            not isinstance(part, str) or not part
            for part in self.qualified_child_feature_parts
        ):
            raise ValueError(
                "RelateObjects child-mean identity requires child and feature parts."
            )


class RelateObjectsModule(
    RelateObjectsFeatureDeclarationsMixin,
    ObjectLabelDrivenPrimaryImageInputPolicy,
    ObjectArtifactInputModule,
    ObjectArtifactOutputModule,
    ParentChildLineageArtifactOutputModule,
    MeasurementArtifactOutputModule,
):
    module_name = "RelateObjects"
    function_name = "relate_objects"
    function_variants = ("relate_objects_with_saved_children",)
    measurement_category_prefixes = (("children",), ("parent",))
    parent_relationship_type = "Parent"
    child_relationship_type = "Child"

    @classmethod
    def main_flow_output_specs(
        cls,
        main_flow_candidates: tuple[ArtifactSpec, ...],
    ) -> tuple[ArtifactSpec, ...]:
        """Publish the saved-child object set returned in the canonical slot."""

        del cls
        object_outputs = tuple(
            spec
            for spec in main_flow_candidates
            if spec.artifact_type is ObjectLabelsArtifactType
        )
        if len(object_outputs) > 1:
            raise ValueError(
                "RelateObjects declares more than one canonical object output: "
                f"{tuple(spec.ref() for spec in object_outputs)!r}."
            )
        return object_outputs

    distance_setting = SettingNameFamily("Calculate child-parent distances?")
    parent_objects_setting = SettingNameFamily(
        "Select the parent objects", aliases=("Parent objects",)
    )
    child_objects_setting = SettingNameFamily(
        "Select the child objects", aliases=("Child objects",)
    )
    per_parent_means_setting = SettingNameFamily(
        "Calculate per-parent means for all child measurements?"
    )
    other_parent_distances_setting = SettingNameFamily(
        "Calculate distances to other parents?"
    )
    other_parent_objects_setting = SettingNameFamily("Parent name")
    save_children_setting = SettingNameFamily(
        "Do you want to save the children with parents as a new object set?"
    )
    output_object_setting = SettingNameFamily("Name the output object")
    parent_objects_binding = SettingToKeywordBinding.input(
        parent_objects_setting,
        ObjectLabelsArtifactType,
        runtime_parameter_name="parent_labels",
    )
    child_objects_binding = SettingToKeywordBinding.input(
        child_objects_setting,
        ObjectLabelsArtifactType,
        runtime_parameter_name="child_labels",
    )
    other_parent_objects_binding = SettingToKeywordBinding.input(
        other_parent_objects_setting,
        ObjectLabelsArtifactType,
        repeated=True,
    )
    setting_bindings = (
        parent_objects_binding,
        child_objects_binding,
        other_parent_objects_binding,
        SettingToKeywordBinding.output(output_object_setting, ObjectLabelsArtifactType),
        SettingToKeywordBinding(
            distance_setting,
            "calculate_distances",
            cellprofiler_enum_setting_parser(RelateObjectsDistanceMethod),
        ),
        SettingToKeywordBinding(
            per_parent_means_setting,
            "calculate_per_parent_means",
            parse_cellprofiler_bool,
        ),
        SettingToKeywordBinding(
            other_parent_distances_setting,
            "calculate_distances_to_other_parents",
            parse_cellprofiler_bool,
        ),
        SettingToKeywordBinding(
            save_children_setting, "save_children_with_parents", parse_cellprofiler_bool
        ),
    )

    @classmethod
    def primary_image_domain_input_binding(cls) -> SettingToKeywordBinding:
        """Use the child objects as the relationship invocation domain."""

        return cls.child_objects_binding

    @classmethod
    def active_artifact_bindings(
        cls,
        module: ModuleBlock | None = None,
        *,
        invocation_key: FunctionInvocationKey | None = None,
    ) -> tuple[SettingToKeywordBinding, ...]:
        """Expose optional distance parents and saved-child output exactly."""

        bindings = super().active_artifact_bindings(
            module,
            invocation_key=invocation_key,
        )
        if module is None:
            return bindings
        other_parents = cls.other_parent_distances_enabled(module)
        save_children = optional_setting_value(module, cls.save_children_setting)
        save_children = save_children is not None and parse_cellprofiler_bool(
            save_children
        )
        return tuple(
            binding
            for binding in bindings
            if other_parents or binding is not cls.other_parent_objects_binding
            if save_children
            or not (
                binding.require_artifact_plan_type() is ArtifactOutputPlan
                and binding.require_artifact_type() is ObjectLabelsArtifactType
            )
        )

    @classmethod
    def distance_method(
        cls,
        module: ModuleBlock,
    ) -> RelateObjectsDistanceMethod:
        """Return the nominal distance method declared by one module."""

        return coerce_cellprofiler_enum(
            RelateObjectsDistanceMethod,
            required_setting_value(module, cls.distance_setting),
        )

    @classmethod
    def other_parent_distances_enabled(cls, module: ModuleBlock) -> bool:
        """Return whether repeated step-parent distance inputs are active."""

        requested = parse_cellprofiler_bool(
            required_setting_value(
                module,
                cls.other_parent_distances_setting,
            )
        )
        method = cls.distance_method(module)
        return requested and (
            method.calculates_centroid_distance or method.calculates_minimum_distance
        )

    @classmethod
    def relationship_measurement_rows(cls, request):
        """Return RelateObjects relationship rows including distance features."""
        return RelateObjectsRelationshipMeasurementRows(request)

    @classmethod
    def relationship_distance_measurements_apply(
        cls,
        callable_contract: CallableContract,
        relationship_spec: ArtifactSpec,
    ) -> bool:
        """Return whether this is the explicit parent-to-child result."""

        declared_spec = callable_contract.artifact_outputs.by_ref(
            relationship_spec.ref()
        )
        if declared_spec != relationship_spec:
            raise ValueError(
                f"Callable {callable_contract.function_name!r} does not declare "
                f"exact relationship output {relationship_spec.ref()!r}."
            )
        declarations = tuple(
            relation
            for relation in relationship_spec.relations
            if isinstance(relation, ObjectRelationshipDeclaration)
        )
        if len(declarations) != 1:
            raise ValueError(
                f"Callable {callable_contract.function_name!r} relationship output "
                f"{relationship_spec.name!r} requires exactly one "
                "ObjectRelationshipDeclaration."
            )
        return (
            relationship_spec.artifact_type.handle_relationship_distance_measurements_apply(declarations)
        )

    ignored_settings = ()

    @classmethod
    def resolve_function(
        cls,
        module: ModuleBlock,
        *,
        contract: CallableContract,
        source_bindings: StepSourceBindingsConfig,
    ) -> Callable[..., object]:
        """Select the callable whose return ABI matches saved-child topology."""

        del contract, source_bindings
        save_children = optional_setting_value(module, cls.save_children_setting)
        function_name = (
            cls.function_variants[0]
            if save_children is not None and parse_cellprofiler_bool(save_children)
            else str(cls.function_name)
        )
        return cls.require_callable(function_name)

    @classmethod
    def relationship_inputs(
        cls,
        module: ModuleBlock,
        artifact_inputs: ArtifactSpecCollection,
    ) -> tuple[ArtifactSpec, ArtifactSpec]:
        """Return the main relationship endpoints from their setting-owned roles."""

        return (
            artifact_inputs.require_by_name_and_artifact_type(
                required_setting_value(module, cls.parent_objects_setting),
                ObjectLabelsArtifactType,
            ),
            artifact_inputs.require_by_name_and_artifact_type(
                required_setting_value(module, cls.child_objects_setting),
                ObjectLabelsArtifactType,
            ),
        )

    @classmethod
    def other_parent_inputs(
        cls,
        module: ModuleBlock,
        artifact_inputs: ArtifactSpecCollection,
    ) -> tuple[ArtifactSpec, ...]:
        """Return active repeated parents in their declared setting order."""

        if not cls.other_parent_distances_enabled(module):
            return ()
        parent_names = setting_values(module, cls.other_parent_objects_setting)
        if not parent_names:
            raise ValueError(
                "RelateObjects enables distances to other parents but declares "
                f"no {cls.other_parent_objects_setting.canonical!r} setting row."
            )
        return tuple(
            artifact_inputs.require_by_name_and_artifact_type(
                name,
                ObjectLabelsArtifactType,
            )
            for name in parent_names
        )

    @classmethod
    def artifact_contract_inputs(
        cls,
        module,
        *,
        invocation_key,
        step_context,
    ):
        """Add exact relationship inputs supporting each repeated parent role."""

        inputs = ArtifactSpecCollection(
            super().artifact_contract_inputs(
                module,
                invocation_key=invocation_key,
                step_context=step_context,
            )
        )
        main_parent, _child = cls.relationship_inputs(module, inputs)
        other_parents = cls.other_parent_inputs(module, inputs)
        if not other_parents:
            return inputs.specs

        other_parent_refs = frozenset(parent.ref() for parent in other_parents)
        declared_inputs = tuple(
            (
                replace(
                    spec,
                    relations=(
                        *spec.relations,
                        RelateObjectsDistanceParentInputRelation(
                            source=main_parent.ref()
                        ),
                    ),
                )
                if spec.ref() in other_parent_refs
                else spec
            )
            for spec in inputs.specs
        )

        available = ArtifactSpecCollection(
            ArtifactSpecCollection(
                (
                    *step_context.main_flow_artifacts.specs,
                    *step_context.available_artifacts.specs,
                )
            ).unique(conflict_context="RelateObjects step-parent relationship")
        )
        declarations = available.relation_refs(ObjectRelationshipDeclaration)
        supporting_relationships: list[ArtifactSpec] = []
        main_ref = main_parent.ref().for_plan_type(ArtifactInputPlan)
        for other_parent in other_parents:
            other_ref = other_parent.ref().for_plan_type(ArtifactInputPlan)
            matches = tuple(
                spec
                for spec, declaration in declarations
                if declaration.projects_parent_child_measurements()
                and {
                    declaration.source.for_plan_type(ArtifactInputPlan),
                    declaration.target.for_plan_type(ArtifactInputPlan),
                }
                == {main_ref, other_ref}
            )
            if len(matches) != 1:
                raise ValueError(
                    "RelateObjects repeated parent requires exactly one active "
                    "parent-child relationship with the main parent: "
                    f"{main_parent.name!r} <-> {other_parent.name!r}; got "
                    f"{tuple(spec.name for spec in matches)!r}."
                )
            supporting_relationships.append(matches[0].for_plan_type(ArtifactInputPlan))
        return (*declared_inputs, *supporting_relationships)

    @classmethod
    def prior_child_measurement_artifact_inputs(
        cls,
        module: ModuleBlock,
        *,
        step_context: ArtifactDeclarationStepContext,
        child_input: ArtifactSpec,
    ) -> tuple[ArtifactSpec, ...]:
        """Return prior measurement outputs declared against the child objects."""

        enabled = optional_setting_value(module, cls.per_parent_means_setting)
        if enabled is None or not parse_cellprofiler_bool(enabled):
            return ()
        subject = InputObjectMeasurementSourceRelation(child_input.ref())
        return tuple(
            dict.fromkeys(
                subject.input_spec_for_output(producer.spec)
                for producer in step_context.available_artifact_producers
                if subject.matches_output(producer.spec)
            )
        )

    @classmethod
    def finalize_artifact_contract_inputs(
        cls,
        module,
        *,
        invocation_key,
        step_context,
        artifact_inputs: ArtifactSpecCollection,
    ):
        """Run parent labels in the child object's declared invocation group."""

        inputs = ArtifactSpecCollection(
            super().finalize_artifact_contract_inputs(
                module,
                invocation_key=invocation_key,
                step_context=step_context,
                artifact_inputs=artifact_inputs,
            )
        )
        parent_input, child_input = cls.relationship_inputs(module, inputs)
        grouped_parent_refs = frozenset(
            parent.ref()
            for parent in (
                parent_input,
                *cls.other_parent_inputs(module, inputs),
            )
        )
        relationship_inputs = tuple(
            (
                spec.with_group_scope_relation(
                    InputGroupLineageSourceRelation(source=child_input.ref()),
                )
                if spec.ref() in grouped_parent_refs and spec.ref() != child_input.ref()
                else spec
            )
            for spec in inputs.specs
        )
        return (
            *relationship_inputs,
            *cls.prior_child_measurement_artifact_inputs(
                module,
                step_context=step_context,
                child_input=child_input,
            ),
        )

    @classmethod
    def artifact_contract_outputs(
        cls,
        module,
        *,
        invocation_key,
        step_context,
        artifact_inputs: ArtifactSpecCollection,
    ):
        parent_input, child_input = cls.relationship_inputs(module, artifact_inputs)
        parent_relationship = ObjectRelationshipDeclaration(
            source=parent_input.ref(),
            target=child_input.ref(),
            relationship_type=cls.parent_relationship_type,
            source_role="parent",
            target_role="child",
            source_id_field="parent_id",
            target_id_field="child_id",
            producer_module_number=module.module_num,
        )
        child_relationship = ObjectRelationshipDeclaration(
            source=child_input.ref(),
            target=parent_input.ref(),
            relationship_type=cls.child_relationship_type,
            source_role="child",
            target_role="parent",
            source_id_field="child_id",
            target_id_field="parent_id",
            producer_module_number=module.module_num,
        )
        save_children = optional_setting_value(module, cls.save_children_setting)
        output_objects = (
            ArtifactSpec.output(
                required_setting_value(module, cls.output_object_setting),
                ObjectLabelsArtifactType,
                relations=(SourceStackLineageSourceRelation(source=child_input.ref()),),
            )
            if save_children is not None and parse_cellprofiler_bool(save_children)
            else None
        )
        inherited_outputs = super().artifact_contract_outputs(
            module,
            invocation_key=invocation_key,
            step_context=step_context,
            artifact_inputs=artifact_inputs,
        )
        if output_objects is not None:
            # The saved-child binding derives this output too; the module owns it.
            inherited_outputs = cls.outputs_not_redeclared(
                inherited_outputs, (output_objects.ref(),)
            )
        outputs = [
            ArtifactSpec.output(
                parent_relationship.artifact_name(),
                RelationshipsArtifactType,
                relations=(
                    SourceStackLineageSourceRelation(source=child_input.ref()),
                    parent_relationship,
                ),
            ),
            ArtifactSpec.output(
                child_relationship.artifact_name(),
                RelationshipsArtifactType,
                relations=(
                    SourceStackLineageSourceRelation(source=child_input.ref()),
                    child_relationship,
                ),
            ),
            *inherited_outputs,
        ]
        if output_objects is not None:
            outputs.insert(0, output_objects)
            outputs.insert(
                3,
                cls.parent_child_relationship_output_artifact(
                    module,
                    step_context=step_context,
                    parent=child_input,
                    child=output_objects,
                    lineage_source=child_input,
                ),
            )
        return tuple(outputs)


class RelateObjectsChildMeanFeatureDeclaration(RuntimeMeasurementFeatureDeclaration):
    """Parse and render RelateObjects child means at their measurement owner."""

    declaration_key = "relate_objects_child_mean"
    semantic_marker_types = (RelateObjectsChildMeanFeatureMarker,)

    @classmethod
    def from_feature_name(
        cls,
        feature_name: str,
    ) -> RelateObjectsChildMeanMeasurementFeature | None:
        template = RelateObjectsModule.AggregateMeasurementFeature.MEAN_CHILD
        aggregate_prefix, separator, _remainder = template.value.partition("_")
        parts = tuple(feature_name.split("_"))
        if not separator:
            return None
        if (
            len(parts) < 3
            or parts[0] != aggregate_prefix
            or any(not part for part in parts[1:])
        ):
            return None
        return RelateObjectsChildMeanMeasurementFeature(parts[1:])

    @classmethod
    def feature_name(cls, identity: object) -> str:
        if not isinstance(identity, RelateObjectsChildMeanMeasurementFeature):
            raise TypeError(
                f"{cls.__name__}.feature_name requires "
                "RelateObjectsChildMeanMeasurementFeature."
            )
        parts = identity.qualified_child_feature_parts
        return RelateObjectsModule.AggregateMeasurementFeature.MEAN_CHILD.feature_name(
            child_object_name=parts[0],
            child_feature_name="_".join(parts[1:]),
        )


import numpy as np
from arraypipe.memory.decorators import numpy as numpy_decorator
from arraypipe.pipeline.function_contracts import special_inputs


class RelateObjectsDistanceAggregateFeatureSemantics(
    GenericRelationshipAggregateFeatureSemantics
):
    """RelateObjects parent qualification for child-distance aggregates."""

    strategy_key = "relate_objects_parent_qualified_distance"

    @staticmethod
    def _matching_feature(
        context: RelationshipAggregateFeatureContext,
    ) -> RelateObjectsModule.DistanceMeasurementFeature | None:
        return context.dialect.handle_matching_feature(context, RelateObjectsModule)

    def matches(self, context: RelationshipAggregateFeatureContext) -> bool:
        return self._matching_feature(context) is not None

    def required_child_feature_names(
        self,
        context: RelationshipAggregateFeatureContext,
    ) -> tuple[str, ...]:
        feature = self._matching_feature(context)
        assert feature is not None
        return (
            feature.unqualified_feature_name,
            normalize_runtime_identifier(
                feature.feature_name(parent_object_name=context.source_name)
            ),
        )

    def aggregate_feature_name(
        self,
        context: RelationshipAggregateFeatureContext,
        *,
        aggregate: str = MeasurementStatistic.MEAN.value,
    ) -> str:
        feature = self._matching_feature(context)
        assert feature is not None
        return self.target_aggregate_feature_name(
            context.target_name,
            feature.unqualified_feature_name,
            aggregate=aggregate,
        )

    def aggregate_child_feature_name(
        self,
        context: RelationshipAggregateFeatureContext,
    ) -> str:
        feature = self._matching_feature(context)
        assert feature is not None
        return feature.unqualified_feature_name


from openhcs.processing.backends.cellprofiler.shared._backend import (
    BackendProviderInput,
    DEFAULT_CELLPROFILER_BACKEND_SELECTION,
)
from arraypipe.object_labels.runtime_relationships import DirectedObjectRelationshipPayload
from arraypipe.payload.runtime_tabular_values import ColumnarRows
from arraypipe.object_labels.runtime_object_labels import ObjectLabelValue
from arraypipe.callable.processing_contracts import Pure2DContract

ParentObjectLabelsInput = Annotated[
    ObjectLabelValue,
    "Parent-object labels whose regions receive assigned child objects.",
]
ChildObjectLabelsInput = Annotated[
    ObjectLabelValue,
    "Child-object labels to assign to their containing parent regions.",
]


@numpy_decorator(contract=Pure2DContract)
@runtime_bound_parameters(SliceIndexRuntimeParameter)
@special_inputs("parent_labels", "child_labels")
def relate_objects(
    image: np.ndarray,
    parent_labels: ParentObjectLabelsInput,
    child_labels: ChildObjectLabelsInput,
    calculate_distances: RelateObjectsDistanceMethod = RelateObjectsDistanceMethod.BOTH,
    calculate_per_parent_means: bool = False,
    calculate_distances_to_other_parents: bool = False,
    relationship_backend_provider: BackendProviderInput = DEFAULT_CELLPROFILER_BACKEND_SELECTION,
    slice_index: int | None = None,
) -> tuple[
    ObjectLabelValue,
    DirectedObjectRelationshipPayload,
    DirectedObjectRelationshipPayload,
    ColumnarRows,
]:
    """Relate child objects to parents without declaring a saved object set."""

    del calculate_distances_to_other_parents

    result = _relate_objects_result(
        image,
        parent_labels,
        child_labels,
        calculate_distances=calculate_distances,
        calculate_per_parent_means=calculate_per_parent_means,
        save_children_with_parents=False,
        relationship_backend_provider=relationship_backend_provider,
        slice_index=slice_index,
    )
    return (
        result.output_labels,
        result.parent_child_relationship,
        result.child_parent_relationship,
        result.relationship_measurements,
    )


@numpy_decorator(contract=Pure2DContract)
@runtime_bound_parameters(SliceIndexRuntimeParameter)
@special_inputs("parent_labels", "child_labels")
def relate_objects_with_saved_children(
    image: np.ndarray,
    parent_labels: ParentObjectLabelsInput,
    child_labels: ChildObjectLabelsInput,
    calculate_distances: RelateObjectsDistanceMethod = RelateObjectsDistanceMethod.BOTH,
    calculate_per_parent_means: bool = False,
    calculate_distances_to_other_parents: bool = False,
    relationship_backend_provider: BackendProviderInput = DEFAULT_CELLPROFILER_BACKEND_SELECTION,
    slice_index: int | None = None,
) -> tuple[
    ObjectLabelValue,
    DirectedObjectRelationshipPayload,
    DirectedObjectRelationshipPayload,
    DirectedObjectRelationshipPayload,
    ColumnarRows,
]:
    """Relate child objects to parents and emit the saved-child topology."""

    del calculate_distances_to_other_parents

    result = _relate_objects_result(
        image,
        parent_labels,
        child_labels,
        calculate_distances=calculate_distances,
        calculate_per_parent_means=calculate_per_parent_means,
        save_children_with_parents=True,
        relationship_backend_provider=relationship_backend_provider,
        slice_index=slice_index,
    )
    return result.for_result_relate_objects_with_saved_children()

