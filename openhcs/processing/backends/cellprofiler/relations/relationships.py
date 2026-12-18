from __future__ import annotations
from arraypipe.object_labels.object_label_variants import ObjectLabelSet
from openhcs.core.boundary_coercion import coerce_sequence, require_instance
"""Relationship backends for CellProfiler-compatible processing."""

from collections.abc import Callable
from dataclasses import dataclass, replace
from typing import Annotated

from arraypipe.array_artifacts.payload_kinds import (
    ObjectLabelsArtifactType,
    RelationshipsArtifactType,
)
from arraypipe.array_artifacts.payload_relations import InputObjectMeasurementSourceRelation
from arraypipe.artifacts.plans import ArtifactInputPlan, ArtifactOutputPlan
from arraypipe.artifacts.specs import ArtifactSpec, ArtifactSpecCollection
from arraypipe.array_callable.callable_contract import CallableContract
from arraypipe.array_callable.function_pattern_syntax import FunctionInvocationKey
from arraypipe.array_callable.invocation_artifacts import ArtifactDeclarationStepContext
from arraypipe.orchestrator.dataset_step_execution import SliceIndexRuntimeParameter
from arraypipe.dataset_sources.source_bindings_config import StepSourceBindingsConfig
from arraypipe.equivalence.relationships import (
    GenericRelationshipAggregateFeatureSemantics,
    RelationshipAggregateFeatureContext,
)
from arraypipe.measurements.measurement_declarations import MeasurementStatistic
from arraypipe.measurements.runtime_measurements import (
    RuntimeMeasurementFeatureDeclaration,
    RuntimeMeasurementFeatureSemanticMarker,
)
from openhcs.interop.cellprofiler.module_measurement_features import FormattingMeasurementFeatureTemplate
from arraypipe.array_artifacts.runtime_relationships import ObjectRelationshipDeclaration
from arraypipe.payload.runtime_identifier import normalize_runtime_identifier
from arraypipe.callable.function_contracts import runtime_bound_parameters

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


@dataclass(frozen=True)
class RelateObjectsDistanceParentInputRelation(ArtifactSpecRelation):
    """Mark an object input as a repeated distance-parent role."""

    relation_key = "relate_objects_distance_parent_input"
    target_plan_type = ArtifactInputPlan
    target_artifact_type = ObjectLabelsArtifactType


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


class RelateObjectsChildMeanFeatureMarker(RuntimeMeasurementFeatureSemanticMarker):
    """Semantic marker for a RelateObjects aggregate over child measurements."""


class RelateObjectsModule(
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
    def aggregates_child_measurement_feature(cls, feature_name: str) -> bool:
        """Return whether CellProfiler derives a per-parent mean for this feature."""

        if RuntimeMeasurementFeatureDeclaration.feature_has_semantic_marker(
            feature_name,
            DirectParentReferenceFeatureMarker,
        ):
            return False
        return not RuntimeMeasurementFeatureDeclaration.feature_has_semantic_marker(
            feature_name,
            RelateObjectsChildMeanFeatureMarker,
        )

    class DistanceMeasurementFeature(FormattingMeasurementFeatureTemplate):
        """Parent-qualified distance features emitted by RelateObjects."""

        DISTANCE_CENTROID = ("Distance_Centroid_{parent_object_name}", float)
        DISTANCE_MINIMUM = ("Distance_Minimum_{parent_object_name}", float)

        @classmethod
        def database_measurement_dtype(cls) -> type[object]:
            """Match CellProfiler's integer SQLite declaration for distances."""

            return int

        @property
        def unqualified_feature_name(self) -> str:
            """Return this declaration's parent-neutral feature identity."""

            suffix = "_{parent_object_name}"
            if not self.value.endswith(suffix):
                raise ValueError(
                    f"{type(self).__name__}.{self.name} must end with {suffix!r}."
                )
            return normalize_runtime_identifier(self.value.removesuffix(suffix))

        @classmethod
        def matching_feature(
            cls,
            feature_name: str,
            *,
            parent_object_name: str,
        ) -> RelateObjectsModule.DistanceMeasurementFeature | None:
            """Resolve a raw or parent-qualified name to its declaration."""

            normalized_feature_name = normalize_runtime_identifier(feature_name)
            normalized_parent_name = normalize_runtime_identifier(parent_object_name)
            matching = tuple(
                feature
                for feature in cls
                if normalized_feature_name
                in (
                    feature.unqualified_feature_name,
                    normalize_runtime_identifier(
                        feature.feature_name(parent_object_name=normalized_parent_name)
                    ),
                )
            )
            if len(matching) > 1:
                raise ValueError(
                    "RelateObjects distance declarations overlap for feature "
                    f"{feature_name!r}."
                )
            return matching[0] if matching else None

    class AggregateMeasurementFeature(FormattingMeasurementFeatureTemplate):
        """Per-parent aggregate features emitted by RelateObjects."""

        MEAN_CHILD = ("Mean_{child_object_name}_{child_feature_name}", float)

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
from arraypipe.callable.function_contracts import special_inputs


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
from arraypipe.array_artifacts.runtime_relationships import DirectedObjectRelationshipPayload
from arraypipe.payload.runtime_tabular_values import ColumnarRows
from arraypipe.object_labels.runtime_object_labels import ObjectLabelValue
from arraypipe.array_callable.processing_contracts import Pure2DContract

from arraypipe.array_artifacts.payload_kinds import (
    ObjectLabelsArtifactType,
    ObjectLineageArtifactType,
)
from arraypipe.callable.runtime_batch_executors import runtime_callable_defaults
from arraypipe.measurements.concatenated_columnar_rows import ConcatenatedColumnarRows
from arraypipe.measurements.measurement_sparse_columnar_rows import (
    MeasurementSparseColumnarRows,
)
from arraypipe.measurements.runtime_measurements import (
    MeasurementRowAxisField,
    RuntimeMeasurementFeatureDeclaration,
)
from arraypipe.array_artifacts.runtime_relationships import (
    DirectParentReferenceFeatureMarker,
    ObjectRelationship,
)
from arraypipe.util.field_spec import FieldSpec
from arraypipe.payload.runtime_slice_alignment import RuntimeSliceAlignedValues
from openhcs.interop.cellprofiler.module_declarations import CellProfilerModule
from openhcs.processing.backends.cellprofiler.relations.relationship_backend import (
    RelateObjectsDistanceMethod,
)
from openhcs.interop.cellprofiler.measurement_dialect import CELLPROFILER_MEASUREMENT_DIALECT
from openhcs.interop.cellprofiler.database_column_mapping import CellProfilerObjectCoreMeasurementFeature
from arraypipe.measurements.measurement_feature_queries import ColumnarMeasurementTableSchema
from arraypipe.measurements.measurement_feature_queries import MeasurementAxisValueProjection
from arraypipe.measurements.measurement_feature_queries import MeasurementFeatureQuery
from arraypipe.measurements.measurement_feature_queries import MeasurementFeatureValueIndex
from arraypipe.measurements.runtime_measurements import MeasurementRowValueField
from arraypipe.measurements.runtime_measurements import MeasurementTable
from openhcs.interop.cellprofiler.runtime.object_location_measurement_rows import ObjectLocationMeasurementRows
from openhcs.processing.backends.cellprofiler.relations.relationship_backend import ObjectRelationshipBackendStrategy
from openhcs.interop.cellprofiler.runtime.relationship_measurement_rows import RelationshipMeasurementRows
from arraypipe.array_steps.function_runtime import RuntimeCallableArgument
from arraypipe.array_artifacts.payload_kinds import SourcePlaneIdentitySequenceAlignment
from arraypipe.source.source_spatial_domain_adapters import SourceSpatialDomainAdapter
from openhcs.interop.cellprofiler.measurement_dialect import cellprofiler_dialect_for_measurement_owner
from arraypipe.measurements.runtime_measurements import measurement_axis_integer_domain
from arraypipe.measurements.runtime_measurements import measurement_axis_integer_value
from arraypipe.measurements.measurement_row_values import measurement_object_label
from arraypipe.payload.runtime_tabular_values import measurement_row_mapping

class RelateObjectsRelationshipMeasurementRows(RelationshipMeasurementRows):
    """RelateObjects additionally projects configured child-parent distances."""

    @classmethod
    def _centroid_distance_feature(cls, parent_object_name: str) -> tuple[str, FieldSpec]:
        feature = RelateObjectsModule.DistanceMeasurementFeature.DISTANCE_CENTROID
        feature_name = feature.feature_name(parent_object_name=parent_object_name)
        return feature_name, feature.field_spec(feature_name, required=True)

    @classmethod
    def _minimum_distance_feature(cls, parent_object_name: str) -> tuple[str, FieldSpec]:
        feature = RelateObjectsModule.DistanceMeasurementFeature.DISTANCE_MINIMUM
        feature_name = feature.feature_name(parent_object_name=parent_object_name)
        return feature_name, feature.field_spec(feature_name, required=True)

    @classmethod
    def _mean_child_feature(
        cls,
        *,
        child_object_name: str,
        child_feature_name: str,
    ) -> tuple[str, FieldSpec]:
        feature = RelateObjectsModule.AggregateMeasurementFeature.MEAN_CHILD
        feature_name = feature.feature_name(
            child_object_name=child_object_name,
            child_feature_name=child_feature_name,
        )
        return feature_name, feature.field_spec(feature_name, required=False)

    @classmethod
    def _mean_child_field_spec(cls, mean_feature_name: str) -> FieldSpec:
        return RelateObjectsModule.AggregateMeasurementFeature.MEAN_CHILD.field_spec(
            mean_feature_name,
            required=False,
        )

    @classmethod
    def _aggregates_child_measurement_feature(cls, feature_name: str) -> bool:
        return RelateObjectsModule.aggregates_child_measurement_feature(
            feature_name
        )

    def rows(self) -> ColumnarRows:
        row_batches: list[ColumnarRows] = [super().rows()]
        callable_contract = self.request.callable_contract
        module_type = CellProfilerModule.require_callable_contract_owner(
            callable_contract
        )
        declared_artifacts = callable_contract.artifact_specs
        for relationship_spec, declaration, payload in self.output_entries():
            if not module_type.relationship_distance_measurements_apply(
                callable_contract,
                relationship_spec,
            ):
                continue
            parent_spec = declared_artifacts.by_ref(declaration.source)
            child_spec = declared_artifacts.by_ref(declaration.target)
            if parent_spec is None or child_spec is None:
                raise ValueError(
                    f"Callable {callable_contract.function_name!r} relationship "
                    f"output {relationship_spec.name!r} references undeclared "
                    f"endpoints {declaration.source!r}, {declaration.target!r}."
                )
            if self.per_parent_means_enabled():
                row_batches.append(
                    self._parent_mean_upstream_measurement_rows(
                        parent_spec=parent_spec,
                        child_spec=child_spec,
                        payload=payload,
                    )
                )
            row_batches.append(
                self.distance_rows(
                    parent_spec=parent_spec,
                    child_spec=child_spec,
                    payload=payload,
                )
            )
            for (
                other_parent,
                supporting_relationship,
                supporting_declaration,
            ) in self.other_parent_relationship_inputs(
                callable_contract,
                main_parent_spec=parent_spec,
                child_spec=child_spec,
            ):
                other_parent_payload = self.compose_other_parent_payload(
                    main_parent_spec=parent_spec,
                    main_payload=payload,
                    other_parent_spec=other_parent,
                    supporting_relationship_spec=supporting_relationship,
                    supporting_declaration=supporting_declaration,
                )
                row_batches.append(
                    self.distance_rows(
                        parent_spec=other_parent,
                        child_spec=child_spec,
                        payload=other_parent_payload,
                        parent_mean_spec=parent_spec,
                        parent_mean_payload=payload,
                    )
                )
        return ConcatenatedColumnarRows(tuple(row_batches))

    @staticmethod
    def other_parent_relationship_inputs(
        callable_contract: CallableContract,
        *,
        main_parent_spec: ArtifactSpec,
        child_spec: ArtifactSpec,
    ) -> tuple[tuple[ArtifactSpec, ArtifactSpec, ObjectRelationshipDeclaration], ...]:
        """Return each repeated parent with its exact supporting relationship."""

        endpoint_refs = {main_parent_spec.ref(), child_spec.ref()}
        other_parents = tuple(
            spec
            for spec in callable_contract.artifact_inputs.of_artifact_type(
                ObjectLabelsArtifactType
            )
            if spec.ref() not in endpoint_refs
        )
        relationship_inputs = tuple(
            (spec, require_instance(decl, ObjectRelationshipDeclaration))
            for spec, decl in callable_contract.artifact_inputs.relation_refs(
                ObjectRelationshipDeclaration
            )
        )
        resolved: list[
            tuple[ArtifactSpec, ArtifactSpec, ObjectRelationshipDeclaration]
        ] = []
        for other_parent in other_parents:
            matches = tuple(
                (spec, declaration)
                for spec, declaration in relationship_inputs
                if declaration.projects_parent_child_measurements()
                and {declaration.source, declaration.target}
                == {main_parent_spec.ref(), other_parent.ref()}
            )
            if len(matches) != 1:
                raise ValueError(
                    "RelateObjects active repeated parent requires one exact "
                    "supporting relationship input: "
                    f"{main_parent_spec.name!r} <-> {other_parent.name!r}; got "
                    f"{tuple(spec.name for spec, _declaration in matches)!r}."
                )
            supporting_spec, supporting_declaration = matches[0]
            resolved.append((other_parent, supporting_spec, supporting_declaration))
        return tuple(resolved)

    def compose_other_parent_payload(
        self,
        *,
        main_parent_spec: ArtifactSpec,
        main_payload: ObjectRelationship,
        other_parent_spec: ArtifactSpec,
        supporting_relationship_spec: ArtifactSpec,
        supporting_declaration: ObjectRelationshipDeclaration,
    ) -> DirectedObjectRelationshipPayload:
        """Compose child-to-main and main-to-step-parent declarations exactly."""

        sup_type = supporting_relationship_spec.artifact_type
        if not (isinstance(sup_type, type) and issubclass(sup_type, ObjectLineageArtifactType)):
            raise TypeError(f"Expected ObjectLineageArtifactType subclass, got {sup_type!r}")
        supporting_value = self.request.adapter.get_relationship(
            supporting_relationship_spec.name,
            artifact_type=sup_type,
        )
        main_slices, main_slice_count = self.relationship_pairs_by_slice(main_payload)
        supporting_slices, supporting_slice_count = self.relationship_pairs_by_slice(
            supporting_value
        )
        if (
            main_slice_count is not None
            and supporting_slice_count is not None
            and main_slice_count != supporting_slice_count
        ):
            raise ValueError(
                "RelateObjects repeated-parent relationship axis does not align "
                f"with the main relationship: {supporting_slice_count} != "
                f"{main_slice_count}."
            )
        if tuple(main_slices) != tuple(supporting_slices):
            raise ValueError(
                "RelateObjects repeated-parent relationship slices do not align "
                f"with the main relationship: {tuple(supporting_slices)!r} != "
                f"{tuple(main_slices)!r}."
            )

        main_ref = main_parent_spec.ref()
        other_ref = other_parent_spec.ref()
        parent_ids: list[int] = []
        child_ids: list[int] = []
        slice_indices: list[int] = []
        for slice_index, main_pairs in main_slices.items():
            step_parent_by_main: dict[int, int] = {}
            for source_id, target_id in supporting_slices[slice_index]:
                if (
                    supporting_declaration.source == other_ref
                    and supporting_declaration.target == main_ref
                ):
                    step_parent_by_main[int(target_id)] = int(source_id)
                elif (
                    supporting_declaration.source == main_ref
                    and supporting_declaration.target == other_ref
                ):
                    step_parent_by_main[int(source_id)] = int(target_id)
                else:
                    raise ValueError(
                        "RelateObjects supporting relationship declaration does not "
                        "match its repeated-parent endpoints."
                    )
            for main_parent_id, child_id in main_pairs:
                other_parent_id = step_parent_by_main.get(int(main_parent_id), 0)
                if other_parent_id <= 0:
                    continue
                parent_ids.append(other_parent_id)
                child_ids.append(int(child_id))
                if slice_index is not None:
                    slice_indices.append(slice_index)
        return DirectedObjectRelationshipPayload(
            source_ids=tuple(parent_ids),
            target_ids=tuple(child_ids),
            slice_indices=tuple(slice_indices),
            slice_count=main_slice_count,
        )

    @staticmethod
    def relationship_pairs_by_slice(
        value: ObjectRelationship | RuntimeSliceAlignedValues[ObjectRelationship],
    ) -> tuple[
        dict[int | None, tuple[tuple[int, int], ...]],
        int | None,
    ]:
        """Project one exact relationship value into ordered per-slice pairs."""

        return value.handle_relationship_pairs_by_slice()

    def distance_rows(
        self,
        *,
        parent_spec: ArtifactSpec,
        child_spec: ArtifactSpec,
        payload: ObjectRelationship | DirectedObjectRelationshipPayload,
        parent_mean_spec: ArtifactSpec | None = None,
        parent_mean_payload: ObjectRelationship | None = None,
    ) -> ColumnarRows:
        if not self.distance_measurements_declared():
            return MeasurementSparseColumnarRows.from_rows((), fields=())
        directed_payload = (
            payload.handle_distance_rows()
        )
        sliced_pairs = directed_payload.runtime_slice_pairs()
        parent_mean_slices = (
            None
            if parent_mean_payload is None
            else parent_mean_payload.payload.runtime_slice_pairs()
        )
        parent_mean_pairs_by_slice: dict[int | None, tuple[tuple[int, int], ...]]
        if parent_mean_payload is None:
            parent_mean_pairs_by_slice = {}
        elif parent_mean_slices is None:
            parent_mean_pairs_by_slice = {
                None: tuple(
                    zip(
                        parent_mean_payload.payload.source_ids,
                        parent_mean_payload.payload.target_ids,
                        strict=True,
                    )
                )
            }
        else:
            parent_mean_pairs_by_slice = dict(parent_mean_slices)
        if sliced_pairs is not None:
            slice_count = len(sliced_pairs)
            row_batches: list[ColumnarRows] = []
            for slice_index, pairs in sliced_pairs:
                row_batches.append(
                    self.distance_rows_for_slice(
                        parent_spec=parent_spec,
                        child_spec=child_spec,
                        pairs=pairs,
                        slice_index=slice_index,
                        slice_count=slice_count,
                        parent_mean_spec=parent_mean_spec,
                        parent_mean_pairs=parent_mean_pairs_by_slice.get(slice_index),
                    )
                )
            return ConcatenatedColumnarRows(tuple(row_batches))
        unsliced_parent_mean_pairs = (
            None
            if parent_mean_payload is None
            else parent_mean_pairs_by_slice.get(None)
        )
        return self.distance_rows_unsliced(
            parent_spec=parent_spec,
            child_spec=child_spec,
            pairs=tuple(
                (
                    (int(parent_id), int(child_id))
                    for parent_id, child_id in zip(
                        directed_payload.source_ids,
                        directed_payload.target_ids,
                        strict=True,
                    )
                )
            ),
            parent_mean_spec=parent_mean_spec,
            parent_mean_pairs=unsliced_parent_mean_pairs,
        )

    def distance_method(self) -> RelateObjectsDistanceMethod:
        callable_contract = self.request.callable_contract
        module_type = CellProfilerModule.require_callable_contract_owner(
            callable_contract
        )
        func = module_type.require_callable(callable_contract.function_name)
        call_kwargs = {
            **runtime_callable_defaults(func),
            **self.request.kwargs,
        }
        return require_instance(call_kwargs["calculate_distances"], RelateObjectsDistanceMethod)

    def distance_measurements_declared(self) -> bool:
        distance_method = self.distance_method()
        return bool(
            distance_method.calculates_centroid_distance
            or distance_method.calculates_minimum_distance
        )

    def per_parent_means_enabled(self) -> bool:
        value = (
            self.request.kwargs["calculate_per_parent_means"]
            if "calculate_per_parent_means" in self.request.kwargs
            else False
        )
        return bool(value)

    def distance_rows_for_slice(
        self,
        *,
        parent_spec: ArtifactSpec,
        child_spec: ArtifactSpec,
        pairs: tuple[tuple[int, int], ...],
        slice_index: int,
        slice_count: int,
        parent_mean_spec: ArtifactSpec | None = None,
        parent_mean_pairs: tuple[tuple[int, int], ...] | None = None,
    ) -> ColumnarRows:
        if not pairs:
            return MeasurementSparseColumnarRows.from_rows((), fields=())
        return self._distance_rows_from_label_planes(
            parent_spec=parent_spec,
            child_spec=child_spec,
            parent_labels=self.object_labels(
                parent_spec, slice_index=slice_index, slice_count=slice_count
            ),
            child_labels=self.object_labels(
                child_spec, slice_index=slice_index, slice_count=slice_count
            ),
            pairs=pairs,
            slice_axis_fields=((MeasurementRowAxisField.SLICE_INDEX.value, slice_index),),
            parent_mean_spec=parent_mean_spec,
            parent_mean_pairs=parent_mean_pairs,
        )

    def distance_rows_unsliced(
        self,
        *,
        parent_spec: ArtifactSpec,
        child_spec: ArtifactSpec,
        pairs: tuple[tuple[int, int], ...],
        parent_mean_spec: ArtifactSpec | None = None,
        parent_mean_pairs: tuple[tuple[int, int], ...] | None = None,
    ) -> ColumnarRows:
        if not pairs:
            return MeasurementSparseColumnarRows.from_rows((), fields=())
        return self._distance_rows_from_label_planes(
            parent_spec=parent_spec,
            child_spec=child_spec,
            parent_labels=self.object_labels(
                parent_spec, slice_index=None, slice_count=None
            ),
            child_labels=self.object_labels(
                child_spec, slice_index=None, slice_count=None
            ),
            pairs=pairs,
            slice_axis_fields=(),
            parent_mean_spec=parent_mean_spec,
            parent_mean_pairs=parent_mean_pairs,
        )

    def _distance_rows_from_label_planes(
        self,
        *,
        parent_spec: ArtifactSpec,
        child_spec: ArtifactSpec,
        parent_labels: RuntimeCallableArgument,
        child_labels: RuntimeCallableArgument,
        pairs: tuple[tuple[int, int], ...],
        slice_axis_fields: tuple[tuple[str, int], ...],
        parent_mean_spec: ArtifactSpec | None = None,
        parent_mean_pairs: tuple[tuple[int, int], ...] | None = None,
    ) -> ColumnarRows:
        (aligned_parent, aligned_child), _adapters = (
            SourceSpatialDomainAdapter.aligned_values((parent_labels, child_labels))
        )
        parent_array = np.asarray(aligned_parent, dtype=np.int32)
        child_array = np.asarray(aligned_child, dtype=np.int32)
        if parent_array.ndim != 2 or child_array.ndim != 2:
            raise ValueError(
                "RelateObjects distance rows require runtime-projected 2-D label planes."
            )
        parent_count = 0
        if child_array.size:
            parent_count = int(child_array.max())
        parents_of = np.zeros(parent_count, dtype=np.int32)
        for parent_id, child_id in pairs:
            if 0 < child_id <= len(parents_of):
                parents_of[child_id - 1] = parent_id
        backend = ObjectRelationshipBackendStrategy.for_memory_type()
        method = self.distance_method()
        centroid_distances = (
            backend.centroid_distances(parent_array, child_array, parents_of)
            if method.calculates_centroid_distance
            else None
        )
        minimum_distances = (
            backend.minimum_distances(parent_array, child_array, parents_of)
            if method.calculates_minimum_distance
            else None
        )
        centroid_feature, centroid_field_spec = (
            self._centroid_distance_feature(parent_spec.name)
            if centroid_distances is not None
            else (None, None)
        )
        minimum_feature, minimum_field_spec = (
            self._minimum_distance_feature(parent_spec.name)
            if minimum_distances is not None
            else (None, None)
        )
        slice_row_fields = dict(slice_axis_fields)
        slice_field_specs = tuple(
            FieldSpec(field_name, int) for field_name, _value in slice_axis_fields
        )
        child_distance_rows = MeasurementSparseColumnarRows.from_rows(
            tuple(
                {
                    MeasurementRowAxisField.OBJECT_NAME.value: child_spec.name,
                    MeasurementRowAxisField.OBJECT_LABEL.value: child_id,
                    **slice_row_fields,
                    **(
                        {}
                        if centroid_feature is None or centroid_distances is None
                        else {centroid_feature: float(centroid_distances[child_id - 1])}
                    ),
                    **(
                        {}
                        if minimum_feature is None or minimum_distances is None
                        else {minimum_feature: float(minimum_distances[child_id - 1])}
                    ),
                }
                for _parent_id, child_id in pairs
                if 0 < child_id <= len(parents_of)
            ),
            fields=(
                FieldSpec(MeasurementRowAxisField.OBJECT_NAME.value, str),
                FieldSpec(MeasurementRowAxisField.OBJECT_LABEL.value, int),
                *slice_field_specs,
                *(
                    ()
                    if centroid_field_spec is None
                    else (centroid_field_spec,)
                ),
                *(
                    ()
                    if minimum_field_spec is None
                    else (minimum_field_spec,)
                ),
            ),
        )
        if not self.per_parent_means_enabled():
            return child_distance_rows
        return ConcatenatedColumnarRows(
            (
                child_distance_rows,
                self._parent_mean_distance_rows(
                    parent_object_name=(parent_mean_spec or parent_spec).name,
                    child_object_name=child_spec.name,
                    centroid_child_feature_name=centroid_feature,
                    minimum_child_feature_name=minimum_feature,
                    pairs=(pairs if parent_mean_pairs is None else parent_mean_pairs),
                    centroid_distances=centroid_distances,
                    minimum_distances=minimum_distances,
                    slice_axis_fields=slice_axis_fields,
                ),
            )
        )

    def _parent_mean_distance_rows(
        self,
        *,
        parent_object_name: str,
        child_object_name: str,
        centroid_child_feature_name: str | None,
        minimum_child_feature_name: str | None,
        pairs: tuple[tuple[int, int], ...],
        centroid_distances: np.ndarray | None,
        minimum_distances: np.ndarray | None,
        slice_axis_fields: tuple[tuple[str, int], ...],
    ) -> MeasurementSparseColumnarRows:
        feature_values = tuple(
            (feature_name, values)
            for feature_name, values in (
                (centroid_child_feature_name, centroid_distances),
                (minimum_child_feature_name, minimum_distances),
            )
            if feature_name is not None and values is not None
        )
        distances_by_parent: dict[int, dict[str, list[float]]] = {}
        for parent_id, child_id in pairs:
            if child_id <= 0:
                continue
            for feature_name, values in feature_values:
                if child_id > len(values):
                    continue
                distances_by_parent.setdefault(parent_id, {}).setdefault(
                    feature_name,
                    [],
                ).append(float(values[child_id - 1]))
        mean_features = tuple(
            (
                feature_name,
                *self._mean_child_feature(
                    child_object_name=child_object_name,
                    child_feature_name=feature_name,
                ),
            )
            for feature_name, _values in feature_values
        )
        slice_index_row = dict(slice_axis_fields)
        slice_index_fields = tuple(
            FieldSpec(field_name, int) for field_name, _value in slice_axis_fields
        )
        rows = tuple(
            {
                MeasurementRowAxisField.OBJECT_NAME.value: parent_object_name,
                MeasurementRowAxisField.OBJECT_LABEL.value: parent_id,
                **slice_index_row,
                **{
                    mean_feature: float(np.mean(distances[child_feature]))
                    for child_feature, mean_feature, _field_spec in mean_features
                    if distances.get(child_feature)
                },
            }
            for parent_id, distances in sorted(distances_by_parent.items())
            if distances
        )
        return MeasurementSparseColumnarRows.from_rows(
            rows,
            fields=(
                FieldSpec(MeasurementRowAxisField.OBJECT_NAME.value, str),
                FieldSpec(MeasurementRowAxisField.OBJECT_LABEL.value, int),
                *slice_index_fields,
                *(field_spec for _child_feature, _mean_feature, field_spec in mean_features),
            ),
        )

    def _parent_mean_upstream_measurement_rows(
        self,
        *,
        parent_spec: ArtifactSpec,
        child_spec: ArtifactSpec,
        payload: ObjectRelationship,
    ) -> MeasurementSparseColumnarRows:
        """Return CellProfiler per-parent means over prior child measurements."""
        indexes_by_slice = self._upstream_child_feature_indexes(child_spec)
        if not indexes_by_slice:
            return MeasurementSparseColumnarRows.from_rows((), fields=())
        sliced_pairs = payload.payload.runtime_slice_pairs()
        relationship_slices = (
            sliced_pairs
            if sliced_pairs is not None
            else (
                (
                    None,
                    tuple(
                        zip(
                            payload.payload.source_ids,
                            payload.payload.target_ids,
                            strict=True,
                        )
                    ),
                ),
            )
        )
        rows: list[dict[str, object]] = []
        fields: list[FieldSpec] = [
            FieldSpec(MeasurementRowAxisField.OBJECT_NAME.value, str),
            FieldSpec(MeasurementRowAxisField.OBJECT_LABEL.value, int),
        ]
        if sliced_pairs is not None:
            fields.append(FieldSpec(MeasurementRowAxisField.SLICE_INDEX.value, int))
        for slice_index, pairs in relationship_slices:
            value_slice_index = 0 if slice_index is None else slice_index
            children_by_parent: dict[int, list[int]] = {}
            for parent_id, child_id in pairs:
                if int(parent_id) > 0:
                    children_by_parent.setdefault(int(parent_id), []).append(
                        int(child_id)
                    )
            means_by_parent: dict[int, dict[str, float]] = {}
            for feature_name, feature_index in sorted(
                indexes_by_slice.get(value_slice_index, {}).items()
            ):
                values_by_label = feature_index.values_by_label
                mean_feature, _field_spec = self._mean_child_feature(
                    child_object_name=child_spec.name,
                    child_feature_name=feature_name,
                )
                for parent_id, child_ids in children_by_parent.items():
                    values = np.fromiter(
                        (
                            values_by_label[child_id]
                            for child_id in child_ids
                            if child_id in values_by_label
                        ),
                        dtype=float,
                    )
                    if values.size:
                        means_by_parent.setdefault(parent_id, {})[mean_feature] = float(
                            np.mean(values)
                        )
            for parent_id, means in sorted(means_by_parent.items()):
                rows.append(
                    {
                        MeasurementRowAxisField.OBJECT_NAME.value: parent_spec.name,
                        MeasurementRowAxisField.OBJECT_LABEL.value: parent_id,
                        **(
                            {}
                            if slice_index is None
                            else {
                                MeasurementRowAxisField.SLICE_INDEX.value: slice_index
                            }
                        ),
                        **means,
                    }
                )
                fields.extend(
                    self._mean_child_field_spec(feature_name)
                    for feature_name in means
                )
        return MeasurementSparseColumnarRows.from_rows(
            rows,
            fields=FieldSpec.merge_exact(
                (fields,),
                context="RelateObjects upstream mean fields",
            ),
        )

    def _upstream_child_feature_indexes(
        self,
        child_spec: ArtifactSpec,
    ) -> dict[int, dict[str, MeasurementFeatureValueIndex]]:
        """Index upstream features once on the relationship's declared plane axis."""
        declared_tables: list[MeasurementTable] = []
        for spec in self.request.callable_contract.artifact_inputs.specs:
            declared_tables.extend(
                require_instance(tbl, MeasurementTable)
                for tbl in coerce_sequence(
                    spec.artifact_type.declared_measurement_tables(
                        spec, self.request.adapter
                    )
                )
            )
        tables = ColumnarMeasurementTableSchema.tables_for_object(
            tuple(declared_tables), child_spec.name
        )
        raw_child_labels = self.request.declared_artifact_value(child_spec)
        if not isinstance(raw_child_labels, ObjectLabelValue):
            raise TypeError(f"Expected ObjectLabelValue, got {type(raw_child_labels).__name__}")
        child_labels: ObjectLabelValue = raw_child_labels
        core_rows = ObjectLocationMeasurementRows(
            child_labels,
            child_spec.name,
        )
        indexes_by_slice: dict[int, dict[str, MeasurementFeatureValueIndex]] = {}
        for raw_row in core_rows.rows().iter_row_mappings():
            row = measurement_row_mapping(raw_row)
            slice_index = measurement_axis_integer_value(
                row[MeasurementRowAxisField.SLICE_INDEX.value],
                MeasurementRowAxisField.SLICE_INDEX,
            )
            object_label = measurement_object_label(row)
            if slice_index is None or object_label is None:
                raise ValueError(
                    "CellProfiler core object rows require slice and object-label "
                    "identity."
                )
            feature_name = str(row[MeasurementRowAxisField.FEATURE_NAME.value])
            indexes = indexes_by_slice.setdefault(slice_index, {})
            if feature_name not in indexes:
                indexes[feature_name] = MeasurementFeatureValueIndex()
            indexes[feature_name].add_labeled(
                object_label, row[MeasurementRowValueField.RESULT_VALUE.value]
            )

        plane_domains = core_rows.label_plane_domains()
        child_scope = child_labels.object_label_domain().scope
        for slice_index, _plane_domain in enumerate(plane_domains):
            object_numbers = child_scope.child_object_numbers_by_label_id(
                self,
                child_spec,
                slice_index=slice_index,
                slice_count=len(plane_domains),
            )
            indexes = indexes_by_slice.setdefault(slice_index, {})
            feature_name = CellProfilerObjectCoreMeasurementFeature.OBJECT_NUMBER.value
            if feature_name not in indexes:
                indexes[feature_name] = MeasurementFeatureValueIndex()
            for object_label, object_number in object_numbers.items():
                indexes[feature_name].add_labeled(object_label, object_number)

        if not tables:
            return indexes_by_slice
        identity_policy = (
            self.request.adapter.request.context.source_image_set_identity_policy
        )
        child_axis = child_labels.metadata.source_provenance.image_set_axis(
            identity_policy
        )
        if not child_axis:
            raise ValueError(
                f"RelateObjects child measurements for {child_spec.name!r} require "
                "source-addressable object-label planes."
            )

        row_axis = MeasurementRowAxisField.SLICE_INDEX
        for table in tables:
            semantics = ColumnarMeasurementTableSchema.from_table(table)
            table_axis = table.source_provenance.image_set_axis(identity_policy)
            if not table_axis:
                raise ValueError(
                    "RelateObjects upstream measurement tables require complete "
                    "source image-set identity."
                )
            aligned_axis = SourcePlaneIdentitySequenceAlignment(
                table_axis,
                child_axis,
            ).target_indexes_for_image_planes()
            if aligned_axis is None:
                raise ValueError(
                    f"RelateObjects measurement table {table.name!r} does not align "
                    f"to child object planes for {child_spec.name!r}."
                )
            aggregate_features = tuple(
                sorted(
                    feature_name
                    for feature_name in semantics.feature_names()
                    if self._aggregates_child_measurement_feature(feature_name)
                )
            )
            row_axis_values = (
                table.rows.column_values(row_axis.value)
                if row_axis.value in {field.name for field in table.rows.fields}
                else None
            )
            local_slice_indexes = (
                ()
                if row_axis_values is None
                else measurement_axis_integer_domain(row_axis_values, row_axis)
            )
            slice_projections: tuple[tuple[int, int, np.ndarray | None], ...]
            if row_axis_values is None or not local_slice_indexes:
                if len(aligned_axis) != 1:
                    raise ValueError(
                        f"RelateObjects measurement table {table.name!r} has "
                        "multi-plane source identity but axisless object rows."
                    )
                slice_projections = ((0, aligned_axis[0], None),)
            else:
                if len(aligned_axis) != 1 and any(
                    measurement_axis_integer_value(value, row_axis) is None
                    for value in row_axis_values
                ):
                    raise ValueError(
                        f"RelateObjects measurement table {table.name!r} has "
                        "multi-plane source identity but axisless object rows."
                    )
                invalid_slice_indexes = tuple(
                    slice_index
                    for slice_index in local_slice_indexes
                    if slice_index >= len(aligned_axis)
                )
                if invalid_slice_indexes:
                    raise ValueError(
                        f"RelateObjects measurement table {table.name!r} row axes "
                        f"{invalid_slice_indexes!r} exceed its source axis of "
                        f"{len(aligned_axis)} plane(s)."
                    )
                slice_projections = tuple(
                    (
                        local_slice_index,
                        aligned_axis[local_slice_index],
                        MeasurementAxisValueProjection(
                            row_axis,
                            local_slice_index,
                        ).mask(row_axis_values),
                    )
                    for local_slice_index in local_slice_indexes
                )

            measurement_owner = table.measurement_feature_owner
            table_dialect = (
                CELLPROFILER_MEASUREMENT_DIALECT
                if measurement_owner is None
                else cellprofiler_dialect_for_measurement_owner(measurement_owner)
            )
            queries = {
                feature_name: MeasurementFeatureQuery(
                    feature_name,
                    object_name=child_spec.name,
                    dialect=table_dialect,
                )
                for feature_name in aggregate_features
            }
            target_slices: dict[int | None, int] = {
                local_slice_index: target_slice_index
                for local_slice_index, target_slice_index, _row_mask in slice_projections
            }
            for (
                feature_name,
                indexes_by_local_slice,
            ) in semantics.non_absent_feature_value_indexes(
                queries,
                {
                    feature_name: {child_spec.name: query.query_object_name}
                    for feature_name, query in queries.items()
                },
                index_type=MeasurementFeatureValueIndex,
                row_masks={
                    local_slice_index: row_mask
                    for local_slice_index, _target_slice_index, row_mask in slice_projections
                },
            ):
                for (
                    local_slice_index,
                    feature_indexes,
                ) in indexes_by_local_slice.items():
                    feature_index = feature_indexes.get(child_spec.name)
                    if feature_index is None:
                        continue
                    target_slice_index = target_slices[local_slice_index]
                    target_index = indexes_by_slice.setdefault(
                        target_slice_index, {}
                    ).setdefault(feature_name, MeasurementFeatureValueIndex())
                    for (
                        object_label,
                        numeric_value,
                    ) in feature_index.values_by_label.items():
                        previous = target_index.values_by_label.get(object_label)
                        if previous is not None and not (
                            previous == numeric_value
                            or (np.isnan(previous) and np.isnan(numeric_value))
                        ):
                            raise ValueError(
                                f"RelateObjects child measurement {feature_name!r} "
                                f"has conflicting values for slice "
                                f"{target_slice_index}, object {object_label}: "
                                f"{previous!r} != {numeric_value!r}."
                            )
                        target_index.values_by_label[object_label] = numeric_value
        return indexes_by_slice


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

