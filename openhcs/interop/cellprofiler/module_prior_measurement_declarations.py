from __future__ import annotations

from dataclasses import replace
from functools import lru_cache

from arraypipe.artifacts.main_flow_specs import ArtifactSpecAccumulator
from arraypipe.array_artifacts.payload_kinds import (
    MeasurementsArtifactType,
    ObjectLabelsArtifactType,
)
from arraypipe.array_artifacts.payload_relations import InputObjectMeasurementSourceRelation
from arraypipe.artifacts.plans import (
    ArtifactInputPlan,
    ArtifactOutputPlan,
    ArtifactSpecRef,
)
from arraypipe.artifacts.specs import ArtifactSpec, ArtifactSpecCollection
from arraypipe.array_callable.function_pattern_syntax import FunctionInvocationKey
from arraypipe.array_callable.invocation_artifacts import ArtifactDeclarationStepContext
from arraypipe.measurements.measurement_feature_queries import MeasurementFeatureQuery
from arraypipe.payload.runtime_identifier import normalize_runtime_identifier

from arraypipe.artifacts.relations import InputGroupLineageSourceRelation
from openhcs.interop.cellprofiler.measurement_dialect import CELLPROFILER_MEASUREMENT_DIALECT
from openhcs.interop.cellprofiler.measurement_lookup import CellProfilerMeasurementFeature
from openhcs.interop.cellprofiler.module_declarations import CellProfilerModule
from openhcs.interop.cellprofiler.parser_models import ModuleBlock
from openhcs.interop.cellprofiler.settings_binder import MeasurementFeatureSettingBinding


class PriorMeasurementArtifactInputModule(CellProfilerModule):
    """Parent for modules that consume feature-addressed prior measurements."""

    @classmethod
    @lru_cache(maxsize=None)
    def measurement_feature_setting_bindings(
        cls,
    ) -> tuple[MeasurementFeatureSettingBinding, ...]:
        """Return feature-reference bindings owned by this module's MRO."""

        return tuple(
            dict.fromkeys(
                binding
                for owner_type in cls.__mro__
                for binding in owner_type.__dict__.values()
                if isinstance(binding, MeasurementFeatureSettingBinding)
            )
        )

    @classmethod
    def prior_measurement_feature_names(
        cls,
        module: ModuleBlock,
    ) -> tuple[str, ...]:
        """Return ordered feature names that require prior measurement rows."""


        return tuple(
            dict.fromkeys(
                feature_name
                for binding in cls.measurement_feature_setting_bindings()
                for feature_name in binding.feature_names(module)
                for feature in (CellProfilerMeasurementFeature.parse(feature_name),)
                if feature is not None and feature.kind.needs_prior_measurement_rows
            )
        )

    @classmethod
    def prior_measurement_lineage_refs(
        cls,
        *,
        feature_name: str,
        direct_inputs: ArtifactSpecCollection,
        step_context: ArtifactDeclarationStepContext,
    ) -> tuple[frozenset[ArtifactSpecRef], frozenset[ArtifactSpecRef]]:
        """Return object and source refs constraining one selected feature."""


        object_refs = {
            spec.for_plan_type(ArtifactInputPlan).ref()
            for spec in direct_inputs.specs
            if spec.artifact_type is ObjectLabelsArtifactType
        }
        source_aliases = frozenset(
            alias
            for alias in MeasurementFeatureQuery(
                feature_name,
                dialect=CELLPROFILER_MEASUREMENT_DIALECT,
            ).source_candidates
        )
        feature_object_names = frozenset(_item for feature in (CellProfilerMeasurementFeature.parse(feature_name),) if feature is not None for _item in feature.for_feature_prior_measurement_lineage_refs())
        source_refs: set[ArtifactSpecRef] = set()
        for spec in (
            *step_context.available_artifacts.specs,
            *step_context.main_flow_artifacts.specs,
        ):
            lineage_spec = spec.artifact_type.prior_measurement_lineage_spec(spec)
            if lineage_spec is None:
                continue
            normalized_name = normalize_runtime_identifier(lineage_spec.name)
            ref = lineage_spec.for_plan_type(ArtifactInputPlan).ref()
            if lineage_spec.name in feature_object_names:
                object_refs.add(ref)
            if (
                normalized_name in source_aliases
                or normalized_name.replace("_", "") in source_aliases
            ):
                source_refs.add(ref)
        return frozenset(object_refs), frozenset(source_refs)

    @classmethod
    def prior_measurement_matches_lineage(
        cls,
        spec: ArtifactSpec,
        *,
        object_refs: frozenset[ArtifactSpecRef],
        source_refs: frozenset[ArtifactSpecRef],
    ) -> bool:
        """Compare producer subjects in the consumer role using the reference owner."""
        lineage_refs = frozenset(
            relation.source.for_plan_type(ArtifactInputPlan)
            for relation in spec.relations
        )
        return all(
            not required or not required.isdisjoint(lineage_refs)
            for required in (object_refs, source_refs)
        )

    @classmethod
    def prior_measurement_artifact_inputs(
        cls,
        module: ModuleBlock,
        *,
        step_context: ArtifactDeclarationStepContext,
        direct_inputs: ArtifactSpecCollection,
    ) -> tuple[ArtifactSpec, ...]:
        """Select prior measurement artifacts by their declared lineage."""

        feature_names = cls.prior_measurement_feature_names(module)
        if not feature_names:
            return ()
        selected = ArtifactSpecAccumulator.empty("prior measurement input")
        for feature_name in feature_names:
            object_refs, source_refs = cls.prior_measurement_lineage_refs(
                feature_name=feature_name,
                direct_inputs=direct_inputs,
                step_context=step_context,
            )
            feature_matches = tuple(producer for producer in step_context.available_artifact_producers if producer.spec.plan_type is ArtifactOutputPlan and producer.spec.artifact_type is MeasurementsArtifactType if producer.spec.for_spec_prior_measurement_artifact_inputs(feature_name, cls, object_refs, source_refs))
            if not feature_matches:
                raise ValueError(
                    f"{cls.__name__} cannot resolve prior measurement feature "
                    f"{feature_name!r} from declaration-owned artifact producers."
                )
            group_lineage_refs = source_refs or object_refs
            for producer in feature_matches:
                object_subjects = tuple(dict.fromkeys(
                    InputObjectMeasurementSourceRelation(relation.source)
                    for relation in producer.spec.relations
                    if relation.source.artifact_type is ObjectLabelsArtifactType
                    and relation.source.for_plan_type(ArtifactInputPlan) in object_refs
                ))
                if object_subjects:
                    measurement_input = object_subjects[0].input_spec_for_output(
                        producer.spec
                    )
                    measurement_input = replace(
                        measurement_input,
                        relations=(*measurement_input.relations, *object_subjects[1:]),
                    )
                else:
                    measurement_input = producer.spec.for_plan_type(ArtifactInputPlan)
                lineage_sources = tuple(
                    source.for_plan_type(ArtifactInputPlan)
                    for source in producer.spec.group_scope_sources()
                    if source.for_plan_type(ArtifactInputPlan) in group_lineage_refs
                )
                if len(lineage_sources) > 1:
                    raise ValueError(
                        f"{cls.__name__} prior measurement feature "
                        f"{feature_name!r} resolves multiple group-lineage sources "
                        f"{lineage_sources!r}."
                    )
                if lineage_sources:
                    measurement_input = measurement_input.with_group_scope_relation(
                        InputGroupLineageSourceRelation(lineage_sources[0])
                    )
                selected.add(measurement_input)
        if selected.specs:
            return tuple(selected.specs.values())
        raise ValueError(
            f"{cls.__name__} cannot resolve prior measurement features "
            f"{feature_names!r} from declaration-owned artifact producers."
        )

    @classmethod
    def finalize_artifact_contract_inputs(
        cls,
        module: ModuleBlock,
        *,
        invocation_key: FunctionInvocationKey,
        step_context: ArtifactDeclarationStepContext,
        artifact_inputs: ArtifactSpecCollection,
    ) -> tuple[ArtifactSpec, ...]:
        direct_inputs = ArtifactSpecCollection(
            super().finalize_artifact_contract_inputs(
                module,
                invocation_key=invocation_key,
                step_context=step_context,
                artifact_inputs=artifact_inputs,
            )
        )
        prior_measurement_inputs = cls.prior_measurement_artifact_inputs(
            module,
            step_context=step_context,
            direct_inputs=direct_inputs,
        )
        return (
            *direct_inputs.specs,
            *prior_measurement_inputs,
        )
