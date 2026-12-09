from __future__ import annotations

from dataclasses import replace
from functools import lru_cache

from openhcs.core.artifacts.kinds import (
    MeasurementsArtifactType,
    ObjectLabelsArtifactType,
)
from openhcs.core.artifacts.main_flow_specs import ArtifactSpecAccumulator
from openhcs.core.artifacts.plans import (
    ArtifactInputPlan,
    ArtifactOutputPlan,
    ArtifactSpecRef,
)
from openhcs.core.artifacts.relations import (
    InputGroupLineageSourceRelation,
    InputObjectMeasurementSourceRelation,
)
from openhcs.core.artifacts.specs import (
    ArtifactSpec,
    ArtifactSpecCollection,
)
from openhcs.core.callable.function_pattern_syntax import FunctionInvocationKey
from openhcs.core.callable.invocation_artifacts import ArtifactDeclarationStepContext
from openhcs.core.measurements.measurement_feature_queries import MeasurementFeatureQuery
from openhcs.core.measurements.measurement_row_materialization import MeasurementProjectedColumnarRows
from openhcs.core.measurements.measurement_row_values import is_structural_missing_measurement_cell
from openhcs.core.measurements.runtime_measurements import (
    MeasurementRowAxisField,
    RuntimeMeasurementFeature,
)
from openhcs.core.measurements.wide_measurement_accumulator import wide_measurement_feature_columns
from openhcs.core.payload.field_spec import FieldSpec
from openhcs.core.payload.runtime_identifier import normalize_runtime_identifier
from openhcs.core.payload.runtime_tabular_values import ColumnarRows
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
            dict.fromkeys(_item for binding in cls.measurement_feature_setting_bindings() for feature_name in binding.feature_names(module) for feature in (CellProfilerMeasurementFeature.parse(feature_name),) if feature is not None for _item in feature.kind.answer_needs_prior_measurement_rows(feature_name))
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


class SourceQualifiedMeasurementFeatureModule(CellProfilerModule):
    """Trait for modules whose emitted measurement features include source names."""

    @classmethod
    def source_qualified_measurement_feature_types(
        cls,
    ) -> tuple[type[RuntimeMeasurementFeature], ...]:
        """Return finite module-owned feature enums carrying source identity."""

        return cls.measurement_feature_types()

    @classmethod
    def declared_source_qualified_measurement_feature_family_parts(
        cls,
    ) -> tuple[tuple[str, ...], ...]:
        """Declare every module-owned feature family as source-qualified."""

        families = cls.declared_measurement_feature_family_parts()
        if not families:
            raise TypeError(
                f"{cls.__name__} must declare at least one measurement feature "
                "family to use SourceQualifiedMeasurementFeatureModule."
            )
        return families

    @classmethod
    def source_qualified_measurement_category(cls) -> str:
        """Return the canonical CP category declared first by the module."""
        if not cls.measurement_category_prefixes:
            raise TypeError(
                f"{cls.__name__} must declare a measurement category prefix."
            )
        return "".join(
            part[:1].upper() + part[1:] for part in cls.measurement_category_prefixes[0]
        )

    @classmethod
    def source_qualified_feature_name(
        cls,
        field_name: str,
        source_image_name: str,
    ) -> str:
        """Resolve one exact raw field through module-owned feature members."""
        features = tuple(
            feature
            for feature_type in cls.source_qualified_measurement_feature_types()
            for feature in feature_type
        )
        exact_names = {
            "_".join(
                (
                    cls.source_qualified_measurement_category(),
                    feature.value,
                    source_image_name,
                )
            ): feature
            for feature in features
        }
        if field_name in exact_names:
            return field_name
        matches = tuple(
            feature
            for feature in features
            if feature.measurement_row_field_name == field_name
        )
        if len(matches) != 1:
            raise ValueError(
                f"{cls.__name__} requires exactly one measurement feature for raw "
                f"field {field_name!r}, got {[feature.value for feature in matches]!r}."
            )
        return "_".join(
            (
                cls.source_qualified_measurement_category(),
                matches[0].value,
                source_image_name,
            )
        )


class SourceQualifiedWideMeasurementRowsModule(
    SourceQualifiedMeasurementFeatureModule,
):
    """Project raw wide rows using the module's source-qualified feature schema."""

    def __init_subclass__(cls, **kwargs: object) -> None:
        super().__init_subclass__(**kwargs)
        if cls.__dict__.get("module_name") is None:
            return
        projection_types = cls.measurement_row_projection_types()
        if projection_types:
            raise TypeError(
                f"{cls.__name__} cannot combine wide source-qualified field "
                "projection with module-owned measurement row projectors "
                f"{tuple(projection_type.__qualname__ for projection_type in projection_types)!r}."
            )

    @classmethod
    def project_measurement_record_rows(
        cls,
        rows: ColumnarRows,
        *,
        source_image_name: str,
    ) -> ColumnarRows:
        """Project wide raw fields to exact source-qualified CP features."""
        from types import MappingProxyType


        if not isinstance(rows, ColumnarRows):
            raise TypeError(
                f"{cls.__name__} requires schema-bearing ColumnarRows, "
                f"got {type(rows).__name__}."
            )
        columns = MappingProxyType(
            {str(column): rows.column_values(str(column)) for column in rows.columns}
        )
        feature_columns = wide_measurement_feature_columns(columns)
        if not feature_columns:
            return rows
        source_field = MeasurementRowAxisField.SOURCE_IMAGE_NAME.value
        source_names = tuple(
            dict.fromkeys(
                str(value)
                for value in columns.get(source_field, ())
                if value is not None
                and not is_structural_missing_measurement_cell(value)
                and str(value)
            )
        )
        if not source_names and source_image_name:
            source_names = (source_image_name,)
        if len(source_names) != 1:
            raise ValueError(
                f"{cls.__name__} requires one exact source image for wide "
                f"measurement fields, got {source_names!r}."
            )
        source_image_name = source_names[0]
        feature_field_names = frozenset(
            field_name for field_name, _values in feature_columns
        )
        projected_columns = {
            (
                cls.source_qualified_feature_name(field_name, source_image_name)
                if field_name in feature_field_names
                else field_name
            ): values
            for field_name, values in columns.items()
        }
        if len(projected_columns) != len(columns):
            raise ValueError(
                f"{cls.__name__} source-qualified feature projection produced "
                "duplicate field identities."
            )
        projected_fields = tuple(
            FieldSpec(
                (
                    cls.source_qualified_feature_name(field.name, source_image_name)
                    if field.name in feature_field_names
                    else field.name
                ),
                dtype=field.dtype,
                required=field.required,
            )
            for field in rows.fields
        )
        return MeasurementProjectedColumnarRows(
            MappingProxyType(projected_columns),
            fields=projected_fields,
            declared_object_measurement_domain_covered=(
                rows.covers_declared_object_measurement_domain
            ),
            object_row_identity=rows.object_row_identity,
        )
