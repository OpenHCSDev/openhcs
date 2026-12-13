"""Colocalization backends for CellProfiler-compatible measurements."""

from __future__ import annotations

from arraypipe.artifacts.payload_kinds import (
    ImageArtifactType,
    ObjectLabelsArtifactType,
)
from arraypipe.artifacts.specs import ArtifactSpecCollection
from arraypipe.axes.axis_declarations import TileAxis
from arraypipe.measurements.measurement_row_materialization import MeasurementProjectedColumnarRows
from arraypipe.measurements.runtime_measurements import (
    MeasurementRowAxisField,
    MeasurementScope,
    RuntimeMeasurementFeature,
    RuntimeMeasurementFeatureRelation,
)
from arraypipe.payload.field_spec import FieldSpec
from arraypipe.payload.runtime_tabular_values import ColumnarRows


from collections.abc import Mapping
from dataclasses import dataclass, field, fields, make_dataclass, replace
import logging
from types import MappingProxyType
from typing import ClassVar, cast


from arraypipe.artifacts.relations import ArtifactSpecRelation
from arraypipe.pipeline.function_contracts import resolved_callable_parameter
from arraypipe.steps.function_runtime import (
    RuntimeCallableArgument,
    RuntimeCallableKwargs,
)

from openhcs.interop.cellprofiler.measurement_scope import CellProfilerMeasurementTargetScope
from openhcs.interop.cellprofiler.module_measurement_artifact_declarations import SourceQualifiedMeasurementFeatureModule
from openhcs.interop.cellprofiler.module_object_lineage_declarations import PerObjectMeasurementExecutionModule
from openhcs.interop.cellprofiler.module_setting_coverage import BoundModuleSettings
from openhcs.interop.cellprofiler.module_artifact_declarations import (
    BlankObjectGateIgnoredSettingsModule,
    ScopedMeasurementModule,
)
from openhcs.interop.cellprofiler.parser_models import ModuleBlock, ModuleSetting
from openhcs.interop.cellprofiler.runtime.invocation import CellProfilerSourceImagePair
from openhcs.interop.cellprofiler.runtime.measurement_image_requests import CellProfilerMeasurementImage
from openhcs.interop.cellprofiler.runtime.measurement_record_mixins import NoObjectNameMeasurementRecordMixin
from openhcs.interop.cellprofiler.runtime.object_measurement_row_policies import (
    CellProfilerObjectMeasurementRowPolicy,
    ObjectMeasurementInvocation,
    SourcePairObjectMeasurementInvocation,
)
from openhcs.interop.cellprofiler.setting_names import (
    SettingNameFamily,
    block_setting_value,
    normalized_symbol_name,
    optional_setting_value,
    repeating_setting_blocks,
    setting_name_matches,
)
from openhcs.interop.cellprofiler.settings_binder import (
    SettingsBinder,
    SettingToKeywordBinding,
    ModuleOnlySettingBinding,
    cellprofiler_enum_setting_parser,
    parse_cellprofiler_bool,
    parse_cellprofiler_float,
)
from openhcs.interop.cellprofiler.runtime.artifact_binding import (
    RuntimeInputBindingRequest,
)

from openhcs.interop.cellprofiler.runtime.adapter import CellProfilerRuntimeAdapter
from openhcs.interop.cellprofiler.runtime.output_record_request import (
CellProfilerOutputRecordRequest,
)
from openhcs.processing.backends.cellprofiler.colocalization_family.colocalization_costes_batch import ColocalizationCostesThresholdBatch
from openhcs.processing.backends.cellprofiler.colocalization_family.colocalization_models import (
    ColocalizationMeasurements,
    ColocalizationThresholdMaskGroup,
    ColocalizationThresholdMaskRuntimeOutput,
    ColocalizationThresholdMaskSourceRelation,
    CostesMethod,
    _ColocalizationThresholdMaskOutputsRuntimeParameter,
    _measure_colocalization_scope,
    _ThresholdMaskRelationCollector,
)


@dataclass(frozen=True)
class ColocalizationSourcePairFeatureRelation(RuntimeMeasurementFeatureRelation):
    """Exact CP family and source orientation for one colocalization feature."""

    cellprofiler_family_name: str
    metric_parameter_name: str = field(kw_only=True)
    source_endpoint_order: tuple[int, int]
    absorbed_field_name: str | None = None
    directional_alias_index: int | None = None
    measurement_scope: CellProfilerMeasurementTargetScope = (
        CellProfilerMeasurementTargetScope.BOTH
    )

    def enabled_for_kwargs(self, kwargs: Mapping[str, object]) -> bool:
        """Select this feature using the same declared numerical metric flag."""
        return bool(kwargs.get(self.metric_parameter_name, True))

    def directional_alias_entries(
        self, key: str, family: str
    ) -> tuple[tuple[str, tuple[str, int]], ...]:
        """Return the directional alias entry when this relation declares an index."""
        return (
            ()
            if self.directional_alias_index is None
            else ((key, (family, self.directional_alias_index)),)
        )

    @property
    def runtime_feature_family(self) -> str:
        """Return the normalized runtime family represented by this relation."""
        return self.cellprofiler_family_name.lower()

    def source_family_names(
        self, source_feature: RuntimeMeasurementFeature
    ) -> tuple[str, ...]:
        """Expose this member's declared source-pair feature family."""
        del source_feature
        return (self.runtime_feature_family,)

    def target_family_name(
        self,
        source_feature: RuntimeMeasurementFeature,
        source_family_name: str,
        feature_type: type[RuntimeMeasurementFeature],
    ) -> str | None:
        """This naming relation does not transform into another feature family."""
        del source_feature, source_family_name, feature_type
        return None

    def feature_name(self, source_pair: CellProfilerSourceImagePair) -> str:
        """Return the exact CellProfiler column name for one source pair."""
        source_names = (
            source_pair.first.display_name,
            source_pair.second.display_name,
        )
        first_name, second_name = (
            source_names[index] for index in self.source_endpoint_order
        )
        return (
            f"{MeasureColocalizationModule.source_qualified_measurement_category()}_"
            f"{self.cellprofiler_family_name}_"
            f"{first_name}_{second_name}"
        )

    def measurement_row_field_name(
        self, source_feature: RuntimeMeasurementFeature
    ) -> str:
        """Return the exact absorbed result field represented by one member."""
        return self.absorbed_field_name or source_feature.value


class MeasureColocalizationMeasurementRowPolicy(
    CellProfilerObjectMeasurementRowPolicy
):
    """Project image and object results to declared source-pair features."""

    @classmethod
    def complete_table_measurement_rows(
        cls, request: CellProfilerOutputRecordRequest, rows: ColumnarRows
    ) -> ColumnarRows:
        """Record image results through the same declared source-pair features."""
        func = request.callable_contract.resolve_canonical_raw_callable()
        source_names = request.source.source_aliases
        channel_indexes = tuple(
            int(request.kwargs.get(name, resolved_callable_parameter(func, name).default))
            for name in ("channel_1", "channel_2")
        )
        first_index, second_index = channel_indexes
        source_pair = CellProfilerSourceImagePair.from_parts(
            first_index=first_index,
            second_index=second_index,
            first_name=source_names[first_index],
            second_name=source_names[second_index],
        )
        return cls.project_source_pair_columnar_rows(
            rows, source_pair, metric_kwargs=request.kwargs
        )

    def invocations(
        self,
        measurement_image: CellProfilerMeasurementImage,
        kwargs: RuntimeCallableKwargs,
    ) -> tuple[ObjectMeasurementInvocation, ...]:
        source_pairs = measurement_image.source_image_pairs()
        if not source_pairs:
            raise ValueError(
                "MeasureColocalization requires one exact declared source-image pair."
            )
        return tuple(
            (
                SourcePairObjectMeasurementInvocation(
                    kwargs={
                        **kwargs,
                        **source_pair.invocation_kwargs(
                            first_channel_kwarg="channel_1",
                            second_channel_kwarg="channel_2",
                        ),
                    },
                    source_pair=source_pair,
                )
                for source_pair in source_pairs
            )
        )

    def project_rows(
        self, rows: ColumnarRows, invocation: ObjectMeasurementInvocation
    ) -> ColumnarRows:
        return self.project_source_pair_columnar_rows(
            rows,
            invocation.require_source_pair("MeasureColocalization row projection"),
            metric_kwargs=invocation.kwargs,
        )

    @classmethod
    def project_source_pair_columnar_rows(
        cls,
        rows: ColumnarRows,
        source_pair: CellProfilerSourceImagePair,
        *,
        metric_kwargs: Mapping[str, object] = MappingProxyType({}),
    ) -> ColumnarRows:
        """Project columnar colocalization fields to exact source-pair names."""
        return rows.map_row_batches(
            lambda batch: cls._project_single_source_pair_columnar_rows(
                batch, source_pair, metric_kwargs=metric_kwargs
            )
        )

    @classmethod
    def _project_single_source_pair_columnar_rows(
        cls,
        rows: ColumnarRows,
        source_pair: CellProfilerSourceImagePair,
        *,
        metric_kwargs: Mapping[str, object] = MappingProxyType({}),
    ) -> ColumnarRows:
        object_scope = MeasurementRowAxisField.OBJECT_LABEL.value in rows.columns
        row_type = (
            ObjectColocalizationMeasurements
            if object_scope
            else ColocalizationMeasurements
        )
        expected_fields = FieldSpec.from_dataclass_type(row_type)
        if rows.fields != expected_fields:
            raise ValueError(
                f"{cls.__name__} requires exact raw colocalization fields "
                f"{expected_fields!r}, got {rows.fields!r}."
            )
        measurement_scope = (
            MeasurementScope.OBJECT if object_scope else MeasurementScope.SAMPLE
        )
        features_by_field_name = {
            feature.measurement_row_field_name: feature
            for feature in MeasureColocalizationModule.MeasurementFeature
        }
        axis_field_names = MeasurementRowAxisField.field_names()
        projected_field_columns: list[tuple[FieldSpec, object]] = []
        for field_spec in expected_fields:
            field_name = field_spec.name
            if field_name in axis_field_names:
                projected_field_columns.append(
                    (field_spec, rows.column_values(field_name))
                )
                continue
            if field_name not in features_by_field_name:
                continue
            feature = features_by_field_name[field_name]
            if not feature.source_pair_relation.enabled_for_kwargs(metric_kwargs):
                continue
            if not feature.emitted_in_scope(measurement_scope):
                continue
            projected_field_columns.append(
                (
                    FieldSpec(
                        name=feature.source_pair_feature_name(source_pair),
                        dtype=field_spec.dtype,
                        required=field_spec.required,
                    ),
                    rows.column_values(field_name),
                )
            )
        return MeasurementProjectedColumnarRows(
            MappingProxyType(
                {
                    field_spec.name: values
                    for field_spec, values in projected_field_columns
                }
            ),
            fields=tuple(field_spec for field_spec, _values in projected_field_columns),
            declared_object_measurement_domain_covered=(
                rows.covers_declared_object_measurement_domain
            ),
            object_row_identity=rows.object_row_identity,
        )

    def table_source_image_name(
        self,
        measurement_images: tuple[CellProfilerMeasurementImage, ...],
        source_image_name: str | None,
    ) -> str | None:
        if not measurement_images:
            return super().table_source_image_name(
                measurement_images,
                source_image_name,
            )
        source_pairs = tuple(
            (
                source_pair
                for measurement_image in measurement_images
                for source_pair in measurement_image.source_image_pairs()
            )
        )
        match source_pairs:
            case (source_pair,):
                return source_pair.source_image_name
            case _:
                return None


class MeasureColocalizationModule(
    BlankObjectGateIgnoredSettingsModule,
    NoObjectNameMeasurementRecordMixin,
    MeasureColocalizationMeasurementRowPolicy,
    PerObjectMeasurementExecutionModule,
    SourceQualifiedMeasurementFeatureModule,
    ScopedMeasurementModule,
):
    module_name = "MeasureColocalization"
    function_name = "measure_colocalization"
    aliases = ("MeasureCorrelation",)
    function_variants = ("measure_colocalization_objects",)
    group_by_role = TileAxis
    measurement_category_prefixes = (
        ("correlation",),
        ("colocalization",),
    )
    measurement_scope_binding = SettingToKeywordBinding(
        SettingNameFamily("Select where to measure correlation"),
        "measurement_scope",
        _measure_colocalization_scope,
    )
    object_gate_setting = SettingNameFamily("Select an object to measure")
    ignored_settings = ("Hidden",)

    @classmethod
    def shared_object_measurement_runtime_kwargs(
        cls, adapter: CellProfilerRuntimeAdapter
    ) -> RuntimeCallableKwargs:
        """Share exact Costes image-pair thresholds across object sets in one step."""
        del cls
        return cast(
            RuntimeCallableKwargs,
            {
                "costes_threshold_batch": adapter.request.context.runtime_step_value(
                    ColocalizationCostesThresholdBatch
                )
            },
        )

    class MeasurementFeature(RuntimeMeasurementFeature):
        """Exact source-pair feature identities emitted by MeasureColocalization."""

        CORRELATION = (
            "correlation",
            (
                ColocalizationSourcePairFeatureRelation(
                    "Correlation", (0, 1), metric_parameter_name="do_correlation"
                ),
            ),
        )
        REGRESSION_SLOPE = (
            "slope",
            (
                ColocalizationSourcePairFeatureRelation(
                    "Slope",
                    (0, 1),
                    measurement_scope=CellProfilerMeasurementTargetScope.IMAGE,
                    metric_parameter_name="do_correlation",
                ),
            ),
        )
        OVERLAP = (
            "overlap",
            (
                ColocalizationSourcePairFeatureRelation(
                    "Overlap", (0, 1), metric_parameter_name="do_overlap"
                ),
            ),
        )
        OVERLAP_K_FIRST = (
            "k_1",
            (
                ColocalizationSourcePairFeatureRelation(
                    "K", (0, 1), "k1", 1, metric_parameter_name="do_overlap"
                ),
            ),
        )
        OVERLAP_K_SECOND = (
            "k_2",
            (
                ColocalizationSourcePairFeatureRelation(
                    "K", (1, 0), "k2", 2, metric_parameter_name="do_overlap"
                ),
            ),
        )
        MANDERS_FIRST = (
            "manders_m_1",
            (
                ColocalizationSourcePairFeatureRelation(
                    "Manders",
                    (0, 1),
                    "manders_m1",
                    1,
                    metric_parameter_name="do_manders",
                ),
            ),
        )
        MANDERS_SECOND = (
            "manders_m_2",
            (
                ColocalizationSourcePairFeatureRelation(
                    "Manders",
                    (1, 0),
                    "manders_m2",
                    2,
                    metric_parameter_name="do_manders",
                ),
            ),
        )
        RANK_WEIGHTED_FIRST = (
            "rwc_1",
            (
                ColocalizationSourcePairFeatureRelation(
                    "RWC", (0, 1), "rwc1", 1, metric_parameter_name="do_rwc"
                ),
            ),
        )
        RANK_WEIGHTED_SECOND = (
            "rwc_2",
            (
                ColocalizationSourcePairFeatureRelation(
                    "RWC", (1, 0), "rwc2", 2, metric_parameter_name="do_rwc"
                ),
            ),
        )
        COSTES_MANDERS_FIRST = (
            "costes_m_1",
            (
                ColocalizationSourcePairFeatureRelation(
                    "Costes", (0, 1), "costes_m1", 1, metric_parameter_name="do_costes"
                ),
            ),
        )
        COSTES_MANDERS_SECOND = (
            "costes_m_2",
            (
                ColocalizationSourcePairFeatureRelation(
                    "Costes", (1, 0), "costes_m2", 2, metric_parameter_name="do_costes"
                ),
            ),
        )

        @property
        def source_pair_relation(self) -> ColocalizationSourcePairFeatureRelation:
            """Return this member's single source-pair naming relation."""
            relations = tuple(
                relation
                for relation in self.relations
                if isinstance(relation, ColocalizationSourcePairFeatureRelation)
            )
            if len(relations) != 1:
                raise ValueError(
                    f"{type(self).__name__}.{self.name} must declare exactly one "
                    "ColocalizationSourcePairFeatureRelation."
                )
            return relations[0]

        @property
        def measurement_row_field_name(self) -> str:
            """Return the exact absorbed result field owned by this member."""
            return self.source_pair_relation.measurement_row_field_name(self)

        def feature_family(self) -> str:
            """Return this member's canonical runtime feature family."""
            return self.source_pair_relation.runtime_feature_family

        def emitted_in_scope(self, scope: MeasurementScope) -> bool:
            """Return whether this feature is emitted for the declared scope."""
            scope_selection = (
                self.source_pair_relation.measurement_scope.measurement_scope_selection
            )
            return scope_selection.includes(scope)

        def source_pair_feature_name(
            self, source_pair: CellProfilerSourceImagePair
        ) -> str:
            """Return the exact CellProfiler column name for one source pair."""
            return self.source_pair_relation.feature_name(source_pair)

    directional_pair_feature_aliases = MappingProxyType(
        {
            alias_key: alias_value
            for feature in MeasurementFeature
            for alias_key, alias_value in feature.source_pair_relation.directional_alias_entries(
                feature.value, feature.feature_family()
            )
        }
    )
    scale_qualified_measurement_feature_prefixes = (
        (MeasurementFeature.CORRELATION.feature_family(),),
    )
    pair_correlation_feature_name = MeasurementFeature.CORRELATION.feature_family()
    pair_regression_slope_feature_name = (
        MeasurementFeature.REGRESSION_SLOPE.feature_family()
    )
    undirected_pair_feature_names = frozenset(
        {
            MeasurementFeature.CORRELATION.feature_family(),
            MeasurementFeature.OVERLAP.feature_family(),
        }
    )
    threshold_sensitive_pair_feature_names = frozenset(
        {
            MeasurementFeature.COSTES_MANDERS_FIRST.feature_family(),
            MeasurementFeature.MANDERS_FIRST.feature_family(),
            MeasurementFeature.RANK_WEIGHTED_FIRST.feature_family(),
            MeasurementFeature.OVERLAP_K_FIRST.feature_family(),
        }
    )

    threshold_percent_setting: ClassVar[SettingNameFamily] = SettingNameFamily(
        "Set threshold as percentage of maximum intensity for the images"
    )
    correlation_setting: ClassVar[SettingNameFamily] = SettingNameFamily(
        "Calculate correlation and slope metrics?"
    )
    manders_setting: ClassVar[SettingNameFamily] = SettingNameFamily(
        "Calculate the Manders coefficients?"
    )
    rank_weighted_setting: ClassVar[SettingNameFamily] = SettingNameFamily(
        "Calculate the Rank Weighted Colocalization coefficients?",
        aliases=("Calculate the Rank Weighted Coloalization coefficients?",),
    )
    overlap_setting: ClassVar[SettingNameFamily] = SettingNameFamily(
        "Calculate the Overlap coefficients?"
    )
    costes_setting: ClassVar[SettingNameFamily] = SettingNameFamily(
        "Calculate the Manders coefficients using Costes auto threshold?"
    )
    run_all_metrics_setting = "Run all metrics?"
    costes_method_setting: ClassVar[SettingNameFamily] = SettingNameFamily(
        "Method for Costes thresholding"
    )
    channel_thresholds_enabled_setting = "Enable image specific thresholds?"
    channel_threshold_count_setting = "Threshold count"
    channel_threshold_image_setting = "Select the image"
    channel_threshold_percent_setting = (
        "Set threshold as percentage of maximum intensity of selected image"
    )
    save_masks_setting = "Save thresholded mask?"
    save_mask_count_setting = "Save mask count"
    save_mask_source_image_setting = "Which image mask would you like to save"
    save_mask_uses_objects_setting = "Use object for thresholding?"
    save_mask_object_setting = SettingNameFamily(
        "Select an Object for threhsolding",
        aliases=("Select an Object for thresholding",),
    )
    save_mask_output_image_setting = "Name the output image"
    save_mask_output_image_binding = SettingToKeywordBinding.output(
        save_mask_output_image_setting,
        ImageArtifactType,
        "threshold_mask_output_names",
        repeated=True,
    )
    save_mask_object_binding = SettingToKeywordBinding.input(
        save_mask_object_setting,
        ObjectLabelsArtifactType,
        repeated=True,
    )

    CostesMethod = CostesMethod

    threshold_percent_binding: ClassVar[SettingToKeywordBinding] = (
        SettingToKeywordBinding(
            threshold_percent_setting, "threshold_percent", parse_cellprofiler_float
        )
    )
    metric_flag_setting_bindings: ClassVar[tuple[SettingToKeywordBinding, ...]] = (
        SettingToKeywordBinding(
            correlation_setting,
            MeasurementFeature.CORRELATION.source_pair_relation.metric_parameter_name,
            parse_cellprofiler_bool,
        ),
        SettingToKeywordBinding(
            manders_setting,
            MeasurementFeature.MANDERS_FIRST.source_pair_relation.metric_parameter_name,
            parse_cellprofiler_bool,
        ),
        SettingToKeywordBinding(
            rank_weighted_setting,
            MeasurementFeature.RANK_WEIGHTED_FIRST.source_pair_relation.metric_parameter_name,
            parse_cellprofiler_bool,
        ),
        SettingToKeywordBinding(
            overlap_setting,
            MeasurementFeature.OVERLAP.source_pair_relation.metric_parameter_name,
            parse_cellprofiler_bool,
        ),
        SettingToKeywordBinding(
            costes_setting,
            MeasurementFeature.COSTES_MANDERS_FIRST.source_pair_relation.metric_parameter_name,
            parse_cellprofiler_bool,
        ),
    )
    metric_setting_bindings: ClassVar[tuple[SettingToKeywordBinding, ...]] = (
        threshold_percent_binding,
        *metric_flag_setting_bindings,
    )
    setting_bindings: ClassVar[tuple[SettingToKeywordBinding, ...]] = (
        ModuleOnlySettingBinding(run_all_metrics_setting),
        save_mask_output_image_binding,
        save_mask_object_binding,
        *metric_setting_bindings,
        SettingToKeywordBinding(
            costes_method_setting,
            "costes_method",
            cellprofiler_enum_setting_parser(CostesMethod),
        ),
    )
    binds_without_declared_inputs = True

    @classmethod
    def threshold_mask_groups(
        cls,
        module: ModuleBlock,
    ) -> tuple[ColocalizationThresholdMaskGroup, ...]:
        """Parse every active save-mask group from ordered setting records."""

        save_literal = optional_setting_value(module, cls.save_masks_setting)
        if save_literal is None or not parse_cellprofiler_bool(save_literal):
            return ()
        blocks = repeating_setting_blocks(
            module.iter_settings(),
            start_name=cls.save_mask_source_image_setting,
        )
        count_literal = optional_setting_value(module, cls.save_mask_count_setting)
        if count_literal is not None:
            declared_count = int(float(count_literal))
            if len(blocks) != declared_count:
                raise ValueError(
                    "MeasureColocalization save-mask groups do not match their "
                    f"declared count: {len(blocks)} != {declared_count}."
                )
        thresholds = cls.channel_thresholds(module)
        default_threshold = float(
            optional_setting_value(module, cls.threshold_percent_setting) or 15.0
        )
        groups: list[ColocalizationThresholdMaskGroup] = []
        for group_index, block in enumerate(blocks):
            source_name = normalized_symbol_name(
                block_setting_value(block, cls.save_mask_source_image_setting)
            )
            output_name = normalized_symbol_name(
                block_setting_value(block, cls.save_mask_output_image_setting)
            )
            if source_name is None or output_name is None:
                raise ValueError(
                    "MeasureColocalization save-mask group "
                    f"{group_index + 1} requires exact source and output image names."
                )
            uses_objects_literal = block_setting_value(
                block,
                cls.save_mask_uses_objects_setting,
                default="No",
            )
            uses_objects = parse_cellprofiler_bool(uses_objects_literal)
            object_name = (
                normalized_symbol_name(
                    block_setting_value(block, cls.save_mask_object_setting)
                )
                if uses_objects
                else None
            )
            if uses_objects and object_name is None:
                raise ValueError(
                    "MeasureColocalization save-mask group "
                    f"{group_index + 1} enables object thresholding without an "
                    "object name."
                )
            groups.append(
                ColocalizationThresholdMaskGroup(
                    source_image_name=source_name,
                    output_image_name=output_name,
                    threshold_percent=(
                        thresholds[source_name]
                        if source_name in thresholds
                        else default_threshold
                    ),
                    object_name=object_name,
                )
            )
        return tuple(groups)

    @classmethod
    def channel_thresholds(cls, module: ModuleBlock) -> Mapping[str, float]:
        enabled_literal = optional_setting_value(
            module,
            cls.channel_thresholds_enabled_setting,
        )
        if enabled_literal is None or not parse_cellprofiler_bool(enabled_literal):
            return MappingProxyType({})
        blocks = repeating_setting_blocks(
            module.iter_settings(),
            start_name=cls.channel_threshold_image_setting,
        )
        count_literal = optional_setting_value(
            module,
            cls.channel_threshold_count_setting,
        )
        if count_literal is not None and len(blocks) != int(float(count_literal)):
            raise ValueError(
                "MeasureColocalization channel-threshold groups do not match "
                f"their declared count: {len(blocks)} != {count_literal}."
            )
        thresholds: dict[str, float] = {}
        for block in blocks:
            image_name = normalized_symbol_name(
                block_setting_value(block, cls.channel_threshold_image_setting)
            )
            if image_name is None:
                raise ValueError(
                    "MeasureColocalization channel threshold requires an image name."
                )
            if image_name in thresholds:
                raise ValueError(
                    "MeasureColocalization declares duplicate channel thresholds "
                    f"for {image_name!r}."
                )
            thresholds[image_name] = float(
                block_setting_value(block, cls.channel_threshold_percent_setting)
            )
        return MappingProxyType(thresholds)

    @classmethod
    def active_artifact_bindings(cls, module=None, *, invocation_key=None):
        bindings = super().active_artifact_bindings(
            module,
            invocation_key=invocation_key,
        )
        if module is None:
            return bindings
        groups = cls.threshold_mask_groups(module)
        uses_objects = any(group.for_group_active_artifact_bindings() for group in groups)
        if uses_objects and cls.save_mask_object_binding not in bindings:
            bindings = (*bindings, cls.save_mask_object_binding)
        return tuple(
            binding
            for binding in bindings
            if groups or binding is not cls.save_mask_output_image_binding
            if uses_objects or binding is not cls.save_mask_object_binding
        )

    @classmethod
    def artifact_names_for_binding(cls, module, binding):
        if binding is cls.save_mask_output_image_binding:
            return tuple(
                group.output_image_name for group in cls.threshold_mask_groups(module)
            )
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
        del invocation_key, step_context, binding
        groups = cls.threshold_mask_groups(module)
        if (
            output_position >= len(groups)
            or groups[output_position].output_image_name != name
        ):
            raise ValueError(
                "MeasureColocalization output order does not match its save-mask "
                f"groups: position={output_position}, name={name!r}, groups={groups!r}."
            )
        group = groups[output_position]
        source = artifact_inputs.require_by_name_and_artifact_type(
            group.source_image_name,
            ImageArtifactType,
        )
        object_relation: tuple[ArtifactSpecRelation, ...] = ()
        object_relation = group.for_group_artifact_output_relations(artifact_inputs, object_relation)
        return (
            ColocalizationThresholdMaskSourceRelation(
                source=source.ref(),
                threshold_percent=group.threshold_percent,
            ),
            *object_relation,
        )

    @classmethod
    def bind_runtime_inputs(cls, request: RuntimeInputBindingRequest):
        return {
            **super().bind_runtime_inputs(request),
            _ColocalizationThresholdMaskOutputsRuntimeParameter.require_parameter_name(): cls._runtime_threshold_mask_outputs(
                request,
                tuple(
                    request.adapter.request.require_callable_contract().artifact_outputs.of_artifact_type(
                        ImageArtifactType
                    )
                ),
            ),
        }

    @classmethod
    def _runtime_threshold_mask_outputs(
        cls,
        request: RuntimeInputBindingRequest,
        image_outputs,
    ) -> tuple[ColocalizationThresholdMaskRuntimeOutput, ...]:
        inputs = request.declared_inputs
        image_inputs = inputs.of_artifact_type(ImageArtifactType)
        channel_index_by_ref = {
            spec.ref(): channel_index for channel_index, spec in enumerate(image_inputs)
        }
        outputs: list[ColocalizationThresholdMaskRuntimeOutput] = []
        for output in image_outputs:
            collector = _ThresholdMaskRelationCollector()
            for relation in output.relations:
                relation.collect_into(collector)
            source_relations = tuple(collector.sources)
            object_relations = tuple(collector.objects)
            if len(source_relations) != 1 or len(object_relations) > 1:
                raise ValueError(
                    "MeasureColocalization threshold-mask output requires one "
                    "source relation and at most one object relation, got "
                    f"{source_relations!r} and {object_relations!r}."
                )
            source_relation = source_relations[0]
            source_spec = inputs.by_ref(source_relation.source)
            if source_spec is None:
                raise ValueError(
                    "MeasureColocalization threshold-mask source is absent from "
                    "the declared inputs."
                )
            try:
                source_channel_index = channel_index_by_ref[source_relation.source]
            except KeyError as exc:
                raise ValueError(
                    "MeasureColocalization threshold-mask source is absent from "
                    f"the declared image inputs: {source_relation.source!r}."
                ) from exc
            object_labels = None
            object_name = None
            if object_relations:
                object_spec = inputs.by_ref(object_relations[0].source)
                if object_spec is None:
                    raise ValueError(
                        "MeasureColocalization threshold-mask object source is "
                        "absent from the declared inputs."
                    )
                object_name = object_spec.name
                object_labels = request.label_payload_for(object_spec)
            outputs.append(
                ColocalizationThresholdMaskRuntimeOutput(
                    group=ColocalizationThresholdMaskGroup(
                        source_image_name=source_spec.name,
                        output_image_name=output.name,
                        threshold_percent=source_relation.threshold_percent,
                        object_name=object_name,
                    ),
                    source_channel_index=source_channel_index,
                    object_labels=object_labels,
                )
            )
        return tuple(outputs)

    @classmethod
    def bind_settings(
        cls,
        module: ModuleBlock,
        *,
        binder: SettingsBinder,
    ) -> BoundModuleSettings:
        bound = cls._bind_declared_settings(module, binder=binder)
        kwargs = dict(bound.kwargs)
        unmapped_kwargs = dict(bound.unmapped_kwargs)
        kwargs.pop(
            cls.save_mask_output_image_binding.require_parameter_name(),
            None,
        )
        threshold_mask_groups = cls.threshold_mask_groups(module)
        if threshold_mask_groups:
            kwargs["threshold_mask_groups"] = threshold_mask_groups
        bound = BoundModuleSettings(kwargs, unmapped_kwargs).with_consumed_settings(
            cls.channel_thresholds_enabled_setting,
            cls.channel_threshold_count_setting,
            cls.channel_threshold_image_setting,
            cls.channel_threshold_percent_setting,
            cls.save_masks_setting,
            cls.save_mask_count_setting,
            cls.save_mask_source_image_setting,
            cls.save_mask_uses_objects_setting,
            cls.save_mask_object_setting,
            cls.save_mask_output_image_setting,
        )
        return cls._finalize_bound_settings(
            module,
            binder=binder,
            bound=cls.postprocess_bound_settings(module, bound),
        )

    @classmethod
    def finalize_module_blocks_for_invocation(
        cls,
        blocks,
        *,
        invocation,
        step_context,
    ) -> tuple[ModuleBlock, ...]:
        """Reconstruct saved-mask rows from the public callable declaration."""

        blocks = super().finalize_module_blocks_for_invocation(
            blocks,
            invocation=invocation,
            step_context=step_context,
        )
        groups = ColocalizationThresholdMaskGroup.coerce_tuple(
            invocation.kwargs_dict.get("threshold_mask_groups", ())
        )
        reconstructed = tuple(
            cls._block_with_threshold_mask_groups(block, groups) for block in blocks
        )
        return reconstructed

    @classmethod
    def _block_with_threshold_mask_groups(
        cls,
        block: ModuleBlock,
        groups: tuple[ColocalizationThresholdMaskGroup, ...],
    ) -> ModuleBlock:
        owned_settings = (
            cls.channel_thresholds_enabled_setting,
            cls.channel_threshold_count_setting,
            cls.channel_threshold_image_setting,
            cls.channel_threshold_percent_setting,
            cls.save_masks_setting,
            cls.save_mask_count_setting,
            cls.save_mask_source_image_setting,
            cls.save_mask_uses_objects_setting,
            cls.save_mask_object_setting,
            cls.save_mask_output_image_setting,
        )
        records = [
            record
            for record in block.iter_settings()
            if not any(
                setting_name_matches(record.name, setting) for setting in owned_settings
            )
        ]
        unique_thresholds: dict[str, float] = {}
        for group in groups:
            previous = unique_thresholds.get(group.source_image_name)
            if previous is not None and previous != group.threshold_percent:
                raise ValueError(
                    "MeasureColocalization public mask groups declare conflicting "
                    f"thresholds for {group.source_image_name!r}."
                )
            unique_thresholds[group.source_image_name] = group.threshold_percent
        records.extend(
            (
                ModuleSetting(
                    cls.channel_thresholds_enabled_setting,
                    "Yes" if unique_thresholds else "No",
                ),
                ModuleSetting(
                    cls.channel_threshold_count_setting,
                    str(len(unique_thresholds)),
                ),
            )
        )
        for source_name, threshold_percent in unique_thresholds.items():
            records.extend(
                (
                    ModuleSetting(cls.channel_threshold_image_setting, source_name),
                    ModuleSetting(
                        cls.channel_threshold_percent_setting,
                        str(threshold_percent),
                    ),
                )
            )
        records.extend(
            (
                ModuleSetting(cls.save_masks_setting, "Yes" if groups else "No"),
                ModuleSetting(cls.save_mask_count_setting, str(len(groups))),
            )
        )
        for group in groups:
            records.extend(
                (
                    ModuleSetting(
                        cls.save_mask_source_image_setting,
                        group.source_image_name,
                    ),
                    ModuleSetting(
                        cls.save_mask_uses_objects_setting,
                        group.uses_objects_setting_value(),
                    ),
                    *group.object_setting_records(
                        cls.save_mask_object_setting.canonical
                    ),
                    ModuleSetting(
                        cls.save_mask_output_image_setting,
                        group.output_image_name,
                    ),
                )
            )
        return replace(
            block,
            setting_records=records,
        )

    @classmethod
    def _runtime_input_kwargs(cls, owner, adapter: CellProfilerRuntimeAdapter, kwargs: RuntimeCallableKwargs, current_image: RuntimeCallableArgument, primary_image: RuntimeCallableArgument | None) -> dict[str, RuntimeCallableArgument]:
        return cls.bind_runtime_inputs(
            RuntimeInputBindingRequest.for_image(
                adapter,
                cls.binding_current_image(
                    current_image=current_image,
                    primary_image=primary_image,
                ),
                kwargs=kwargs,
            )
        )


logger = logging.getLogger(__name__)


class ColocalizationMeasurementSchema:
    """Derive object rows from the image schema and nominal feature scopes."""

    @staticmethod
    def object_measurement_type(
        measurement_type: type[ColocalizationMeasurements],
    ) -> type:
        measurement_fields = tuple(fields(measurement_type))
        excluded_fields = frozenset(
            feature.measurement_row_field_name
            for feature in MeasureColocalizationModule.MeasurementFeature
            if not feature.emitted_in_scope(MeasurementScope.OBJECT)
        )
        (slice_index_field,) = tuple(
            field
            for field in measurement_fields
            if field.name == MeasurementRowAxisField.SLICE_INDEX.value
        )
        row_fields = (
            (slice_index_field.name, slice_index_field.type),
            (MeasurementRowAxisField.OBJECT_LABEL.value, int),
            *(
                (field.name, field.type)
                for field in measurement_fields
                if field is not slice_index_field
                if field.name not in excluded_fields
            ),
        )
        return make_dataclass(
            "ObjectColocalizationMeasurements",
            row_fields,
            namespace={
                "__module__": __name__,
                "__doc__": "Colocalization measurements scoped to one labeled object.",
            },
        )


ObjectColocalizationMeasurements = (
    ColocalizationMeasurementSchema.object_measurement_type(ColocalizationMeasurements)
)


