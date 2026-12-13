"""Colocalization backends for CellProfiler-compatible measurements."""

from __future__ import annotations

from collections.abc import Mapping, Sequence
from dataclasses import dataclass, field, fields, make_dataclass
import logging
from types import MappingProxyType
from typing import ClassVar

from arraypipe.axes.axis_declarations import TileAxis
from arraypipe.measurements.measurement_row_materialization import (
    MeasurementProjectedColumnarRows,
)
from arraypipe.measurements.runtime_measurements import (
    MeasurementRowAxisField,
    MeasurementScope,
    RuntimeMeasurementFeature,
    RuntimeMeasurementFeatureRelation,
)
from arraypipe.payload.field_spec import FieldSpec
from arraypipe.payload.runtime_tabular_values import ColumnarRows
from arraypipe.steps.function_runtime import (
    RuntimeCallableArgument,
    RuntimeCallableKwargs,
)

from openhcs.interop.cellprofiler.measurement_scope import (
    CellProfilerMeasurementTargetScope,
)
from openhcs.interop.cellprofiler.runtime.adapter import CellProfilerRuntimeAdapter
from openhcs.interop.cellprofiler.runtime.artifact_binding import (
    RuntimeInputBindingRequest,
)
from openhcs.interop.cellprofiler.runtime.invocation import CellProfilerSourceImagePair
from openhcs.interop.cellprofiler.setting_names import SettingNameFamily
from openhcs.interop.cellprofiler.settings_binder import (
    ModuleOnlySettingBinding,
    SettingToKeywordBinding,
    cellprofiler_enum_setting_parser,
    parse_cellprofiler_bool,
    parse_cellprofiler_float,
)
from openhcs.processing.backends.cellprofiler.colocalization_family.colocalization_measurement_policy import (
    MeasureColocalizationThresholdMaskMixin,
)
from openhcs.processing.backends.cellprofiler.colocalization_family.colocalization_models import (
    ColocalizationMeasurements,
    CostesMethod,
    _measure_colocalization_scope,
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


class MeasureColocalizationModule(MeasureColocalizationThresholdMaskMixin):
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
    CostesMethod = CostesMethod

    threshold_percent_binding: ClassVar[SettingToKeywordBinding] = (
        SettingToKeywordBinding(
            MeasureColocalizationThresholdMaskMixin.threshold_percent_setting,
            "threshold_percent",
            parse_cellprofiler_float,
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
        MeasureColocalizationThresholdMaskMixin.save_mask_output_image_binding,
        MeasureColocalizationThresholdMaskMixin.save_mask_object_binding,
        *metric_setting_bindings,
        SettingToKeywordBinding(
            costes_method_setting,
            "costes_method",
            cellprofiler_enum_setting_parser(CostesMethod),
        ),
    )
    binds_without_declared_inputs = True

    @classmethod
    def _project_source_pair_columnar_rows(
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
            for feature in cls.MeasurementFeature
        }
        axis_field_names = MeasurementRowAxisField.field_names()
        projected_field_columns: list[tuple[FieldSpec, Sequence[object]]] = []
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

    @classmethod
    def _runtime_input_kwargs(
        cls,
        owner,
        adapter: CellProfilerRuntimeAdapter,
        kwargs: RuntimeCallableKwargs,
        current_image: RuntimeCallableArgument,
        primary_image: RuntimeCallableArgument | None,
    ) -> dict[str, RuntimeCallableArgument]:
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
            field_obj
            for field_obj in measurement_fields
            if field_obj.name == MeasurementRowAxisField.SLICE_INDEX.value
        )
        row_fields = (
            (slice_index_field.name, slice_index_field.type),
            (MeasurementRowAxisField.OBJECT_LABEL.value, int),
            *(
                (field_obj.name, field_obj.type)
                for field_obj in measurement_fields
                if field_obj is not slice_index_field
                if field_obj.name not in excluded_fields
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

logger = logging.getLogger(__name__)
