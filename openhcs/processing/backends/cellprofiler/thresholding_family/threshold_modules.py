from __future__ import annotations

from dataclasses import dataclass
from enum import Enum
from typing import Any, ClassVar, Mapping

from openhcs.core.artifacts.kinds import ImageArtifactType
from openhcs.core.artifacts.relations import (
    ArtifactSpecRelation,
    ImageMeasurementSubjectRelation,
)
from openhcs.core.artifacts.specs import ArtifactSpec, ArtifactSpecCollection
from openhcs.core.axes.axis_declarations import Axis
from openhcs.core.callable.function_patterns import FunctionInvocationKey
from openhcs.core.callable.invocation_artifacts import ArtifactDeclarationStepContext
from openhcs.core.measurements.measurement_sparse_columnar_rows import MeasurementSparseColumnarRows
from openhcs.core.measurements.runtime_measurements import MeasurementRowAxisField
from openhcs.core.payload.aligned_image_payload import (
    ImagePayloadExecutionMode,
    NaturalExecution,
)
from openhcs.core.payload.field_spec import FieldSpec
from openhcs.core.payload.runtime_tabular_values import ColumnarRows
from openhcs.core.steps.function_runtime import RuntimeCallableKwargs
from openhcs.interop.cellprofiler.module_artifact_declarations import MeasurementArtifactOutputModule
from openhcs.interop.cellprofiler.module_declarations import (
    CellProfilerModule,
    ValidatedHighConfidenceModule,
)
from openhcs.interop.cellprofiler.module_settings import (
    BoundModuleSettings,
    CellProfilerModuleSettings,
)
from openhcs.interop.cellprofiler.parser import ModuleBlock
from openhcs.interop.cellprofiler.runtime.measurement_recording import (
    FieldDerivedMeasurementFeatureModule,
    NoObjectNameMeasurementRecordMixin,
    ProducedImagePayloadMeasurementRecordMixin,
)
from openhcs.interop.cellprofiler.runtime.measurement_rows import (
    ModuleOwnedResultMeasurementRows,
    measurement_table_rows,
)
from openhcs.interop.cellprofiler.runtime.output_record_request import CellProfilerOutputRecordRequest
from openhcs.interop.cellprofiler.setting_names import setting_values
from openhcs.interop.cellprofiler.settings_binder import (
    SettingsBinder,
    SettingToKeywordBinding,
    normalize_cellprofiler_setting_name,
    parse_cellprofiler_bool,
    parse_cellprofiler_float,
    parse_cellprofiler_int,
)
from openhcs.processing.backends.cellprofiler.thresholding_family.threshold_primitives import (
    LegacyCellProfilerThresholdVersionAuthority,
    ThresholdMeasurementFeatureRecord,
)
from openhcs.processing.backends.cellprofiler.thresholding_family.threshold_types import (
    CellProfilerThresholdScope,
    ThresholdMethodRowSelectionPolicy,
)


def _threshold_setting_token(value: Any) -> str:
    """Return a stable comparison token for threshold setting values."""
    if isinstance(value, Enum) and isinstance(value.value, str):
        value = value.value
    return " ".join(str(value).strip().lower().replace("-", " ").split())


class ThresholdSettingsModule(CellProfilerModule):
    """Module parent for declarations that consume CellProfiler threshold rows."""

    include_threshold_advanced_setting: ClassVar[bool] = False
    threshold_advanced_setting_binding = SettingToKeywordBinding(
        "Use advanced settings?",
        "use_advanced_settings",
        parse_cellprofiler_bool,
    )
    threshold_scope_binding = SettingToKeywordBinding(
        "Threshold strategy", "threshold_scope"
    )
    threshold_method_binding = SettingToKeywordBinding(
        "Thresholding method", "threshold_method"
    )
    threshold_setting_bindings = (
        threshold_scope_binding,
        threshold_method_binding,
        SettingToKeywordBinding(
            "Threshold smoothing scale",
            "threshold_smoothing_scale",
            parse_cellprofiler_float,
        ),
        SettingToKeywordBinding(
            "Threshold correction factor",
            "threshold_correction_factor",
            parse_cellprofiler_float,
        ),
        SettingToKeywordBinding(
            "Two-class or three-class thresholding?",
            "otsu_class_count",
        ),
        SettingToKeywordBinding(
            "Assign pixels in the middle intensity class to the foreground or the background?",
            "assign_middle_to_foreground",
        ),
        SettingToKeywordBinding(
            "Log transform before thresholding?",
            "log_transform",
            parse_cellprofiler_bool,
        ),
        SettingToKeywordBinding(
            "Size of adaptive window",
            "adaptive_window_size",
            parse_cellprofiler_int,
        ),
        SettingToKeywordBinding(
            "Lower outlier fraction",
            "lower_outlier_fraction",
            parse_cellprofiler_float,
        ),
        SettingToKeywordBinding(
            "Upper outlier fraction",
            "upper_outlier_fraction",
            parse_cellprofiler_float,
        ),
        SettingToKeywordBinding("Averaging method", "averaging_method"),
        SettingToKeywordBinding("Variance method", "variance_method"),
        SettingToKeywordBinding(
            "# of deviations",
            "number_of_deviations",
            parse_cellprofiler_float,
        ),
        SettingToKeywordBinding(
            "Manual threshold",
            "manual_threshold",
            parse_cellprofiler_float,
        ),
    )
    setting_bindings = threshold_setting_bindings
    ignored_threshold_settings: ClassVar[tuple[str, ...]] = (
        "Threshold setting version",
        "Select the measurement to threshold with",
    )
    legacy_threshold_method_names: ClassVar[Mapping[str, str]] = {
        "robustbackground": "Robust Background",
        "minimum cross entropy": "Minimum Cross-Entropy",
    }
    otsu_method_token: ClassVar[str] = "otsu"
    three_class_otsu_token: ClassVar[str] = "three classes"

    @classmethod
    def declared_setting_bindings(cls) -> tuple[SettingToKeywordBinding, ...]:
        """Expose threshold behavior as reconstructable public declarations."""

        inherited = super().declared_setting_bindings()
        return cls.answer_include_threshold_advanced_setting(inherited)

    @classmethod
    def threshold_measurement_row_type(
        cls,
        module: ModuleBlock,
    ) -> type[ThresholdMeasurementFeatureRecord]:
        """Declare the exact threshold row schema selected by module settings."""

        scope = CellProfilerThresholdScope.from_module(module)
        if scope is None:
            raise ValueError(
                f"{module.name}({module.module_num}) has no supported "
                "threshold strategy."
            )
        return ThresholdMethodRowSelectionPolicy.for_enum_member(
            scope
        ).measurement_row_type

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
        cls.bind_threshold_settings(module, binder, kwargs, unmapped_kwargs)
        bound = BoundModuleSettings(kwargs, unmapped_kwargs, bound.setting_coverage)
        return cls._finalize_bound_settings(
            module,
            binder=binder,
            bound=cls.postprocess_bound_settings(module, bound),
        )

    @classmethod
    def bind_threshold_settings(
        cls,
        module: ModuleBlock,
        binder: SettingsBinder,
        kwargs: dict[str, Any],
        unmapped_kwargs: dict[str, Any],
    ) -> None:
        for binding in cls.threshold_setting_bindings:
            setting_name = binding.setting_name
            value = CellProfilerModuleSettings.setting_value(module, setting_name)
            if binding is cls.threshold_method_binding:
                values = setting_values(module, setting_name)
            else:
                values = ()
            if len(values) > 1:
                scope = CellProfilerThresholdScope.from_module(module)
                if scope is None:
                    raise ValueError(
                        f"{module.name}({module.module_num}) has repeated "
                        f"{setting_name!r} rows but no supported threshold strategy."
                    )
                value = ThresholdMethodRowSelectionPolicy.for_enum_member(
                    scope
                ).selected_value(tuple(values))
            if value is not None:
                kwargs[binding.require_parameter_name()] = (
                    binding.for_binding_bind_threshold_settings(setting_name, value, binder)
                )
            cls.consume_setting(unmapped_kwargs, setting_name)
        cls.upgrade_legacy_threshold_kwargs(module, kwargs)
        cls.bind_threshold_bounds(module, binder, kwargs, unmapped_kwargs)
        for setting_name in cls.ignored_threshold_settings:
            cls.consume_setting(unmapped_kwargs, setting_name)

    @classmethod
    def bind_threshold_bounds(
        cls,
        module: ModuleBlock,
        binder: SettingsBinder,
        kwargs: dict[str, Any],
        unmapped_kwargs: dict[str, Any],
    ) -> None:
        setting_name = "Lower and upper bounds on threshold"
        bounds = CellProfilerModuleSettings.setting_value(module, setting_name)
        if bounds is not None:
            parsed_bounds = binder.parse_value(setting_name, bounds)
            if not isinstance(parsed_bounds, tuple) or len(parsed_bounds) != 2:
                raise ValueError(
                    f"{module.name} threshold bounds must contain two values, got {bounds!r}."
                )
            kwargs["threshold_min"] = parsed_bounds[0]
            kwargs["threshold_max"] = parsed_bounds[1]
        cls.consume_setting(unmapped_kwargs, setting_name)

    @classmethod
    def upgrade_legacy_threshold_kwargs(
        cls, module: ModuleBlock, kwargs: dict[str, Any]
    ) -> None:
        if not LegacyCellProfilerThresholdVersionAuthority.is_legacy_v10_or_older(
            module
        ):
            return
        threshold_method = kwargs.get("threshold_method")
        if threshold_method is not None:
            method_token = _threshold_setting_token(threshold_method)
            kwargs["threshold_method"] = cls.legacy_threshold_method_names.get(
                method_token, threshold_method
            )
        if "log_transform" not in kwargs:
            log_transform_default = cls.legacy_log_transform_default(module, kwargs)
            if log_transform_default is not None:
                kwargs["log_transform"] = log_transform_default

    @classmethod
    def legacy_log_transform_default(
        cls, module: ModuleBlock, kwargs: Mapping[str, Any]
    ) -> bool | None:
        if not LegacyCellProfilerThresholdVersionAuthority.is_legacy_v10_or_older(
            module
        ):
            return None
        threshold_method = _threshold_setting_token(kwargs.get("threshold_method", ""))
        otsu_class_count = _threshold_setting_token(kwargs.get("otsu_class_count", ""))
        return (
            threshold_method == cls.otsu_method_token
            and otsu_class_count == cls.three_class_otsu_token
        )

    @staticmethod
    def consume_setting(unmapped_kwargs: dict[str, Any], setting_name: str) -> None:
        unmapped_kwargs.pop(
            CellProfilerModuleSettings.normalize_setting_name(setting_name), None
        )

    @classmethod
    def answer_include_threshold_advanced_setting(cls, inherited) -> tuple[SettingToKeywordBinding, ...]:
        """Answer include_threshold_advanced_setting branch on openhcs.processing.backends.cellprofiler.thresholding_family.thresholding.ThresholdSettingsModule."""
        return inherited


class ThresholdMeasurementRecordRowsMixin(FieldDerivedMeasurementFeatureModule):
    """Declares threshold result rows on threshold-producing module MROs."""

    measurement_feature_family = "Threshold"
    measurement_feature_token_aliases = (("original", "Orig"),)

    @dataclass(frozen=True)
    class MeasurementRows(ModuleOwnedResultMeasurementRows):
        """Project absorbed threshold stats into CP measurement rows."""

        object_name: str

        @classmethod
        def for_request(cls, module_type, request):
            return cls(
                module_type.threshold_measurement_rows(request),
                module_type=module_type,
                object_name=module_type.threshold_measurement_object_name(request),
            )

        def rows(self) -> MeasurementSparseColumnarRows:
            source_rows = self.source_rows()
            if not source_rows.fields:
                return MeasurementSparseColumnarRows.from_rows((), fields=())
            source_fields = {
                field_spec.name: field_spec for field_spec in source_rows.fields
            }
            feature_fields = tuple(
                field_spec
                for field_spec in source_rows.fields
                if field_spec.name not in MeasurementRowAxisField.field_names()
            )
            projected_fields = (
                source_fields[MeasurementRowAxisField.SLICE_INDEX.value],
                *(
                    FieldSpec(
                        self.module_type.measurement_feature_name(
                            field_spec.name,
                            self.object_name,
                        ),
                        field_spec.dtype,
                    )
                    for field_spec in feature_fields
                ),
            )
            projected_rows = tuple(
                {
                    MeasurementRowAxisField.SLICE_INDEX.value: source_row[
                        MeasurementRowAxisField.SLICE_INDEX.value
                    ],
                    **{
                        self.module_type.measurement_feature_name(
                            field_spec.name,
                            self.object_name,
                        ): source_row[field_spec.name]
                        for field_spec in feature_fields
                    },
                }
                for source_row in source_rows.iter_row_mappings()
            )
            return MeasurementSparseColumnarRows.from_rows(
                projected_rows,
                fields=projected_fields,
            )

    @classmethod
    def threshold_measurement_object_name(cls, request) -> str:
        raise NotImplementedError(
            f"{cls.__name__} must declare threshold_measurement_object_name()."
        )

    @classmethod
    def threshold_measurement_rows(
        cls,
        request: CellProfilerOutputRecordRequest,
    ) -> ColumnarRows:
        """Return the exact row carrier emitted by this threshold module."""

        del cls
        return measurement_table_rows(request.output_value)


class OutputObjectThresholdMeasurementRecordRowsMixin(
    ValidatedHighConfidenceModule,
    ThresholdMeasurementRecordRowsMixin,
):
    """Qualify threshold rows by the emitted object artifact."""

    @classmethod
    def threshold_measurement_object_name(cls, request) -> str:
        return request.single_output_object_name()


class ProducedImageThresholdMeasurementRecordRowsMixin(
    ThresholdMeasurementRecordRowsMixin
):
    """Qualify threshold rows by the emitted image artifact."""

    @classmethod
    def threshold_measurement_object_name(cls, request) -> str:
        return cls.require_primary_image_output_spec(request).name


class ThresholdModule(
    ValidatedHighConfidenceModule, ProducedImageThresholdMeasurementRecordRowsMixin,
    NoObjectNameMeasurementRecordMixin,
    ProducedImagePayloadMeasurementRecordMixin,
    MeasurementArtifactOutputModule,
    ThresholdSettingsModule,
):
    module_name = "Threshold"
    function_name = "threshold"
    measurement_category_prefixes = (("threshold",),)
    measurement_feature_part_rewrites = {
        ("otsu",): ("threshold", "otsu"),
    }
    output_image_binding = SettingToKeywordBinding.output(
        "Name the output image",
        ImageArtifactType,
    )
    setting_bindings = (
        SettingToKeywordBinding.input("Select the input image", ImageArtifactType),
        output_image_binding,
    )
    threshold_parameter_aliases = {
        "threshold_smoothing_scale": "smoothing",
        "adaptive_window_size": "window_size",
    }

    @classmethod
    def measurement_output_relations(
        cls,
        module: ModuleBlock,
        *,
        invocation_key: FunctionInvocationKey,
        step_context: ArtifactDeclarationStepContext,
        artifact_inputs: ArtifactSpecCollection,
    ) -> tuple[ArtifactSpecRelation, ...]:
        """Declare that Threshold measurements are qualified by its image output."""

        output_names = cls.artifact_names_for_binding(
            module,
            cls.output_image_binding,
        )
        if len(output_names) != 1:
            raise ValueError(
                f"{cls.__name__} requires exactly one image output identity, "
                f"got {output_names!r}."
            )
        output_spec = ArtifactSpec.output(
            output_names[0],
            cls.output_image_binding.require_artifact_type(),
        )
        return (
            *super().measurement_output_relations(
                module,
                invocation_key=invocation_key,
                step_context=step_context,
                artifact_inputs=artifact_inputs,
            ),
            ImageMeasurementSubjectRelation(source=output_spec.ref()),
        )

    @classmethod
    def execution_mode(
        cls,
        default: type[ImagePayloadExecutionMode],
        *,
        image,
        kwargs: RuntimeCallableKwargs,
        variable_components: tuple[type[Axis], ...],
    ) -> type[ImagePayloadExecutionMode]:
        """Execute CP volumetric thresholding only over a declared Z stack."""

        del cls, image, kwargs
        if any(axis.is_stack_axis() for axis in variable_components):
            return default

        return NaturalExecution

    @classmethod
    def postprocess_bound_settings(
        cls, module: ModuleBlock, bound: BoundModuleSettings
    ) -> BoundModuleSettings:
        kwargs = dict(bound.kwargs)
        for source_name, target_name in cls.threshold_parameter_aliases.items():
            if source_name in kwargs:
                kwargs[target_name] = kwargs.pop(source_name)
        manual_threshold = kwargs.pop("manual_threshold", None)
        if (
            manual_threshold is not None
            and normalize_cellprofiler_setting_name(kwargs.get("threshold_method", ""))
            == "manual"
        ):
            kwargs["predefined_threshold"] = manual_threshold
        return BoundModuleSettings(
            kwargs,
            bound.unmapped_kwargs,
            bound.setting_coverage,
        )
