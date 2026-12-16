"""IdentifyPrimaryObjects execution policy for CellProfiler-compatible backends."""

from __future__ import annotations

import logging
from arraypipe.artifacts.payload_kinds import (
    ImageArtifactType,
    ObjectLabelsArtifactType,
)
from arraypipe.artifacts.specs import ArtifactSpecCollection
from arraypipe.callable.callable_contract import CallableProjection
from arraypipe.callable.callable_request_decorators import attach_processing_prepare
from openhcs.interop.cellprofiler.module_object_artifact_declarations import ObjectArtifactOutputModule
from openhcs.interop.cellprofiler.module_setting_coverage import BoundModuleSettings
from python_introspect import public_names_from_objects
from openhcs.interop.cellprofiler.parser_models import ModuleBlock
from openhcs.interop.cellprofiler.runtime.measurement_record_mixins import AnswerClearSourceWhenRowsDeclareObjectNameCurrentPayloadMeasurementRecordMixin
from openhcs.interop.cellprofiler.setting_names import (
    SettingNameFamily,
    optional_setting_value,
)
from openhcs.interop.cellprofiler.settings_binder import (
    SettingToKeywordBinding,
    cellprofiler_enum_setting_parser,
    normalize_cellprofiler_setting_name,
    parse_cellprofiler_bool,
    parse_cellprofiler_float,
    parse_cellprofiler_int,
)
from openhcs.interop.cellprofiler.module_artifact_declarations import MeasurementArtifactOutputModule
from openhcs.processing.backends.cellprofiler.morphology_family.morphology_structuring_elements import FillHolesOption
from openhcs.processing.backends.cellprofiler.segmentation.primary_object_diagnostics import PrimaryObjectDiagnosticPlanes
from openhcs.processing.backends.cellprofiler.segmentation.primary_objects_execution import (
    ExcessObjectHandling,
    IdentifyPrimaryObjectsKernelPreparation,
    UnclumpMethod,
    WatershedMethod,
    identify_primary_objects,
)
from openhcs.processing.backends.cellprofiler.thresholding_family.threshold_modules import (
    OutputObjectThresholdMeasurementRecordRowsMixin,
    ThresholdSettingsModule,
)

logger = logging.getLogger(__name__)


class IdentifyPrimaryObjectsModule(
    OutputObjectThresholdMeasurementRecordRowsMixin,
    AnswerClearSourceWhenRowsDeclareObjectNameCurrentPayloadMeasurementRecordMixin,
    MeasurementArtifactOutputModule,
    ObjectArtifactOutputModule,
    ThresholdSettingsModule,
):
    module_name = "IdentifyPrimaryObjects"
    function_name = "identify_primary_objects"

    @classmethod
    def finalize_artifact_contract_outputs(
        cls,
        module,
        *,
        invocation_key,
        step_context,
        artifact_inputs: ArtifactSpecCollection,
        artifact_outputs: ArtifactSpecCollection,
    ):
        """Declare same-run QA planes without new object or main-flow outputs."""

        outputs = super().finalize_artifact_contract_outputs(
            module,
            invocation_key=invocation_key,
            step_context=step_context,
            artifact_inputs=artifact_inputs,
            artifact_outputs=artifact_outputs,
        )
        source = cls.primary_image_inputs(
            CallableProjection.from_callable(
                cls.require_callable(invocation_key.function_name)
            ).declared_contract(),
            artifact_inputs.specs,
        )
        if len(source) != 1:
            raise ValueError("IdentifyPrimaryObjects diagnostics require one source image.")
        objects = ArtifactSpecCollection(outputs).of_artifact_type(ObjectLabelsArtifactType)
        if len(objects) != 1:
            raise ValueError("IdentifyPrimaryObjects diagnostics require one object output.")
        return (
            *outputs,
            *PrimaryObjectDiagnosticPlanes.artifact_specs(
                source_image=source[0], objects=objects[0]
            ),
        )

    include_threshold_advanced_setting = True
    input_image_setting = SettingNameFamily(
        "Select the input image",
        aliases=("Select an input image", "Select the input binary image", "Input"),
    )
    output_objects_setting = SettingNameFamily(
        "Name the primary objects to be identified", aliases=("Object",)
    )
    diameter_range_setting = SettingNameFamily(
        "Typical diameter of objects, in pixel units (Min,Max)"
    )
    exclude_size_setting = "Discard objects outside the diameter range?"
    exclude_border_objects_setting = "Discard objects touching the border of the image?"
    unclump_method_setting = "Method to distinguish clumped objects"
    watershed_method_setting = "Method to draw dividing lines between clumped objects"
    smoothing_filter_size_setting = "Size of smoothing filter"
    maxima_suppression_size_setting = (
        "Suppress local maxima that are closer than this minimum allowed distance"
    )
    low_res_maxima_setting = (
        "Speed up by using lower-resolution image to find local maxima?"
    )
    fill_holes_setting = "Fill holes in identified objects?"
    automatic_smoothing_setting = (
        "Automatically calculate size of smoothing filter for declumping?"
    )
    automatic_suppression_setting = (
        "Automatically calculate minimum allowed distance between local maxima?"
    )
    limit_erase_setting = (
        "Handling of objects if excessive number of objects identified"
    )
    maximum_object_count_setting = "Maximum number of objects"
    setting_bindings = (
        SettingToKeywordBinding.input(input_image_setting, ImageArtifactType),
        SettingToKeywordBinding.output(
            output_objects_setting, ObjectLabelsArtifactType
        ),
        SettingToKeywordBinding(
            exclude_size_setting,
            "exclude_size",
            parse_cellprofiler_bool,
        ),
        SettingToKeywordBinding(
            exclude_border_objects_setting,
            "exclude_border_objects",
            parse_cellprofiler_bool,
        ),
        SettingToKeywordBinding(
            unclump_method_setting,
            "unclump_method",
            cellprofiler_enum_setting_parser(UnclumpMethod),
        ),
        SettingToKeywordBinding(
            watershed_method_setting,
            "watershed_method",
            cellprofiler_enum_setting_parser(WatershedMethod),
        ),
        SettingToKeywordBinding(
            smoothing_filter_size_setting,
            "smoothing_filter_size",
            parse_cellprofiler_int,
        ),
        SettingToKeywordBinding(
            maxima_suppression_size_setting,
            "maxima_suppression_size",
            parse_cellprofiler_float,
        ),
        SettingToKeywordBinding(
            low_res_maxima_setting,
            "low_res_maxima",
            parse_cellprofiler_bool,
        ),
        SettingToKeywordBinding(
            fill_holes_setting,
            "fill_holes",
            cellprofiler_enum_setting_parser(FillHolesOption),
        ),
        SettingToKeywordBinding(
            automatic_smoothing_setting,
            "automatic_smoothing",
            parse_cellprofiler_bool,
        ),
        SettingToKeywordBinding(
            automatic_suppression_setting,
            "automatic_suppression",
            parse_cellprofiler_bool,
        ),
        SettingToKeywordBinding(
            limit_erase_setting,
            "limit_erase",
            cellprofiler_enum_setting_parser(ExcessObjectHandling),
        ),
        SettingToKeywordBinding(
            maximum_object_count_setting,
            "maximum_object_count",
            parse_cellprofiler_int,
        ),
    )
    ignored_settings = (
        "Display accepted local maxima?",
        "Select maxima color",
    )

    @classmethod
    def postprocess_bound_settings(
        cls, module: ModuleBlock, bound: BoundModuleSettings
    ) -> BoundModuleSettings:
        kwargs = dict(bound.kwargs)
        unmapped_kwargs = dict(bound.unmapped_kwargs)
        diameter_range = optional_setting_value(module, cls.diameter_range_setting)
        if diameter_range is not None:
            values = tuple(part.strip() for part in diameter_range.split(","))
            if len(values) != 2 or not all(values):
                raise ValueError(
                    f"{module.name} diameter range must contain two values, got "
                    f"{diameter_range!r}."
                )
            kwargs["min_diameter"], kwargs["max_diameter"] = tuple(
                parse_cellprofiler_int(value) for value in values
            )
            unmapped_kwargs.pop(
                normalize_cellprofiler_setting_name(
                    cls.diameter_range_setting.canonical
                ),
                None,
            )
        return BoundModuleSettings(
            kwargs,
            unmapped_kwargs,
            bound.setting_coverage,
        )

    @classmethod
    def answer_include_threshold_advanced_setting(cls, inherited) -> tuple[SettingToKeywordBinding, ...]:
        return (cls.threshold_advanced_setting_binding, *inherited)


attach_processing_prepare(
    identify_primary_objects,
    IdentifyPrimaryObjectsKernelPreparation().execute,
)
__all__ = public_names_from_objects(
    FillHolesOption,
    IdentifyPrimaryObjectsModule,
)
