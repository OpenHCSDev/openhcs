"""Setting declarations and artifact contracts for CellProfiler TrackObjects."""

from __future__ import annotations

from enum import Enum
from typing import ClassVar

from arraypipe.artifacts.kinds import ArtifactType
from arraypipe.artifacts.payload_kinds import (
    MeasurementsArtifactType,
    ObjectLabelsArtifactType,
    RelationshipsArtifactType,
)
from arraypipe.artifacts.relations import SourceStackLineageSourceRelation
from arraypipe.artifacts.specs import ArtifactSpec, ArtifactSpecCollection
from arraypipe.callable.invocation_artifacts import ArtifactDeclarationStepContext
from arraypipe.object_labels.runtime_relationships import (
    ObjectRelationshipDeclaration,
)
from openhcs.interop.cellprofiler.module_artifact_declarations import (
    MeasurementArtifactOutputModule,
    ObjectArtifactInputModule,
)
from openhcs.interop.cellprofiler.module_setting_coverage import BoundModuleSettings
from openhcs.interop.cellprofiler.parser_models import ModuleBlock
from openhcs.interop.cellprofiler.runtime.field_derived_measurement_features import (
    FieldDerivedMeasurementFeatureModule,
)
from openhcs.interop.cellprofiler.runtime.measurement_record_mixins import (
    CurrentPayloadMeasurementRecordMixin,
    NoObjectNameMeasurementRecordMixin,
)
from openhcs.interop.cellprofiler.runtime.primary_image_input_policies import (
    ObjectLabelDrivenPrimaryImageInputPolicy,
)
from openhcs.interop.cellprofiler.setting_names import (
    SettingNameFamily,
    optional_setting_value,
    required_setting_value,
)
from openhcs.interop.cellprofiler.settings_binder import (
    SettingToKeywordBinding,
    coerce_cellprofiler_enum,
    normalize_cellprofiler_setting_name,
    parse_cellprofiler_bool,
    parse_cellprofiler_float,
    parse_cellprofiler_int,
)
from openhcs.processing.backends.cellprofiler.segmentation.tracking_backend import (
    TrackingMethod,
    TrackObjectsMethodStrategy,
)


class MovementModel(Enum):
    """CellProfiler TrackObjects movement model for LAP-style settings."""

    RANDOM = "random"
    VELOCITY = "velocity"
    BOTH = "both"


class TrackObjectsContractMixin(
    FieldDerivedMeasurementFeatureModule,
    NoObjectNameMeasurementRecordMixin,
    ObjectLabelDrivenPrimaryImageInputPolicy,
    ObjectArtifactInputModule,
    CurrentPayloadMeasurementRecordMixin,
    MeasurementArtifactOutputModule,
):
    """Setting bindings and temporal relationship contracts for TrackObjects."""

    output_image_binding: ClassVar[SettingToKeywordBinding]
    parent_relationship_type = "Parent"

    tracking_method_setting = "Choose a tracking method"
    tracked_objects_setting = "Select the objects to track"
    pixel_radius_setting = "Maximum pixel distance to consider matches"
    movement_model_setting = "Select the movement model"
    radius_standard_deviation_setting = (
        "Number of standard deviations for search radius"
    )
    search_radius_limit_setting = SettingNameFamily(
        "Search radius limit, in pixel units",
        aliases=("Search radius limit, in pixel units (Min,Max)",),
    )
    second_phase_setting = "Run the second phase of the LAP algorithm?"
    gap_cost_setting = "Gap closing cost"
    split_cost_setting = "Split alternative cost"
    merge_cost_setting = "Merge alternative cost"
    mitosis_cost_setting = "Mitosis alternative cost"
    maximum_gap_displacement_setting = "Maximum gap displacement in pixel units"
    maximum_split_score_setting = "Maximum split score"
    maximum_merge_score_setting = "Maximum merge score"
    maximum_frame_distance_setting = "Maximum temporal gap in frames"
    maximum_mitosis_distance_setting = "Maximum mitosis distance in pixel units"
    filter_by_lifetime_setting = "Filter objects by lifetime?"
    use_minimum_lifetime_setting = "Filter using a minimum lifetime?"
    minimum_lifetime_setting = "Minimum lifetime"
    use_maximum_lifetime_setting = "Filter using a maximum lifetime?"
    maximum_lifetime_setting = "Maximum lifetime"
    display_option_setting = "Select display option"
    retain_image_setting = "Save color-coded image?"
    ignored_settings = (
        "Average cell diameter in pixels",
        "Cost of cell to empty matching",
        "Select object measurement to use for tracking",
        "Use advanced configuration parameters",
        "Weight of area difference in function matching cost",
    )
    default_output_image_name = "TrackedCells"
    tracked_objects_binding = SettingToKeywordBinding.input(
        tracked_objects_setting,
        ObjectLabelsArtifactType,
        runtime_parameter_name="labels",
    )

    @classmethod
    def primary_image_domain_input_binding(cls) -> SettingToKeywordBinding:
        """Use the tracked-object labels as the invocation image domain."""

        return cls.tracked_objects_binding

    @classmethod
    def canonical_output_artifact_name(
        cls,
        *,
        artifact_type: type[ArtifactType],
        output_position: int,
        block_position: int,
        step_context: ArtifactDeclarationStepContext,
    ) -> str:
        """Preserve the callable-owned default identity for the retained image."""

        expected_type = cls.output_image_binding.require_artifact_type()
        if artifact_type is not expected_type or output_position != 0:
            raise ValueError(
                f"{cls.__name__} declares one retained-image output slot, got "
                f"{artifact_type.__name__} at position {output_position}."
            )
        del block_position, step_context
        return cls.default_output_image_name

    setting_bindings = (
        SettingToKeywordBinding(
            display_option_setting,
            "display_mode",
            normalize_cellprofiler_setting_name,
        ),
        tracked_objects_binding,
        SettingToKeywordBinding(
            tracking_method_setting,
            "tracking_method",
            normalize_cellprofiler_setting_name,
        ),
        SettingToKeywordBinding(
            pixel_radius_setting,
            "pixel_radius",
            parse_cellprofiler_int,
        ),
        SettingToKeywordBinding(
            movement_model_setting,
            "movement_model",
            normalize_cellprofiler_setting_name,
        ),
        SettingToKeywordBinding(
            radius_standard_deviation_setting,
            "radius_std",
            parse_cellprofiler_float,
        ),
        SettingToKeywordBinding(
            second_phase_setting,
            "run_second_phase",
            parse_cellprofiler_bool,
        ),
        SettingToKeywordBinding(gap_cost_setting, "gap_cost", parse_cellprofiler_int),
        SettingToKeywordBinding(
            split_cost_setting,
            "split_cost",
            parse_cellprofiler_int,
        ),
        SettingToKeywordBinding(
            merge_cost_setting,
            "merge_cost",
            parse_cellprofiler_int,
        ),
        SettingToKeywordBinding(
            mitosis_cost_setting,
            "mitosis_cost",
            parse_cellprofiler_int,
        ),
        SettingToKeywordBinding(
            maximum_gap_displacement_setting,
            "max_gap_displacement",
            parse_cellprofiler_int,
        ),
        SettingToKeywordBinding(
            maximum_split_score_setting,
            "max_split_score",
            parse_cellprofiler_int,
        ),
        SettingToKeywordBinding(
            maximum_merge_score_setting,
            "max_merge_score",
            parse_cellprofiler_int,
        ),
        SettingToKeywordBinding(
            maximum_frame_distance_setting,
            "max_frame_distance",
            parse_cellprofiler_int,
        ),
        SettingToKeywordBinding(
            maximum_mitosis_distance_setting,
            "mitosis_max_distance",
            parse_cellprofiler_int,
        ),
        SettingToKeywordBinding(
            filter_by_lifetime_setting,
            "filter_by_lifetime",
            parse_cellprofiler_bool,
        ),
        SettingToKeywordBinding(
            use_minimum_lifetime_setting,
            "use_minimum_lifetime",
            parse_cellprofiler_bool,
        ),
        SettingToKeywordBinding(
            minimum_lifetime_setting,
            "minimum_lifetime",
            parse_cellprofiler_int,
        ),
        SettingToKeywordBinding(
            use_maximum_lifetime_setting,
            "use_maximum_lifetime",
            parse_cellprofiler_bool,
        ),
        SettingToKeywordBinding(
            maximum_lifetime_setting,
            "maximum_lifetime",
            parse_cellprofiler_int,
        ),
        SettingToKeywordBinding(
            retain_image_setting,
            "save_color_coded_image",
            parse=parse_cellprofiler_bool,
        ),
    )

    @classmethod
    def active_artifact_bindings(cls, module=None, *, invocation_key=None):
        bindings = super().active_artifact_bindings(
            module,
            invocation_key=invocation_key,
        )
        if module is None:
            return bindings
        retain_image = parse_cellprofiler_bool(
            required_setting_value(module, cls.retain_image_setting)
        )
        return tuple(
            binding
            for binding in bindings
            if retain_image or binding is not cls.output_image_binding
        )

    @classmethod
    def _tracking_method(cls, module: ModuleBlock) -> TrackingMethod:
        """Return the nominal tracking method declared by one module."""

        method = coerce_cellprofiler_enum(
            TrackingMethod,
            required_setting_value(module, cls.tracking_method_setting),
        )
        TrackObjectsMethodStrategy.require_supported_method(method)
        return method

    @classmethod
    def _tracked_object_input(
        cls,
        module: ModuleBlock,
        artifact_inputs: ArtifactSpecCollection,
    ) -> ArtifactSpec:
        """Return the tracked object artifact from its setting-owned role."""

        return artifact_inputs.require_by_name_and_artifact_type(
            required_setting_value(module, cls.tracked_objects_setting),
            ObjectLabelsArtifactType,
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
        """Declare CP's temporal Parent relationship before measurement rows."""

        cls._tracking_method(module)
        tracked_objects = cls._tracked_object_input(module, artifact_inputs)
        declaration = ObjectRelationshipDeclaration(
            source=tracked_objects.ref(),
            target=tracked_objects.ref(),
            relationship_type=cls.parent_relationship_type,
            source_role="parent",
            target_role="child",
            source_id_field="parent_id",
            target_id_field="child_id",
            producer_module_number=module.module_num,
            source_runtime_slice_offset=-1,
        )
        relationship = ArtifactSpec.output(
            declaration.artifact_name(),
            RelationshipsArtifactType,
            relations=(
                SourceStackLineageSourceRelation(source=tracked_objects.ref()),
                declaration,
            ),
        )
        inherited = list(
            super().artifact_contract_outputs(
                module,
                invocation_key=invocation_key,
                step_context=step_context,
                artifact_inputs=artifact_inputs,
            )
        )
        measurement_positions = tuple(
            index
            for index, spec in enumerate(inherited)
            if spec.artifact_type is MeasurementsArtifactType
        )
        if len(measurement_positions) != 1:
            raise ValueError(
                "TrackObjects requires exactly one measurement output, got "
                f"{tuple(spec.ref() for spec in inherited)!r}."
            )
        inherited.insert(measurement_positions[0], relationship)
        return tuple(inherited)

    @classmethod
    def postprocess_bound_settings(
        cls,
        module: ModuleBlock,
        bound: BoundModuleSettings,
    ) -> BoundModuleSettings:
        kwargs = dict(bound.kwargs)
        tracking_method = cls._tracking_method(module)
        kwargs["tracking_method"] = tracking_method
        movement_model = optional_setting_value(module, cls.movement_model_setting)
        if movement_model is not None:
            kwargs["movement_model"] = coerce_cellprofiler_enum(
                MovementModel,
                movement_model,
            )
        unmapped_kwargs = dict(bound.unmapped_kwargs)
        search_radius = optional_setting_value(
            module,
            cls.search_radius_limit_setting,
        )
        if search_radius is not None:
            limits = tuple(part.strip() for part in search_radius.split(","))
            if len(limits) != 2 or not all(limits):
                raise ValueError(
                    "TrackObjects search radius limit must contain two values, got "
                    f"{search_radius!r}."
                )
            kwargs["radius_limit_min"], kwargs["radius_limit_max"] = tuple(
                parse_cellprofiler_float(value) for value in limits
            )
            unmapped_kwargs.pop(
                normalize_cellprofiler_setting_name(
                    cls.search_radius_limit_setting.canonical
                ),
                None,
            )
        return BoundModuleSettings(
            kwargs,
            unmapped_kwargs,
            bound.setting_coverage,
        )
