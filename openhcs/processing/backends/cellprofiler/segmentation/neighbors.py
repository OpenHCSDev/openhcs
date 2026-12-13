"""Neighbor-measurement backends for CellProfiler-compatible processing."""

from __future__ import annotations
from dataclasses import dataclass

from arraypipe.artifacts.payload_kinds import (
    ImageArtifactType,
    ObjectLabelsArtifactType,
    RelationshipsArtifactType,
)
from arraypipe.artifacts.plans import ArtifactOutputPlan, ArtifactSpecRef
from arraypipe.artifacts.specs import ArtifactSpec, ArtifactSpecCollection
from arraypipe.measurements.measurement_sparse_columnar_rows import MeasurementSparseColumnarRows
from arraypipe.measurements.runtime_measurements import MeasurementRowAxisField
from arraypipe.object_labels.runtime_relationships import ObjectRelationshipDeclaration
from arraypipe.payload.field_spec import FieldSpec
from arraypipe.payload.runtime_tabular_values import MeasurementObjectRowIdentity
from arraypipe.steps.function_runtime import RuntimeCallableArgument

import logging
from openhcs.interop.cellprofiler.module_callable_abi import CellProfilerModuleCallableABI
from openhcs.interop.cellprofiler.module_setting_coverage import BoundModuleSettings
from openhcs.interop.cellprofiler.parser_models import ModuleBlock, ModuleSetting
from openhcs.interop.cellprofiler.runtime.field_derived_measurement_features import FieldDerivedMeasurementFeatureModule
from openhcs.processing.backends.cellprofiler.segmentation.neighbor_measurements import (
    DistanceMethod,
    NeighborDistancePlanner,
)
from openhcs.processing.backends.cellprofiler.segmentation.neighbors_execution import _NeighborsAreSameObjectsRuntimeParameter
from arraypipe.artifacts.relations import SourceStackLineageSourceRelation
from openhcs.interop.cellprofiler.setting_names import (
    RepeatedSettingSequence,
    SettingNameFamily,
    optional_setting_value,
    setting_name_matches,
    setting_names,
    setting_values,
)
from openhcs.interop.cellprofiler.settings_binder import (
    SettingToKeywordBinding,
    cellprofiler_enum_setting_parser,
    normalize_cellprofiler_setting_name,
    parse_cellprofiler_bool,
    parse_cellprofiler_int,
)
from openhcs.interop.cellprofiler.runtime.measurement_rows import (
    ModuleOwnedResultMeasurementRows,
)
from openhcs.interop.cellprofiler.runtime.primary_image_input_policies import (
    ObjectLabelDrivenPrimaryImageInputPolicy,
)
from openhcs.interop.cellprofiler.module_artifact_declarations import (
    MeasurementArtifactOutputModule,
    ObjectArtifactInputModule,
)
from openhcs.interop.cellprofiler.runtime.artifact_binding import (
    RuntimeInputBindingRequest,
)

logger = logging.getLogger(__name__)


class MeasureObjectNeighborsInputPolicy(CellProfilerModuleCallableABI):
    """Bind MeasureObjectNeighbors object-label inputs."""

    @classmethod
    def primary_image_domain_input_binding(cls) -> SettingToKeywordBinding:
        """Use measured objects, not neighboring objects, as the image domain."""

        return cls.measured_objects_binding

    @classmethod
    def bind_runtime_inputs(
        cls,
        request: RuntimeInputBindingRequest,
    ) -> dict[str, RuntimeCallableArgument]:
        same_objects = len(ArtifactSpecCollection(request.object_inputs).ref_set()) == 1
        bound = super().bind_runtime_inputs(request)
        bound[_NeighborsAreSameObjectsRuntimeParameter.require_parameter_name()] = (
            same_objects
        )
        return bound


class MeasureObjectNeighborsMeasurementRecordRowsMixin(
    FieldDerivedMeasurementFeatureModule
):
    """Project nominal neighbor records to CellProfiler feature identities."""

    measurement_feature_family = "Neighbors"

    @dataclass(frozen=True, slots=True)
    class MeasurementRows(ModuleOwnedResultMeasurementRows):
        measurement_scale: int | str

        @classmethod
        def for_request(cls, module_type, request):
            planner = NeighborDistancePlanner.for_method(
                request.kwargs["distance_method"]
            )
            return cls(
                request.output_value,
                module_type=module_type,
                measurement_scale=planner.measurement_scale(
                    int(request.kwargs["neighbor_distance"])
                ),
            )

        def rows(self) -> MeasurementSparseColumnarRows:
            source_rows = self.results
            source_fields = {
                field_spec.name: field_spec for field_spec in source_rows.fields
            }
            axis_names = MeasurementRowAxisField.field_names()
            feature_fields = tuple(
                field_spec
                for field_spec in source_rows.fields
                if field_spec.name not in axis_names
            )
            projected_feature_names = {
                field_spec.name: self.module_type.measurement_feature_name(
                    field_spec.name,
                    self.measurement_scale,
                )
                for field_spec in feature_fields
            }
            projected_rows: list[dict[str, object]] = []
            projected_fields = (
                source_fields[MeasurementRowAxisField.SLICE_INDEX.value],
                source_fields[MeasurementRowAxisField.OBJECT_ID.value],
                *(
                    FieldSpec(
                        projected_feature_names[field_spec.name],
                        field_spec.dtype,
                        required=False,
                    )
                    for field_spec in feature_fields
                ),
            )
            for source_row in source_rows.iter_row_mappings():
                scale = source_row[MeasurementRowAxisField.SCALE.value]
                if scale != self.measurement_scale:
                    raise ValueError(
                        "MeasureObjectNeighbors row scale does not match its "
                        f"invocation contract: {scale!r} != "
                        f"{self.measurement_scale!r}."
                    )
                projected_row = {
                    MeasurementRowAxisField.SLICE_INDEX.value: source_row[
                        MeasurementRowAxisField.SLICE_INDEX.value
                    ],
                    MeasurementRowAxisField.OBJECT_ID.value: source_row[
                        MeasurementRowAxisField.OBJECT_ID.value
                    ],
                }
                for field_spec in feature_fields:
                    feature_name = projected_feature_names[field_spec.name]
                    projected_row[feature_name] = source_row[field_spec.name]
                projected_rows.append(projected_row)
            return MeasurementSparseColumnarRows.from_rows(
                projected_rows,
                fields=projected_fields,
                declared_object_measurement_domain_covered=True,
                object_row_identity=MeasurementObjectRowIdentity.LABEL_ID,
            )


class MeasureObjectNeighborsModule(
    ObjectLabelDrivenPrimaryImageInputPolicy,
    MeasureObjectNeighborsInputPolicy,
    MeasureObjectNeighborsMeasurementRecordRowsMixin,
    ObjectArtifactInputModule,
    MeasurementArtifactOutputModule,
):
    module_name = "MeasureObjectNeighbors"
    function_name = "measure_object_neighbors"
    measurement_category_prefixes = (("neighbors",),)
    relationship_type = "Neighbors"
    measured_objects_setting = SettingNameFamily("Select objects to measure")
    neighbor_objects_setting = SettingNameFamily(
        "Select neighboring objects to measure"
    )
    retain_count_image_setting = (
        "Retain the image of objects colored by numbers of neighbors?"
    )
    retain_percent_image_setting = (
        "Retain the image of objects colored by percent of touching pixels?"
    )
    distance_method_setting = "Method to determine neighbors"
    neighbor_distance_setting = "Neighbor distance"
    consider_discarded_objects_setting = (
        "Consider objects discarded for touching image border?"
    )
    output_image_setting = SettingNameFamily("Name the output image")
    colormap_setting = "Select colormap"
    measured_objects_binding = SettingToKeywordBinding.input(
        measured_objects_setting,
        ObjectLabelsArtifactType,
        runtime_parameter_name="labels",
    )
    neighbor_objects_binding = SettingToKeywordBinding.input(
        neighbor_objects_setting,
        ObjectLabelsArtifactType,
        runtime_parameter_name="neighbor_labels",
    )
    output_image_binding = SettingToKeywordBinding.output(
        output_image_setting, ImageArtifactType
    )
    retain_count_image_binding = SettingToKeywordBinding(
        retain_count_image_setting,
        "retain_neighbor_count_image",
        parse_cellprofiler_bool,
    )
    retain_percent_image_binding = SettingToKeywordBinding(
        retain_percent_image_setting,
        "retain_percent_touching_image",
        parse_cellprofiler_bool,
    )
    retained_image_bindings = (
        retain_count_image_binding,
        retain_percent_image_binding,
    )
    setting_bindings = (
        measured_objects_binding,
        neighbor_objects_binding,
        output_image_binding,
        SettingToKeywordBinding(
            distance_method_setting,
            "distance_method",
            cellprofiler_enum_setting_parser(DistanceMethod),
        ),
        SettingToKeywordBinding(
            neighbor_distance_setting,
            "neighbor_distance",
            parse_cellprofiler_int,
        ),
        SettingToKeywordBinding(
            consider_discarded_objects_setting,
            "consider_discarded_objects",
            parse_cellprofiler_bool,
        ),
        *retained_image_bindings,
    )

    @classmethod
    def active_artifact_bindings(cls, module=None, *, invocation_key=None):
        bindings = super().active_artifact_bindings(
            module,
            invocation_key=invocation_key,
        )
        if module is None:
            return bindings
        retains_image = any(
            cls._module_flag(module, binding.setting_name)
            for binding in cls.retained_image_bindings
        )
        return tuple(
            binding
            for binding in bindings
            if retains_image or binding is not cls.output_image_binding
        )

    @classmethod
    def postprocess_bound_settings(
        cls, module: ModuleBlock, bound: BoundModuleSettings
    ) -> BoundModuleSettings:
        colormaps = module.get_setting_values(cls.colormap_setting)
        colormap_values = RepeatedSettingSequence(colormaps, default="Default")
        unmapped_kwargs = dict(bound.unmapped_kwargs)
        for concrete_name in setting_names(cls.colormap_setting):
            unmapped_kwargs.pop(
                normalize_cellprofiler_setting_name(concrete_name), None
            )
        output_names = setting_values(module, cls.output_image_setting)
        kwargs = {
            **dict(bound.kwargs),
            "neighbor_count_colormap": colormap_values.at(0),
            "percent_touching_colormap": colormap_values.at(1),
        }
        if output_names:
            kwargs[cls.output_image_binding.require_parameter_name()] = (
                output_names[0] if len(output_names) == 1 else output_names
            )
        return BoundModuleSettings(
            kwargs,
            unmapped_kwargs,
            bound.setting_coverage,
        )

    @classmethod
    def _artifact_input_record_groups(
        cls,
        *,
        module,
        invocation_key,
        step_context,
    ):
        """Default an omitted neighbor role to the measured-object identity."""

        if cls.artifact_names_for_binding(module, cls.neighbor_objects_binding):
            return super()._artifact_input_record_groups(
                module=module,
                invocation_key=invocation_key,
                step_context=step_context,
            )


        measured_names = cls.artifact_names_for_binding(
            module,
            cls.measured_objects_binding,
        )
        if measured_names:
            measured_groups = ((),)
        else:
            measured_groups = cls._artifact_input_record_groups_for_bindings(
                module=module,
                invocation_key=invocation_key,
                bindings=(cls.measured_objects_binding,),
                step_context=step_context,
            )
        result = []
        for records in measured_groups:
            names = measured_names or tuple(
                record.value
                for record in records
                if setting_name_matches(
                    record.name,
                    cls.measured_objects_binding.setting_name,
                )
            )
            if len(names) != 1:
                raise ValueError(
                    "MeasureObjectNeighbors requires one measured-object identity "
                    f"before deriving its neighboring-object role, got {names!r}."
                )
            result.append(
                (
                    *records,
                    ModuleSetting(
                        setting_names(cls.neighbor_objects_binding.setting_name)[0],
                        names[0],
                    ),
                )
            )
        return tuple(result)

    @classmethod
    def _derived_identity_setting_records(
        cls,
        *,
        invocation,
        block_position,
        existing_records,
        step_context,
    ):
        """Derive both fixed retained-image slots when either is active."""


        del invocation
        records: list[ModuleSetting] = []
        if not cls._record_values(existing_records, cls.neighbor_objects_setting):
            measured_name = cls._record_value(
                existing_records,
                cls.measured_objects_setting,
            )
            if measured_name is None:
                raise ValueError(
                    "MeasureObjectNeighbors cannot derive its neighboring-object "
                    "identity without a measured-object input."
                )
            records.append(
                ModuleSetting(
                    cls.neighbor_objects_setting.canonical,
                    measured_name,
                )
            )
        if cls._record_values(existing_records, cls.output_image_setting):
            return tuple(records)
        retained = tuple(
            cls._record_flag(existing_records, binding.setting_name)
            for binding in cls.retained_image_bindings
        )
        if not any(retained):
            return tuple(records)
        records.extend(
            ModuleSetting(
                cls.output_image_setting.canonical,
                cls.canonical_output_artifact_name(
                    artifact_type=ImageArtifactType,
                    output_position=output_position,
                    block_position=block_position,
                    step_context=step_context,
                ),
            )
            for output_position in range(len(cls.retained_image_bindings))
        )
        return tuple(records)

    @classmethod
    def _record_values(cls, records, setting_name) -> tuple[str, ...]:

        return tuple(
            record.value
            for record in records
            if setting_name_matches(record.name, setting_name)
        )

    @classmethod
    def _record_flag(cls, records, setting_name) -> bool:
        value = cls._record_value(records, setting_name)
        return False if value is None else parse_cellprofiler_bool(value)

    @classmethod
    def _record_value(cls, records, setting_name) -> str | None:
        values = cls._record_values(records, setting_name)
        if len(values) > 1:
            raise ValueError(
                f"Expected one {cls.module_name} setting row for "
                f"{setting_name!r}, got {values!r}."
            )
        return values[0] if values else None

    @classmethod
    def _module_flag(cls, module: ModuleBlock, setting_name) -> bool:
        value = optional_setting_value(module, setting_name)
        return False if value is None else parse_cellprofiler_bool(value)

    @classmethod
    def artifact_contract_outputs(
        cls,
        module,
        *,
        invocation_key,
        step_context,
        artifact_inputs: ArtifactSpecCollection,
    ):
        output_names = setting_values(module, cls.output_image_setting)
        retained = tuple(
            cls._module_flag(module, binding.setting_name)
            for binding in cls.retained_image_bindings
        )
        if any(retained) and len(output_names) != len(cls.retained_image_bindings):
            raise ValueError(
                f"MeasureObjectNeighbors({module.module_num}) requires "
                f"{len(cls.retained_image_bindings)} fixed "
                "retained-image names whenever a retained image is enabled, got "
                f"{output_names!r}."
            )
        measured_names = setting_values(module, cls.measured_objects_setting)
        if len(measured_names) != 1:
            raise ValueError(
                f"MeasureObjectNeighbors({module.module_num}) requires exactly one "
                f"measured object set, got {measured_names!r}."
            )
        measured_objects = artifact_inputs.require_by_name_and_artifact_type(
            measured_names[0],
            ObjectLabelsArtifactType,
        )
        neighboring_names = setting_values(module, cls.neighbor_objects_setting)
        neighboring_name = (
            measured_names[0] if not neighboring_names else neighboring_names[0]
        )
        neighboring_objects = artifact_inputs.require_by_name_and_artifact_type(
            neighboring_name,
            ObjectLabelsArtifactType,
        )
        retained_images = tuple(
            ArtifactSpec.output_preserving_source_stack_scope(
                output_names[output_position],
                ImageArtifactType,
                measured_objects,
            )
            for output_position, is_retained in enumerate(retained)
            if is_retained
        )
        outputs = [*retained_images]
        relationship_declaration = ObjectRelationshipDeclaration(
            source=measured_objects.ref(),
            target=neighboring_objects.ref(),
            relationship_type=cls.relationship_type,
            source_role="neighbor_source",
            target_role="neighbor_target",
            source_id_field="object_number1",
            target_id_field="object_number2",
            producer_module_number=module.module_num,
        )
        outputs.append(
            ArtifactSpec.output(
                relationship_declaration.artifact_name(),
                RelationshipsArtifactType,
                relations=(
                    SourceStackLineageSourceRelation(source=measured_objects.ref()),
                    relationship_declaration,
                ),
            )
        )
        outputs.extend(
            cls.outputs_not_redeclared(
                super().artifact_contract_outputs(
                    module,
                    invocation_key=invocation_key,
                    step_context=step_context,
                    artifact_inputs=artifact_inputs,
                ),
                # Every image the output binding names is this module's to
                # declare: only the retained ones are outputs.
                (
                    ArtifactSpecRef(
                        plan_type=ArtifactOutputPlan,
                        artifact_type=ImageArtifactType,
                        name=name,
                    )
                    for name in output_names
                ),
            )
        )
        return tuple(outputs)


