from __future__ import annotations
from openhcs.processing.backends.cellprofiler.segmentation.secondary_execution import (
    _execute_identify_secondary_objects,
    identify_secondary_objects,
    identify_secondary_objects_with_replacement_primary,
)

"""Secondary-object backend strategies for CellProfiler-compatible processing."""

import logging
from typing import Callable, ClassVar

from python_introspect import set_signature_analysis_target

from arraypipe.artifacts.plans import ArtifactSpecRef
from arraypipe.artifacts.specs import ArtifactSpec, ArtifactSpecCollection
from arraypipe.artifacts.payload_kinds import (
    ImageArtifactType,
    ObjectLabelsArtifactType,
)
from arraypipe.artifacts.relations import (
    InputGroupLineageSourceRelation,
    SourceStackLineageSourceRelation,
)
from openhcs.interop.cellprofiler.module_object_lineage_declarations import (
    ObjectLabelsSourceStackLineageSourceRelation,
    ParentChildLineageArtifactOutputModule,
)
from openhcs.interop.cellprofiler.module_object_artifact_declarations import ObjectArtifactOutputModule
from openhcs.interop.cellprofiler.module_artifact_declarations import (
    MeasurementArtifactOutputModule,
    ObjectArtifactInputModule,
)
from openhcs.interop.cellprofiler.runtime.measurement_record_mixins import AnswerClearSourceWhenRowsDeclareObjectNameCurrentPayloadMeasurementRecordMixin
from openhcs.interop.cellprofiler.setting_names import (
    required_setting_value,
)
from openhcs.interop.cellprofiler.settings_binder import (
    SettingToKeywordBinding,
    parse_cellprofiler_bool,
)

from arraypipe.callable.function_pattern_syntax import FunctionInvocationKey
from arraypipe.callable.invocation_artifacts import ArtifactDeclarationStepContext
from openhcs.interop.cellprofiler.parser_models import ModuleBlock, ModuleSetting


from openhcs.processing.backends.cellprofiler.thresholding_family.threshold_modules import (
    OutputObjectThresholdMeasurementRecordRowsMixin,
    ThresholdSettingsModule,
)
from openhcs.interop.cellprofiler.runtime.object_input_policies import SingleObjectLabelInputPolicy

logger = logging.getLogger(__name__)


class IdentifySecondaryObjectsReplacementPrimarySourceRelation(
    ObjectLabelsSourceStackLineageSourceRelation
):
    """Mark the replacement-primary output and its exact source object set."""

    relation_key: ClassVar[str] = (
        "identify_secondary_objects_replacement_primary_source"
    )

    def replacement_primary_source(self) -> ArtifactSpecRef:
        return self.source


set_signature_analysis_target(
    identify_secondary_objects,
    _execute_identify_secondary_objects,
)
set_signature_analysis_target(
    identify_secondary_objects_with_replacement_primary,
    _execute_identify_secondary_objects,
)


class IdentifySecondaryObjectsModule(
    AnswerClearSourceWhenRowsDeclareObjectNameCurrentPayloadMeasurementRecordMixin,
    SingleObjectLabelInputPolicy,
    OutputObjectThresholdMeasurementRecordRowsMixin,
    ObjectArtifactInputModule,
    ObjectArtifactOutputModule,
    ParentChildLineageArtifactOutputModule,
    MeasurementArtifactOutputModule,
    ThresholdSettingsModule,
):
    label_kwarg = "primary_labels"
    module_name = "IdentifySecondaryObjects"
    function_name = "identify_secondary_objects"
    function_variants = ("identify_secondary_objects_with_replacement_primary",)

    input_image_setting = "Select the input image"
    input_objects_setting = "Select the input objects"
    output_objects_setting = "Name the objects to be identified"
    method_setting = "Select the method to identify the secondary objects"
    distance_to_dilate_setting = (
        "Number of pixels by which to expand the primary objects"
    )
    regularization_factor_setting = "Regularization factor"
    fill_holes_setting = "Fill holes in identified objects?"
    discard_edge_objects_setting = (
        "Discard secondary objects touching the border of the image?"
    )
    discard_associated_primary_objects_setting = (
        "Discard the associated primary objects?"
    )
    replacement_primary_objects_setting = "Name the new primary objects"
    secondary_output_binding = SettingToKeywordBinding.output(
        output_objects_setting, ObjectLabelsArtifactType
    )
    replacement_primary_output_binding = SettingToKeywordBinding.output(
        replacement_primary_objects_setting, ObjectLabelsArtifactType
    )
    setting_bindings = (
        SettingToKeywordBinding.input(input_image_setting, ImageArtifactType),
        SettingToKeywordBinding.input(
            input_objects_setting,
            ObjectLabelsArtifactType,
            runtime_parameter_name="primary_labels",
        ),
        secondary_output_binding,
        replacement_primary_output_binding,
        SettingToKeywordBinding(method_setting, "method"),
        SettingToKeywordBinding(
            distance_to_dilate_setting,
            "distance_to_dilate",
        ),
        SettingToKeywordBinding(
            regularization_factor_setting,
            "regularization_factor",
        ),
        SettingToKeywordBinding(fill_holes_setting, "fill_holes"),
        SettingToKeywordBinding(
            discard_edge_objects_setting,
            "discard_edge_objects",
        ),
    )
    ignored_settings = (discard_associated_primary_objects_setting,)

    @classmethod
    def threshold_measurement_object_name(cls, request) -> str:
        """Qualify threshold rows by the secondary output declaration."""

        secondary_outputs = tuple(
            spec
            for spec in request.callable_contract.artifact_outputs.of_artifact_type(
                ObjectLabelsArtifactType
            )
            if not any(
                relation.replacement_primary_source() is not None
                for relation in spec.relations
            )
        )
        if len(secondary_outputs) != 1:
            raise ValueError(
                f"{cls.__name__} requires exactly one secondary object output, "
                f"got {[spec.name for spec in secondary_outputs]!r}."
            )
        return secondary_outputs[0].name

    @classmethod
    def replacement_primary_output_active(cls, module: ModuleBlock) -> bool:
        """Return the one declaration-owned replacement-primary condition."""

        discard_edge_value = cls.setting_value(
            module,
            cls.discard_edge_objects_setting,
        )
        discard_primary_value = cls.setting_value(
            module,
            cls.discard_associated_primary_objects_setting,
        )
        return (
            discard_edge_value is not None
            and discard_primary_value is not None
            and parse_cellprofiler_bool(discard_edge_value)
            and parse_cellprofiler_bool(discard_primary_value)
        )

    @classmethod
    def active_artifact_bindings(cls, module=None, *, invocation_key=None):
        """Expose replacement primaries only for the active module topology."""

        bindings = super().active_artifact_bindings(
            module,
            invocation_key=invocation_key,
        )
        if module is None or cls.replacement_primary_output_active(module):
            return bindings
        return tuple(
            binding
            for binding in bindings
            if binding is not cls.replacement_primary_output_binding
        )

    @classmethod
    def resolve_function(
        cls,
        module: ModuleBlock,
        *,
        contract,
        source_bindings,
    ) -> Callable[..., object]:
        """Select the callable from the module-owned replacement-primary setting."""

        del contract, source_bindings
        if cls.replacement_primary_output_active(module):
            return cls.require_callable(cls.function_variants[0])
        return cls.require_callable()

    @classmethod
    def _derived_identity_setting_records(
        cls,
        *,
        invocation,
        block_position,
        existing_records,
        step_context,
    ):
        """Reconstruct replacement-primary topology from the explicit callable."""


        setting_key = cls.normalize_setting_name(
            cls.discard_associated_primary_objects_setting
        )
        own_records = (
            (
                ModuleSetting(
                    cls.discard_associated_primary_objects_setting,
                    "Yes",
                ),
            )
            if invocation.contract.function_name == cls.function_variants[0]
            and setting_key
            not in cls._normalized_record_setting_names(existing_records)
            else ()
        )
        return (
            *own_records,
            *super()._derived_identity_setting_records(
                invocation=invocation,
                block_position=block_position,
                existing_records=(*existing_records, *own_records),
                step_context=step_context,
            ),
        )

    @staticmethod
    def segmentation_inputs(
        artifact_inputs: ArtifactSpecCollection,
    ) -> tuple[ArtifactSpec, ArtifactSpec]:
        """Return primary-object and image inputs from their nominal kinds."""

        object_inputs = artifact_inputs.for_artifact_type(
            ObjectLabelsArtifactType
        ).specs
        image_inputs = artifact_inputs.for_artifact_type(ImageArtifactType).specs
        if len(object_inputs) != 1 or len(image_inputs) != 1:
            raise ValueError(
                "IdentifySecondaryObjects requires one object and one image input, "
                f"got objects={object_inputs!r}, images={image_inputs!r}."
            )
        return object_inputs[0], image_inputs[0]

    @classmethod
    def finalize_artifact_contract_inputs(
        cls,
        module: ModuleBlock,
        *,
        invocation_key: FunctionInvocationKey,
        step_context: ArtifactDeclarationStepContext,
        artifact_inputs: ArtifactSpecCollection,
    ) -> tuple[ArtifactSpec, ...]:
        inputs = ArtifactSpecCollection(
            super().finalize_artifact_contract_inputs(
                module,
                invocation_key=invocation_key,
                step_context=step_context,
                artifact_inputs=artifact_inputs,
            )
        )
        object_input, image_input = cls.segmentation_inputs(inputs)
        projected_object_input = object_input.with_group_scope_relation(
            InputGroupLineageSourceRelation(source=image_input.ref())
        )
        return tuple(
            projected_object_input if spec.ref() == object_input.ref() else spec
            for spec in inputs.specs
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
        object_input, image_input = cls.segmentation_inputs(artifact_inputs)
        replacement_primary_active = cls.replacement_primary_output_active(module)
        output_name = required_setting_value(module, cls.output_objects_setting)
        output_objects = ArtifactSpec.output(
            output_name,
            ObjectLabelsArtifactType,
            relations=(SourceStackLineageSourceRelation(source=image_input.ref()),),
        )
        replacement_primary_objects = (
            ArtifactSpec.output(
                required_setting_value(
                    module,
                    cls.replacement_primary_objects_setting,
                ),
                ObjectLabelsArtifactType,
                relations=(
                    IdentifySecondaryObjectsReplacementPrimarySourceRelation(
                        source=object_input.ref()
                    ),
                ),
            )
            if replacement_primary_active
            else None
        )
        relationship_outputs = [
            cls.parent_child_relationship_output_artifact(
                module,
                step_context=step_context,
                parent=object_input,
                child=output_objects,
                lineage_source=image_input,
            )
        ]
        if replacement_primary_objects is not None:
            relationship_outputs.extend(
                (
                    cls.parent_child_relationship_output_artifact(
                        module,
                        step_context=step_context,
                        parent=object_input,
                        child=replacement_primary_objects,
                        lineage_source=image_input,
                    ),
                    cls.parent_child_relationship_output_artifact(
                        module,
                        step_context=step_context,
                        parent=replacement_primary_objects,
                        child=output_objects,
                        lineage_source=image_input,
                    ),
                )
            )
        inherited_outputs = super().artifact_contract_outputs(
            module,
            invocation_key=invocation_key,
            step_context=step_context,
            artifact_inputs=artifact_inputs,
        )
        owned_objects = tuple(
            spec for spec in (output_objects, replacement_primary_objects) if spec is not None
        )
        return (
            *cls.outputs_not_redeclared(
                inherited_outputs, (spec.ref() for spec in owned_objects)
            ),
            *relationship_outputs,
            *owned_objects,
        )

