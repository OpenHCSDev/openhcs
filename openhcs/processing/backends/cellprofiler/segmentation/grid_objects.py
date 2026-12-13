from __future__ import annotations

from typing import ClassVar

from arraypipe.artifacts.payload_kinds import (
    ObjectLabelsArtifactType,
    SpatialGridArtifactType,
)
from arraypipe.artifacts.specs import ArtifactSpec, ArtifactSpecCollection
from arraypipe.callable.callable_contract import CallableContract
from arraypipe.callable.function_pattern_syntax import FunctionInvocationKey
from arraypipe.callable.invocation_artifacts import ArtifactDeclarationStepContext

from openhcs.interop.cellprofiler.module_artifact_declarations import (
    MeasurementArtifactOutputModule,
    ObjectArtifactInputModule,
)
from openhcs.interop.cellprofiler.module_object_artifact_declarations import LabelDimensionObjectArtifactOutputModule
from openhcs.interop.cellprofiler.parser_models import ModuleBlock
from openhcs.interop.cellprofiler.setting_names import SettingNameFamily
from openhcs.interop.cellprofiler.settings_binder import (
    SettingsBinder,
    SettingToKeywordBinding,
    parse_cellprofiler_int,
)
from openhcs.processing.backends.cellprofiler.segmentation.grid import FragmentMatchedLiteral
from openhcs.processing.backends.cellprofiler.segmentation.grid_shapes import (
    DiameterChoice,
    GridShapeStrategy,
    ShapeChoice,
)


def _shape_choice(value: str) -> ShapeChoice:
    return ShapeChoice(
        FragmentMatchedLiteral.match(
            value,
            {
                ("rectangle",): ShapeChoice.RECTANGLE.value,
                ("circle", "forced"): ShapeChoice.CIRCLE_FORCED.value,
                ("circle", "natural"): ShapeChoice.CIRCLE_NATURAL.value,
                ("natural",): ShapeChoice.NATURAL.value,
            },
        )
    )


def _diameter_choice(value: str) -> DiameterChoice:
    normalized = value.strip().lower()
    if "automatic" in normalized or normalized in SettingsBinder.GENERIC_BOOL_TRUE:
        return DiameterChoice.AUTOMATIC
    if "manual" in normalized or normalized in SettingsBinder.GENERIC_BOOL_FALSE:
        return DiameterChoice.MANUAL
    raise ValueError(f"Unsupported grid diameter choice: {value!r}.")


class IdentifyObjectsInGridModule(
    ObjectArtifactInputModule,
    MeasurementArtifactOutputModule,
    LabelDimensionObjectArtifactOutputModule,
):
    module_name = "IdentifyObjectsInGrid"
    function_name = "identify_objects_in_grid"

    grid_setting: ClassVar[SettingNameFamily] = SettingNameFamily(
        "Select the defined grid"
    )
    output_objects_setting: ClassVar[SettingNameFamily] = SettingNameFamily(
        "Name the objects to be identified"
    )
    guiding_objects_setting: ClassVar[SettingNameFamily] = SettingNameFamily(
        "Select the guiding objects"
    )
    shape_choice_setting: ClassVar[str] = "Select object shapes and locations"
    diameter_choice_setting: ClassVar[str] = (
        "Specify the circle diameter automatically?"
    )
    circle_diameter_setting: ClassVar[str] = "Circle diameter"
    guiding_objects_default: ClassVar[str] = "None"
    grid_binding = SettingToKeywordBinding.input(
        grid_setting, SpatialGridArtifactType, runtime_parameter_name="topology_inputs"
    )
    guiding_objects_binding = SettingToKeywordBinding.input(
        guiding_objects_setting,
        ObjectLabelsArtifactType,
        runtime_parameter_name="topology_inputs",
    )
    output_objects_binding = SettingToKeywordBinding.output(
        output_objects_setting,
        ObjectLabelsArtifactType,
    )
    setting_bindings: ClassVar[tuple[SettingToKeywordBinding, ...]] = (
        grid_binding,
        guiding_objects_binding,
        output_objects_binding,
        SettingToKeywordBinding(shape_choice_setting, "shape_choice", _shape_choice),
        SettingToKeywordBinding(
            diameter_choice_setting,
            "diameter_choice",
            _diameter_choice,
        ),
        SettingToKeywordBinding(
            circle_diameter_setting,
            "circle_diameter",
            parse_cellprofiler_int,
        ),
    )

    @classmethod
    def invocation_domain_inputs(
        cls,
        contract: CallableContract,
        declared_inputs: tuple[ArtifactSpec, ...],
    ) -> tuple[ArtifactSpec, ...]:
        """Guided shapes execute in their declared guiding-object domain."""

        guiding_inputs = ArtifactSpecCollection(declared_inputs).of_artifact_type(
            ObjectLabelsArtifactType
        )
        if guiding_inputs:
            if len(guiding_inputs) != 1:
                raise ValueError(
                    "IdentifyObjectsInGrid requires exactly one guiding-object "
                    f"domain, got {tuple(spec.ref() for spec in guiding_inputs)!r}."
                )
            return guiding_inputs
        return super().invocation_domain_inputs(contract, declared_inputs)

    @classmethod
    def active_artifact_bindings(
        cls,
        module: ModuleBlock | None = None,
        *,
        invocation_key: FunctionInvocationKey | None = None,
    ) -> tuple[SettingToKeywordBinding, ...]:
        """Declare the guide role required by the module's explicit shape."""

        bindings = super().active_artifact_bindings(
            module,
            invocation_key=invocation_key,
        )
        if module is None:
            return bindings
        shape_choice = _shape_choice(
            cls.setting_value(module, cls.shape_choice_setting)
            or ShapeChoice.RECTANGLE.value
        )
        if not GridShapeStrategy.for_enum_member(shape_choice).requires_guides:
            return tuple(
                binding
                for binding in bindings
                if binding is not cls.guiding_objects_binding
            )
        return bindings

    @classmethod
    def artifact_contract_inputs(
        cls,
        module: ModuleBlock,
        *,
        invocation_key: FunctionInvocationKey,
        step_context: ArtifactDeclarationStepContext,
    ) -> tuple[ArtifactSpec, ...]:
        """Anchor unguided grid labels in the current main-flow image domain."""

        declared_inputs = super().artifact_contract_inputs(
            module,
            invocation_key=invocation_key,
            step_context=step_context,
        )
        shape_choice = _shape_choice(
            cls.setting_value(module, cls.shape_choice_setting)
            or ShapeChoice.RECTANGLE.value
        )
        if GridShapeStrategy.for_enum_member(shape_choice).requires_guides:
            return declared_inputs
        spatial_grids = ArtifactSpecCollection(declared_inputs).of_artifact_type(
            SpatialGridArtifactType
        )
        if len(spatial_grids) != 1:
            raise ValueError(
                f"IdentifyObjectsInGrid shape {shape_choice!r} requires exactly "
                "one spatial-grid input."
            )
        declared_grid = spatial_grids[0]
        produced_grid = step_context.available_artifacts.by_name_and_artifact_type(
            declared_grid.name,
            SpatialGridArtifactType,
        )
        if produced_grid is None:
            raise ValueError(
                f"IdentifyObjectsInGrid cannot resolve spatial grid "
                f"{declared_grid.name!r} from available artifact producers."
            )
        lineage_refs = produced_grid.group_scope_sources()
        if len(lineage_refs) != 1:
            raise ValueError(
                f"IdentifyObjectsInGrid shape {shape_choice!r} requires its "
                "spatial grid to declare exactly one source domain, got "
                f"{lineage_refs!r}."
            )
        lineage_ref = lineage_refs[0]
        lineage_source = step_context.main_flow_artifacts.by_ref(lineage_ref)
        if lineage_source is None:
            raise ValueError(
                f"IdentifyObjectsInGrid grid lineage {lineage_ref!r} is not in "
                "the current main-flow image domain."
            )
        return (*declared_inputs, lineage_source)
