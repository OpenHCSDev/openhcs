"""Grid-label backends for CellProfiler-compatible processing."""

from __future__ import annotations
from openhcs._registry import KeyedAutoRegistry
from openhcs.core.object_labels.object_label_storage import object_label_dense_array

import re
from abc import abstractmethod
from collections.abc import Callable
from dataclasses import dataclass
from enum import Enum
from typing import Any, ClassVar

import numpy as np
from openhcs.core.payload.aligned_image_payload import (
    FullStackExecution,
    ImagePayloadExecutionMode,
)
from metaclass_registry import AutoRegisterMeta
from openhcs.processing.backends.cellprofiler.segmentation.grid_shapes import (
    DiameterChoice,
    GridRuntimeDefinitionRequest,
    GridShapeStrategy,
    GridSpotReference,
    IdentifyObjectsInGridRequest,
    ShapeChoice,
    SpatialGridAutomaticDefinition,
    SpatialGridManualDefinition,
)
from openhcs.processing.backends.cellprofiler.shared._preparation import CellProfilerCallableKernelPreparation
from openhcs.interop.cellprofiler.settings_binder import SettingsBinder

from openhcs.core.artifacts.specs import ArtifactSpecCollection
from openhcs.core.artifacts.relations import (
    ArtifactSpecRelation,
    SourceStackLineageSourceRelation,
)
from openhcs.core.artifacts.kinds import (
    ImageArtifactType,
    ObjectLabelsArtifactType,
    SpatialGridArtifactType,
)
from openhcs.core.memory.decorators import numpy
from openhcs.core.measurements.measurement_row_materialization import (
    DataclassMeasurementColumnarRows,
)
from openhcs.core.pipeline.function_contracts import special_inputs
from openhcs.core.object_labels.runtime_object_labels import (
    ObjectLabelPayload,
    ObjectLabelValue,
)
from openhcs.core.object_labels.runtime_object_label_building import (
    SourceImageObjectLabelBuildRequest,
)
from openhcs.core.measurements.runtime_spatial_grid import (
    SpatialGrid,
    SpatialGridOrdering,
    SpatialGridOrigin,
)
from openhcs.interop.cellprofiler.cellprofiler_literals import (
    cellprofiler_enum_from_literal,
)
from openhcs.interop.cellprofiler.module_artifact_declarations import (
    MeasurementArtifactOutputModule,
    ObjectArtifactInputModule,
    LabelDimensionObjectArtifactOutputModule,
    PlaneRuntimeArtifactModule,
)
from openhcs.interop.cellprofiler.parser import ModuleBlock
from openhcs.core.steps.function_runtime import (
    RuntimeCallableArgument,
    RuntimeCallableKwargs,
)
from openhcs.interop.cellprofiler.setting_names import (
    SettingNameFamily,
    optional_setting_value,
)
from openhcs.interop.cellprofiler.settings_binder import (
    SettingsBinder,
    SettingToKeywordBinding,
    parse_cellprofiler_bool,
    parse_cellprofiler_int,
)
from openhcs.core.callable.processing_contracts import (
    Pure2DContract,
)
from openhcs.core.axes.axis_declarations import Axis
from openhcs.core.payload.runtime_image_values import ImagePayload

from openhcs.core.artifacts.specs import ArtifactSpec
from openhcs.core.callable.function_patterns import FunctionInvocationKey
from openhcs.core.callable.invocation_artifacts import ArtifactDeclarationStepContext
from openhcs.core.callable.callable_contract import CallableContract
from openhcs.core.config.pipeline_config import StepSourceBindingsConfig
class DefineGridCycleScopeFromSettingDispatchCase(
    KeyedAutoRegistry,
    registry_key="case",
):
    __registry__: ClassVar[dict[object, type[DefineGridCycleScopeFromSettingDispatchCase]]] = {}

    @abstractmethod
    def apply(_dispatch_strategy, cls, value, default):
        raise NotImplementedError


class EachDefineGridCycleScopeFromSettingDispatchCase(DefineGridCycleScopeFromSettingDispatchCase):
    case = 'each'

    def apply(_dispatch_strategy, cls, value, default):
        return cls.EACH_CYCLE


class EachCycleDefineGridCycleScopeFromSettingDispatchCase(EachDefineGridCycleScopeFromSettingDispatchCase):
    case = 'each_cycle'


class OnceDefineGridCycleScopeFromSettingDispatchCase(DefineGridCycleScopeFromSettingDispatchCase):
    case = 'once'

    def apply(_dispatch_strategy, cls, value, default):
        return cls.ONCE


class DefineGridCycleScope(str, Enum):
    """Closed DefineGrid execution scopes from CellProfiler."""

    EACH_CYCLE = "each_cycle"
    ONCE = "once"

    @classmethod
    def from_setting(
        cls, value: object, *, default: DefineGridCycleScope = EACH_CYCLE
    ) -> DefineGridCycleScope:
        if value is None:
            return default
        if isinstance(value, cls):
            return value
        if isinstance(value, Enum):
            value = value.value
        normalized = re.sub("[^a-z0-9]+", "_", str(value).strip().lower()).strip("_")
        _dispatch_case_type = DefineGridCycleScopeFromSettingDispatchCase.__registry__.get(normalized)
        if _dispatch_case_type is None:
            return cls(normalized)
        return _dispatch_case_type().apply(cls, value, default)


class DefineGridVariant(KeyedAutoRegistry, registry_key="function_name"):
    """Absorbed DefineGrid function variant.

    Each variant is a subclass keyed by the function it runs.
    """

    __registry__: ClassVar[dict[str, type[DefineGridVariant]]] = {}

    requires_object_input: ClassVar[bool]
    """The variant derives the grid from object labels."""

    @staticmethod
    def from_module(module: ModuleBlock) -> type[DefineGridVariant]:
        method = DefineGridManualModule.DefinitionMethod.from_literal(
            _setting_value(
                module,
                DefineGridManualModule.definition_method_setting,
                default=DefineGridManualModule.definition_method_default.value,
            )
        )
        return (
            AutomaticGrid
            if method is DefineGridManualModule.DefinitionMethod.automatic
            else ManualGrid
        )

    @staticmethod
    def for_function(function_name: str) -> type[DefineGridVariant]:
        return DefineGridVariant.__registry__[function_name]

    @classmethod
    def answer_requires_object_input(cls):
        """Answer requires_object_input branch on openhcs.processing.backends.cellprofiler.segmentation.grid.DefineGridVariant."""
        return ObjectLabelsArtifactType

    @classmethod
    def handle_bind_settings(cls, module, owner: type[DefineGridManualModule]) -> None:
        """Dispatch behavior for bind_settings."""
        pass

    @classmethod
    def handle_define_grid_bound_kwargs(cls, module: ModuleBlock, kwargs, binder: SettingsBinder) -> None:
        """Dispatch behavior for define_grid_bound_kwargs."""
        pass


class ManualGrid(DefineGridVariant):
    """A grid placed from two coordinate pairs on an image."""

    function_name = "define_grid_manual"
    requires_object_input = False

    @classmethod
    def answer_requires_object_input(cls):
        return ImageArtifactType

    @classmethod
    def handle_bind_settings(cls, module, owner: type[DefineGridManualModule]) -> None:
        manual_method = optional_setting_value(module, owner.manual_definition_method_setting)
        if manual_method is not None and 'coordinate' not in manual_method.casefold():
            raise NotImplementedError('Headless DefineGrid supports coordinate-based manual grids only.')

    @classmethod
    def handle_define_grid_bound_kwargs(cls, module: ModuleBlock, kwargs, binder: SettingsBinder) -> None:
        first_x, first_y = _coordinate_pair(_setting_value(module, DefineGridManualModule.first_coordinates_setting, default='100,100'))
        second_x, second_y = _coordinate_pair(_setting_value(module, DefineGridManualModule.second_coordinates_setting, default='200,200'))
        kwargs.update({'first_spot_x': first_x, 'first_spot_y': first_y, 'first_spot_row': TypedGridSetting(module, binder, DefineGridManualModule.first_row_setting, default='1').value, 'first_spot_col': TypedGridSetting(module, binder, DefineGridManualModule.first_column_setting, default='1').value, 'second_spot_x': second_x, 'second_spot_y': second_y, 'second_spot_row': TypedGridSetting(module, binder, DefineGridManualModule.second_row_setting, default='8').value, 'second_spot_col': TypedGridSetting(module, binder, DefineGridManualModule.second_column_setting, default='12').value})


class AutomaticGrid(DefineGridVariant):
    """A grid derived from previously identified objects."""

    function_name = "define_grid_automatic"
    requires_object_input = True


def define_grid_bound_kwargs(
    module: ModuleBlock, binder: SettingsBinder
) -> dict[str, Any]:
    """Return kwargs for the absorbed DefineGrid variant."""
    kwargs = {
        "grid_rows": TypedGridSetting(
            module, binder, DefineGridManualModule.rows_setting, default="8"
        ).value,
        "grid_columns": TypedGridSetting(
            module, binder, DefineGridManualModule.columns_setting, default="12"
        ).value,
        "origin": _grid_origin(
            _setting_value(
                module,
                DefineGridManualModule.origin_setting,
                default="Top left",
            )
        ),
        "ordering": _grid_ordering(
            _setting_value(
                module,
                DefineGridManualModule.ordering_setting,
                default="Rows",
            )
        ),
        "cycle_scope": _grid_cycle_scope(
            _setting_value(
                module,
                DefineGridManualModule.cycle_scope_setting,
                default="Each cycle",
            )
        ),
    }
    DefineGridVariant.from_module(module).handle_define_grid_bound_kwargs(module, kwargs, binder)
    return kwargs


@dataclass(frozen=True, slots=True)
class TypedGridSetting:
    """Nominal parser request for one typed grid setting."""

    module: ModuleBlock
    binder: SettingsBinder
    setting_name: str
    default: str

    @property
    def value(self) -> Any:
        return self.binder.parse_value(
            self.setting_name,
            _setting_value(self.module, self.setting_name, default=self.default),
        )


@dataclass(frozen=True, slots=True)
class FragmentMatchedLiteral:
    """Nominal owner for CP grid literal matching by normalized word fragments."""

    value: str
    fragments_to_literal: dict[tuple[str, ...], str]

    @property
    def literal(self) -> str:
        normalized = self.value.strip().lower()
        for fragments, literal in self.fragments_to_literal.items():
            if all((fragment in normalized for fragment in fragments)):
                return literal
        raise ValueError(f"Unsupported grid setting value: {self.value!r}.")


def _setting_value(
    module: ModuleBlock,
    setting_name: str | SettingNameFamily,
    *,
    default: str,
) -> str:
    return optional_setting_value(module, setting_name) or default


def _coordinate_pair(value: str) -> tuple[int, int]:
    parts = [part.strip() for part in value.split(",")]
    if len(parts) != 2:
        raise ValueError(f"Grid coordinate must be x,y, got {value!r}.")
    return (int(float(parts[0])), int(float(parts[1])))


def _grid_origin(value: str) -> str:
    return FragmentMatchedLiteral(
        value=value,
        fragments_to_literal={
            ("top", "left"): "top_left",
            ("bottom", "left"): "bottom_left",
            ("top", "right"): "top_right",
            ("bottom", "right"): "bottom_right",
        },
    ).literal


def _grid_ordering(value: str) -> str:
    return FragmentMatchedLiteral(
        value=value, fragments_to_literal={("row",): "rows", ("column",): "columns"}
    ).literal


def _grid_cycle_scope(value: str) -> DefineGridCycleScope:
    return DefineGridCycleScope(
        FragmentMatchedLiteral(
            value=value,
            fragments_to_literal={("once",): "once", ("each",): "each_cycle"},
        ).literal
    )


def _shape_choice(value: str) -> ShapeChoice:
    return ShapeChoice(
        FragmentMatchedLiteral(
            value=value,
            fragments_to_literal={
                ("rectangle",): ShapeChoice.RECTANGLE.value,
                ("circle", "forced"): ShapeChoice.CIRCLE_FORCED.value,
                ("circle", "natural"): ShapeChoice.CIRCLE_NATURAL.value,
                ("natural",): ShapeChoice.NATURAL.value,
            },
        ).literal
    )


def _diameter_choice(value: str) -> DiameterChoice:
    normalized = value.strip().lower()
    if "automatic" in normalized or normalized in SettingsBinder.GENERIC_BOOL_TRUE:
        return DiameterChoice.AUTOMATIC
    if "manual" in normalized or normalized in SettingsBinder.GENERIC_BOOL_FALSE:
        return DiameterChoice.MANUAL
    raise ValueError(f"Unsupported grid diameter choice: {value!r}.")


class GridCycleScopeExecutionModePolicy:
    """Honor DefineGrid's per-cycle versus once-only grid definition scope."""

    @classmethod
    def execution_mode(
        cls,
        default: type[ImagePayloadExecutionMode],
        *,
        image: RuntimeCallableArgument,
        kwargs: RuntimeCallableKwargs,
        variable_components: tuple[type[Axis], ...],
    ) -> type[ImagePayloadExecutionMode]:
        del cls, image, variable_components
        parameter_name = (
            DefineGridManualModule.cycle_scope_binding.require_parameter_name()
        )
        cycle_scope = DefineGridCycleScope.from_setting(
            kwargs[parameter_name] if parameter_name in kwargs else None
        )
        if cycle_scope is DefineGridCycleScope.ONCE:
            return FullStackExecution
        return default


class DefineGridManualModule(
    GridCycleScopeExecutionModePolicy,
    ObjectArtifactInputModule,
):
    module_name = "DefineGridManual"
    function_name = "define_grid_manual"
    validated = True
    aliases = ("DefineGrid",)
    function_variants = ("define_grid_automatic",)
    confidence = 0.0
    definition_method_setting: ClassVar[SettingNameFamily] = SettingNameFamily(
        "Select the method to define the grid"
    )
    rows_setting: ClassVar[str] = "Number of rows"
    columns_setting: ClassVar[str] = "Number of columns"
    origin_setting: ClassVar[str] = "Location of the first spot"
    ordering_setting: ClassVar[str] = "Order of the spots"
    first_coordinates_setting: ClassVar[str] = "Coordinates of the first cell"
    first_row_setting: ClassVar[str] = "Row number of the first cell"
    first_column_setting: ClassVar[str] = "Column number of the first cell"
    second_coordinates_setting: ClassVar[str] = "Coordinates of the second cell"
    second_row_setting: ClassVar[str] = "Row number of the second cell"
    second_column_setting: ClassVar[str] = "Column number of the second cell"
    cycle_scope_setting: ClassVar[str] = "Define a grid for which cycle?"
    manual_definition_method_setting: ClassVar[str] = (
        "Select the method to define the grid manually"
    )
    reuse_previous_grid_setting: ClassVar[str] = (
        "Use a previous grid if gridding fails?"
    )
    display_grid_image_setting: ClassVar[str] = (
        "Select the image on which to display the grid"
    )
    drawing_image_setting: ClassVar[SettingNameFamily] = SettingNameFamily(
        "Select the image to display when drawing",
        aliases=("Select the image to display",),
    )
    previous_objects_setting: ClassVar[str] = "Select the previously identified objects"
    retain_grid_image_setting: ClassVar[str] = "Retain an image of the grid?"
    grid_image_output_setting: ClassVar[str] = "Name the output image"
    grid_output_setting: ClassVar[str] = "Name the grid"
    display_grid_image_binding = SettingToKeywordBinding.input(
        display_grid_image_setting, ImageArtifactType
    )
    previous_objects_binding = SettingToKeywordBinding.input(
        previous_objects_setting,
        ObjectLabelsArtifactType,
        runtime_parameter_name="labels",
    )
    grid_image_output_binding = SettingToKeywordBinding.output(
        grid_image_output_setting, ImageArtifactType
    )
    grid_output_binding = SettingToKeywordBinding.output(
        grid_output_setting, SpatialGridArtifactType
    )
    ignored_settings = (drawing_image_setting,)
    _bound_kwargs = staticmethod(define_grid_bound_kwargs)

    class DefinitionMethod(str, Enum):
        manual = "Manual"
        automatic = "Automatic"

        @classmethod
        def from_literal(
            cls, value: DefineGridManualModule.DefinitionMethod | str
        ) -> DefineGridManualModule.DefinitionMethod:
            return cellprofiler_enum_from_literal(cls, value)

    definition_method_default = DefinitionMethod.manual
    cycle_scope_binding = SettingToKeywordBinding(
        cycle_scope_setting,
        "cycle_scope",
        _grid_cycle_scope,
    )
    setting_bindings: ClassVar[tuple[SettingToKeywordBinding, ...]] = (
        display_grid_image_binding,
        previous_objects_binding,
        grid_image_output_binding,
        grid_output_binding,
        SettingToKeywordBinding(rows_setting, "grid_rows", parse_cellprofiler_int),
        SettingToKeywordBinding(
            columns_setting,
            "grid_columns",
            parse_cellprofiler_int,
        ),
        SettingToKeywordBinding(origin_setting, "origin", _grid_origin),
        SettingToKeywordBinding(ordering_setting, "ordering", _grid_ordering),
        SettingToKeywordBinding(
            first_row_setting,
            "first_spot_row",
            parse_cellprofiler_int,
        ),
        SettingToKeywordBinding(
            first_column_setting,
            "first_spot_col",
            parse_cellprofiler_int,
        ),
        SettingToKeywordBinding(
            second_row_setting,
            "second_spot_row",
            parse_cellprofiler_int,
        ),
        SettingToKeywordBinding(
            second_column_setting,
            "second_spot_col",
            parse_cellprofiler_int,
        ),
        cycle_scope_binding,
        SettingToKeywordBinding(retain_grid_image_setting),
    )

    @classmethod
    def bind_settings(cls, module, *, binder):
        """Bind scalar rows and the two coordinate-pair compound rows."""

        variant = DefineGridVariant.from_module(module)
        variant.handle_bind_settings(module, cls)
        reuse_previous = optional_setting_value(module, cls.reuse_previous_grid_setting)
        if reuse_previous is not None and parse_cellprofiler_bool(reuse_previous):
            raise NotImplementedError(
                "Headless DefineGrid does not support previous-grid fallback."
            )
        bound = cls._bind_declared_settings(module, binder=binder)
        bound = bound.with_kwargs(cls._bound_kwargs(module, binder))
        bound = bound.with_consumed_settings(
            cls.definition_method_setting,
            cls.manual_definition_method_setting,
            cls.reuse_previous_grid_setting,
            cls.first_coordinates_setting,
            cls.second_coordinates_setting,
        )
        return cls._finalize_bound_settings(module, binder=binder, bound=bound)

    @classmethod
    def resolve_function(
        cls,
        module: ModuleBlock,
        *,
        contract: CallableContract,
        source_bindings: StepSourceBindingsConfig,
    ) -> Callable[..., object]:
        del contract, source_bindings
        return cls.require_callable(DefineGridVariant.from_module(module).function_name)

    @classmethod
    def active_artifact_bindings(
        cls,
        module: ModuleBlock,
        *,
        invocation_key: FunctionInvocationKey | None = None,
    ) -> tuple[SettingToKeywordBinding, ...]:
        """Expose the selected variant input and optional rendered grid."""

        bindings = super().active_artifact_bindings(
            module,
            invocation_key=invocation_key,
        )
        if invocation_key is None:
            raise TypeError("DefineGrid requires its exact invocation key.")
        requires_objects = DefineGridVariant.for_function(
            invocation_key.function_name
        ).requires_object_input
        retain_image = optional_setting_value(module, cls.retain_grid_image_setting)
        retain_image = retain_image is not None and parse_cellprofiler_bool(
            retain_image
        )
        return tuple(
            binding
            for binding in bindings
            if requires_objects or binding is not cls.previous_objects_binding
            if retain_image or binding is not cls.grid_image_output_binding
        )

    @classmethod
    def artifact_output_relations(
        cls,
        module: ModuleBlock,
        *,
        binding: SettingToKeywordBinding,
        name: str,
        invocation_key: FunctionInvocationKey,
        step_context: ArtifactDeclarationStepContext,
        artifact_inputs: ArtifactSpecCollection,
        output_position: int,
    ) -> tuple[ArtifactSpecRelation, ...]:
        """Bind grid geometry to the image or objects that define its domain."""

        if binding is not cls.grid_output_binding:
            return super().artifact_output_relations(
                module,
                binding=binding,
                name=name,
                invocation_key=invocation_key,
                step_context=step_context,
                artifact_inputs=artifact_inputs,
                output_position=output_position,
            )
        del module, name, step_context, output_position
        variant = DefineGridVariant.for_function(invocation_key.function_name)
        source_type = (
            variant.answer_requires_object_input()
        )
        sources = artifact_inputs.of_artifact_type(source_type)
        if len(sources) != 1:
            raise ValueError(
                f"{variant.function_name} requires exactly one {source_type.value} "
                f"grid-domain source, got {tuple(spec.ref() for spec in sources)!r}."
            )
        return (SourceStackLineageSourceRelation(source=sources[0].ref()),)


class IdentifyObjectsInGridModule(
    PlaneRuntimeArtifactModule,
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


GridInfo = SpatialGrid


@numpy(contract=Pure2DContract)
def define_grid_manual(
    image: np.ndarray,
    grid_rows: int = 8,
    grid_columns: int = 12,
    first_spot_x: int = 100,
    first_spot_y: int = 100,
    first_spot_row: int = 1,
    first_spot_col: int = 1,
    second_spot_x: int = 200,
    second_spot_y: int = 200,
    second_spot_row: int = 8,
    second_spot_col: int = 12,
    origin: SpatialGridOrigin = SpatialGridOrigin.TOP_LEFT,
    ordering: SpatialGridOrdering = SpatialGridOrdering.BY_ROWS,
    cycle_scope: DefineGridCycleScope = DefineGridCycleScope.EACH_CYCLE,
) -> tuple[np.ndarray, SpatialGrid]:
    """Define a CellProfiler grid manually from two spot references.

    Args:
        first_spot_x: Horizontal pixel coordinate of the first reference spot.
        first_spot_y: Vertical pixel coordinate of the first reference spot.
        second_spot_x: Horizontal pixel coordinate of the second reference spot.
        second_spot_y: Vertical pixel coordinate of the second reference spot.
    """
    if not isinstance(cycle_scope, DefineGridCycleScope):
        raise TypeError(
            "define_grid_manual cycle_scope must be DefineGridCycleScope, "
            f"got {type(cycle_scope).__name__}."
        )
    grid = SpatialGridManualDefinition(
        rows=grid_rows,
        columns=grid_columns,
        first_spot=GridSpotReference(
            first_spot_x, first_spot_y, first_spot_row, first_spot_col
        ),
        second_spot=GridSpotReference(
            second_spot_x, second_spot_y, second_spot_row, second_spot_col
        ),
        origin=origin,
        ordering=ordering,
        image_shape_yx=tuple((int(value) for value in image.shape[-2:])),
    ).spatial_grid()
    return (image, grid)


@numpy(contract=Pure2DContract)
@special_inputs("labels")
def define_grid_automatic(
    image: np.ndarray,
    labels: ObjectLabelValue,
    grid_rows: int = 8,
    grid_columns: int = 12,
    origin: SpatialGridOrigin = SpatialGridOrigin.TOP_LEFT,
    ordering: SpatialGridOrdering = SpatialGridOrdering.BY_ROWS,
    cycle_scope: DefineGridCycleScope = DefineGridCycleScope.EACH_CYCLE,
) -> tuple[np.ndarray, SpatialGrid]:
    """Define a CellProfiler grid from object-label centroid extrema.

    Args:
        labels: Object-label plane whose centroid extrema establish the grid;
            at least two labeled objects are required.
    """
    if not isinstance(cycle_scope, DefineGridCycleScope):
        raise TypeError(
            "define_grid_automatic cycle_scope must be DefineGridCycleScope, "
            f"got {type(cycle_scope).__name__}."
        )
    grid = SpatialGridAutomaticDefinition(
        rows=grid_rows,
        columns=grid_columns,
        labels=object_label_dense_array(labels, dtype=np.int32),
        origin=origin,
        ordering=ordering,
        image_shape_yx=tuple((int(value) for value in image.shape[-2:])),
    ).spatial_grid()
    return (image, grid)


@numpy(contract=Pure2DContract)
@special_inputs("topology_inputs")
def identify_objects_in_grid(
    image: ImagePayload,
    topology_inputs: tuple[SpatialGrid | ObjectLabelValue, ...],
    grid_rows: int = 8,
    grid_columns: int = 12,
    x_spacing: float = 100.0,
    y_spacing: float = 100.0,
    x_origin: float = 50.0,
    y_origin: float = 50.0,
    shape_choice: ShapeChoice = ShapeChoice.RECTANGLE,
    diameter_choice: DiameterChoice = DiameterChoice.MANUAL,
    circle_diameter: int = 20,
) -> tuple[np.ndarray, DataclassMeasurementColumnarRows, ObjectLabelPayload]:
    """Identify objects within each section of a grid pattern.

    Args:
        topology_inputs: The authoritative ``SpatialGrid`` followed, for natural
            shapes only, by the guiding object-label value.
        grid_rows: Compatibility row-count fallback; the supplied ``SpatialGrid``
            takes precedence.
        grid_columns: Compatibility column-count fallback; the supplied
            ``SpatialGrid`` takes precedence.
        x_spacing: Compatibility horizontal spot spacing in pixels; the supplied
            ``SpatialGrid`` takes precedence.
        y_spacing: Compatibility vertical spot spacing in pixels; the supplied
            ``SpatialGrid`` takes precedence.
        x_origin: Compatibility horizontal center coordinate of the first spot;
            the supplied ``SpatialGrid`` takes precedence.
        y_origin: Compatibility vertical center coordinate of the first spot;
            the supplied ``SpatialGrid`` takes precedence.
    """
    shape_strategy = GridShapeStrategy.for_enum_member(shape_choice)
    expected_input_count = 2 if shape_strategy.requires_guides else 1
    if len(topology_inputs) != expected_input_count:
        required_inputs = (
            "a spatial grid and one guiding object-label value"
            if shape_strategy.requires_guides
            else "a spatial grid"
        )
        raise ValueError(
            f"IdentifyObjectsInGrid shape {shape_choice!r} requires exactly "
            f"{expected_input_count} topology input(s): {required_inputs}; got "
            f"{len(topology_inputs)}."
        )
    grid = topology_inputs[0]
    if not isinstance(grid, SpatialGrid):
        raise TypeError(
            "IdentifyObjectsInGrid topology input 0 must be SpatialGrid, "
            f"got {type(grid).__name__}."
        )
    guiding_labels = (
        object_label_dense_array(topology_inputs[1], dtype=np.int32)
        if shape_strategy.requires_guides
        else None
    )
    return IdentifyObjectsInGridRequest.from_runtime(
        image=image,
        grid_definition=GridRuntimeDefinitionRequest(
            image_shape=image.shape,
            grid=grid,
            grid_rows=grid_rows,
            grid_columns=grid_columns,
            x_spacing=x_spacing,
            y_spacing=y_spacing,
            x_origin=x_origin,
            y_origin=y_origin,
        ),
        shape_choice=shape_choice,
        diameter_choice=diameter_choice,
        circle_diameter=circle_diameter,
        guiding_labels=guiding_labels,
    ).execute()


class GridKernelPreparation(
    CellProfilerCallableKernelPreparation, metaclass=AutoRegisterMeta
):
    """Own persistent grid-definition and grid-object kernel readiness."""

    def execute(self) -> None:
        """Compile grid-label kernels before timed execution."""
        image = np.zeros((64, 64), dtype=np.float32)
        grid = SpatialGrid(
            name="Grid",
            rows=4,
            columns=4,
            x_spacing=16.0,
            y_spacing=16.0,
            x_origin=8.0,
            y_origin=8.0,
        )
        guide_labels = np.zeros((64, 64), dtype=np.int32)
        guide_labels[8:18, 8:18] = 1
        guide_labels[24:34, 24:34] = 2
        guide_payload = SourceImageObjectLabelBuildRequest(
            image=image,
            labels=guide_labels,
            declared_object_count=2,
            declared_object_ids=(1, 2),
        ).payload()
        for writable in (True, False):
            guide_labels.setflags(write=writable)
            define_grid_automatic.__wrapped__(image, labels=guide_payload)
            for shape_choice in ShapeChoice:
                strategy = GridShapeStrategy.for_enum_member(shape_choice)
                topology_inputs = (
                    (grid, guide_payload) if strategy.requires_guides else (grid,)
                )
                identify_objects_in_grid.__wrapped__(
                    image,
                    topology_inputs=topology_inputs,
                    shape_choice=shape_choice,
                )


def prepare_grid_kernels() -> None:
    """Prepare the kernels through their declared registry obligation."""
    GridKernelPreparation().prepare()


define_grid_automatic.__openhcs_prepare__ = prepare_grid_kernels
identify_objects_in_grid.__openhcs_prepare__ = prepare_grid_kernels


