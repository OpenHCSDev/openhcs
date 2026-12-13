"""Grid-label backends for CellProfiler-compatible processing."""

from __future__ import annotations

from arraypipe.artifacts.payload_kinds import (
    ImageArtifactType,
    ObjectLabelsArtifactType,
    SpatialGridArtifactType,
)
from arraypipe.artifacts.specs import ArtifactSpecCollection
from arraypipe.axes.axis_declarations import Axis
from arraypipe.callable.callable_contract import CallableContract
from arraypipe.callable.function_pattern_syntax import FunctionInvocationKey
from arraypipe.callable.invocation_artifacts import ArtifactDeclarationStepContext
from arraypipe.config.pipeline_config import StepSourceBindingsConfig
from arraypipe.measurements.runtime_spatial_grid import SpatialGrid
from arraypipe.payload.aligned_image_execution_modes import (
    FullStackExecution,
    ImagePayloadExecutionMode,
)
from arraypipe.registry import KeyedAutoRegistry


from collections.abc import Callable
from dataclasses import dataclass
from enum import Enum
from typing import Any, ClassVar

from arraypipe.steps.function_runtime import (
    RuntimeCallableArgument,
    RuntimeCallableKwargs,
)
from openhcs.interop.cellprofiler.parser_models import ModuleBlock
from openhcs.processing.backends.cellprofiler.segmentation.grid_execution import DefineGridCycleScope
from openhcs.interop.cellprofiler.settings_binder import SettingsBinder

from arraypipe.artifacts.relations import ArtifactSpecRelation, SourceStackLineageSourceRelation
from openhcs.interop.cellprofiler.cellprofiler_literals import (
    CellProfilerLiteralEnumMixin,
)
from openhcs.interop.cellprofiler.module_artifact_declarations import ObjectArtifactInputModule
from openhcs.interop.cellprofiler.module_callable_abi import CellProfilerModuleCallableABI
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


@dataclass(frozen=True, slots=True)
class DefineGridVariant(KeyedAutoRegistry, registry_key="function_name"):
    """Absorbed DefineGrid function variant bound to its declaring module.

    Each variant is a subclass keyed by the function it runs.
    """

    __registry__: ClassVar[dict[str, type[DefineGridVariant]]] = {}

    requires_object_input: ClassVar[bool]
    """The variant derives the grid from object labels."""

    module: ModuleBlock

    @staticmethod
    def from_module(module: ModuleBlock) -> DefineGridVariant:
        method = DefineGridManualModule.DefinitionMethod.from_literal(
            _setting_value(
                module,
                DefineGridManualModule.definition_method_setting,
                default=DefineGridManualModule.definition_method_default.value,
            )
        )
        variant_cls = (
            AutomaticGrid
            if method is DefineGridManualModule.DefinitionMethod.automatic
            else ManualGrid
        )
        return variant_cls(module)

    @staticmethod
    def for_function(function_name: str) -> type[DefineGridVariant]:
        return DefineGridVariant.__registry__[function_name]

    @classmethod
    def answer_requires_object_input(cls):
        """Answer requires_object_input branch on openhcs.processing.backends.cellprofiler.segmentation.grid.DefineGridVariant."""
        return ObjectLabelsArtifactType

    def handle_bind_settings(self, owner: type[DefineGridManualModule]) -> None:
        """Dispatch behavior for bind_settings."""
        pass

    def handle_define_grid_bound_kwargs(
        self, kwargs, binder: SettingsBinder
    ) -> None:
        """Dispatch behavior for define_grid_bound_kwargs."""
        pass


@dataclass(frozen=True, slots=True)
class ManualGrid(DefineGridVariant):
    """A grid placed from two coordinate pairs on an image."""

    function_name = "define_grid_manual"
    requires_object_input = False

    @classmethod
    def answer_requires_object_input(cls):
        return ImageArtifactType

    def handle_bind_settings(self, owner: type[DefineGridManualModule]) -> None:
        manual_method = optional_setting_value(
            self.module, owner.manual_definition_method_setting
        )
        if manual_method is not None and 'coordinate' not in manual_method.casefold():
            raise NotImplementedError('Headless DefineGrid supports coordinate-based manual grids only.')

    def handle_define_grid_bound_kwargs(
        self, kwargs, binder: SettingsBinder
    ) -> None:
        first_x, first_y = _coordinate_pair(_setting_value(self.module, DefineGridManualModule.first_coordinates_setting, default='100,100'))
        second_x, second_y = _coordinate_pair(_setting_value(self.module, DefineGridManualModule.second_coordinates_setting, default='200,200'))
        kwargs.update({'first_spot_x': first_x, 'first_spot_y': first_y, 'first_spot_row': TypedGridSetting(self.module, binder, DefineGridManualModule.first_row_setting, default='1').value, 'first_spot_col': TypedGridSetting(self.module, binder, DefineGridManualModule.first_column_setting, default='1').value, 'second_spot_x': second_x, 'second_spot_y': second_y, 'second_spot_row': TypedGridSetting(self.module, binder, DefineGridManualModule.second_row_setting, default='8').value, 'second_spot_col': TypedGridSetting(self.module, binder, DefineGridManualModule.second_column_setting, default='12').value})


@dataclass(frozen=True, slots=True)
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
    DefineGridVariant.from_module(module).handle_define_grid_bound_kwargs(kwargs, binder)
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

    @classmethod
    def match(
        cls,
        value: str,
        fragments_to_literal: dict[tuple[str, ...], str],
    ) -> str:
        return cls(
            value=value,
            fragments_to_literal=fragments_to_literal,
        ).literal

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
    return FragmentMatchedLiteral.match(
        value,
        {
            ("top", "left"): "top_left",
            ("bottom", "left"): "bottom_left",
            ("top", "right"): "top_right",
            ("bottom", "right"): "bottom_right",
        },
    )


def _grid_ordering(value: str) -> str:
    return FragmentMatchedLiteral.match(
        value,
        {("row",): "rows", ("column",): "columns"},
    )


def _grid_cycle_scope(value: str) -> DefineGridCycleScope:
    return DefineGridCycleScope(
        FragmentMatchedLiteral.match(
            value,
            {("once",): "once", ("each",): "each_cycle"},
        )
    )


class GridCycleScopeExecutionModePolicy(CellProfilerModuleCallableABI):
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

    class DefinitionMethod(CellProfilerLiteralEnumMixin, str, Enum):
        manual = "Manual"
        automatic = "Automatic"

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
        variant.handle_bind_settings(cls)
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


GridInfo = SpatialGrid


