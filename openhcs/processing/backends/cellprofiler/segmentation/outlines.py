"""Object outline backends for CellProfiler-compatible processing."""

from __future__ import annotations
from openhcs.core.payload.aligned_image_payload import (
    FullStackExecution,
    ImagePayloadExecutionMode,
)
from openhcs.interop.cellprofiler.setting_names import (
    required_setting_value,
    setting_values,
    SettingNameFamily,
    block_setting_value,
    normalized_symbol_name,
    repeating_setting_blocks,
    setting_name_matches,
    setting_names,
)
from openhcs.interop.cellprofiler.settings_binder import (
    SettingToKeywordBinding,
    parse_cellprofiler_bool,
    parse_cellprofiler_float,
)
from abc import ABC, abstractmethod
from collections.abc import Sequence
from dataclasses import dataclass, replace
from enum import Enum
from typing import TYPE_CHECKING, Any
import numpy as np
from metaclass_registry import AutoRegisterMeta
from openhcs.processing.backends.cellprofiler.image_processing.color import coerce_rgb_color
from openhcs.processing.backends.cellprofiler.shared._backend import (
    CellProfilerBackendStrategyMixin,
    CentrosomeBackendProvider,
    NumbaBackendProvider,
)
from openhcs.utils.numba_runtime import njit
from openhcs.constants.constants import MemoryType
from openhcs.core.artifacts.specs import ArtifactSpec, ArtifactSpecCollection
from openhcs.core.artifacts.kinds import (
    ArtifactType,
    ImageArtifactType,
    ObjectLabelsArtifactType,
)
from openhcs.core.artifacts.relations import SourceStackLineageSourceRelation
from openhcs.core.payload.runtime_array_values import RuntimeArrayData
from openhcs.core.steps.function_runtime import RuntimeCallableKwargs
from openhcs.core.memory.decorators import numpy
from openhcs.core.pipeline.function_contracts import (object_label_input_execution_mode, special_inputs)
from python_introspect import public_names_from_objects
from openhcs.core.object_labels.runtime_object_labels import (
    ObjectLabelValue,
    ObjectLabelStorageStrategy,
    object_label_dense_array,
)
from openhcs.interop.cellprofiler.settings_binder import coerce_cellprofiler_enum
from openhcs.interop.cellprofiler.module_declarations import ValidatedHighConfidenceModule
from openhcs.processing.backends.cellprofiler.object_analysis.object_images import (
    ImageMode,
    ImageModeRenderer,
)
from openhcs.interop.cellprofiler.module_settings import (
    BoundModuleSettings,
)
from openhcs.interop.cellprofiler.module_declarations import (
    CellProfilerModule,
)
from openhcs.interop.cellprofiler.module_artifact_declarations import (
    ObjectArtifactInputModule,
    PlaneRuntimeArtifactModule,
)
from openhcs.interop.cellprofiler.runtime.object_input_policies import (
    ObjectLabelsInputBindingMixin,
)
from openhcs.interop.cellprofiler.parser import ModuleBlock, ModuleSetting
from openhcs.core.axes.axis_declarations import Axis
from openhcs.core.pipeline.function_contracts import (
    MatchImageStackLabels,
)

from openhcs.core.callable.function_patterns import (
FunctionInvocationKey,
NormalizedFunctionItem,
)
from openhcs.core.callable.invocation_artifacts import ArtifactDeclarationStepContext
class OutlineSourceKind(str, Enum):
    """Nominal source kind for one OverlayOutlines row."""

    IMAGE = "image"
    OBJECTS = "objects"

    @property
    def is_image(self) -> bool:
        return self is type(self).IMAGE

    @property
    def is_objects(self) -> bool:
        return self is type(self).OBJECTS

    @property
    def artifact_type(self) -> type[ArtifactType]:
        if self is type(self).IMAGE:
            return ImageArtifactType
        return ObjectLabelsArtifactType

    def resolve_row_input_name(
        self, row: OverlayOutlinesModule.OutlineRow
    ) -> str:
        """Return the required outline input name for this source kind."""
        if self is type(self).IMAGE:
            return row.require_image_name()
        return row.require_objects_name()


class OverlayObjectsModule(
    ValidatedHighConfidenceModule, PlaneRuntimeArtifactModule,
    ObjectArtifactInputModule,
    CellProfilerModule,
):
    module_name = "OverlayObjects"
    function_name = "overlay_objects"
    input_image_setting = SettingNameFamily(
        "Select the input image", aliases=("Input",)
    )
    input_objects_setting = SettingNameFamily(
        "Select objects to display", aliases=("Objects",)
    )
    output_image_setting = SettingNameFamily("Name the output image")
    input_objects_binding = SettingToKeywordBinding.input(
        input_objects_setting,
        ObjectLabelsArtifactType,
        runtime_parameter_name="labels",
    )
    setting_bindings = (
        SettingToKeywordBinding.input(input_image_setting, ImageArtifactType),
        input_objects_binding,
        SettingToKeywordBinding("Opacity", "opacity", parse_cellprofiler_float),
    )
    ignored_settings = (output_image_setting,)

    @classmethod
    def execution_mode(
        cls,
        default: type[ImagePayloadExecutionMode],
        *,
        image: RuntimeArrayData,
        kwargs: RuntimeCallableKwargs,
        variable_components: tuple[type[Axis], ...],
    ) -> type[ImagePayloadExecutionMode]:
        """Preserve one payload-scoped object volume as one invocation."""

        del image, variable_components
        labels = kwargs[cls.input_objects_binding.require_runtime_parameter_name()]
        if (
            isinstance(labels, ObjectLabelValue)
            and labels.object_label_domain().scope.ids_span_payload
        ):
            return FullStackExecution
        return default


from openhcs.processing.backends.cellprofiler.image_processing.image_geometry import (
    align_binary_mask_to_shape,
    align_label_plane_to_shape,
)
from openhcs.core.callable.processing_contracts import (
    FlexibleContract,
)
from openhcs.core.axes.axis_declarations import ColourAxis
from openhcs.core.payload.payload_axes import (
    ColourSampleAxisSpec,
    PayloadAxes,
    PositionPresence,
)
from openhcs.core.payload.runtime_image_values import ImagePayload
from openhcs.processing.backends.cellprofiler.shared._backend import NumbaNumpyDefaultBackend


class OverlayOutlinesModule(
    ValidatedHighConfidenceModule, ObjectLabelsInputBindingMixin,
    ObjectArtifactInputModule,
):
    module_name = "OverlayOutlines"
    function_name = "overlay_outlines"
    blank_image_setting = "Display outlines on a blank image?"
    base_image_setting = "Select image on which to display outlines"
    output_image_setting = "Name the output image"
    display_mode_setting = SettingNameFamily(
        "Outline display mode", aliases=("Select outline display mode",)
    )
    max_type_setting = "Select method to determine brightness of outlines"
    line_mode_setting = "How to outline"
    outline_image_setting = SettingNameFamily(
        "Select outlines to display", aliases=("Select outline to display",)
    )
    objects_setting = SettingNameFamily(
        "Select objects to display", aliases=("Select object to display",)
    )
    source_kind_setting = "Load outlines from an image or objects?"
    color_setting = "Select outline color"
    base_image_binding = SettingToKeywordBinding.input(
        base_image_setting, ImageArtifactType
    )
    output_image_binding = SettingToKeywordBinding.output(
        output_image_setting, ImageArtifactType
    )
    source_kind_binding = SettingToKeywordBinding(
        source_kind_setting,
        "outline_source_kinds",
    )
    color_binding = SettingToKeywordBinding(color_setting, "outline_colors")
    outline_image_binding = SettingToKeywordBinding.input(
        outline_image_setting, ImageArtifactType, repeated=True
    )
    objects_binding = SettingToKeywordBinding.input(
        objects_setting,
        ObjectLabelsArtifactType,
        runtime_parameter_name="object_labels",
        repeated=True,
    )
    blank_image_binding = SettingToKeywordBinding(
        blank_image_setting,
        "blank_image",
        parse_cellprofiler_bool,
    )
    display_mode_binding = SettingToKeywordBinding(
        display_mode_setting,
        "display_mode",
    )
    max_type_binding = SettingToKeywordBinding(max_type_setting, "max_type")
    line_mode_binding = SettingToKeywordBinding(line_mode_setting, "line_mode")
    setting_bindings = (
        base_image_binding,
        outline_image_binding,
        objects_binding,
        output_image_binding,
        blank_image_binding,
        display_mode_binding,
        max_type_binding,
        line_mode_binding,
        source_kind_binding,
        color_binding,
    )

    @dataclass(frozen=True, slots=True)
    class OutlineRow:
        source_kind: OutlineSourceKind
        image_name: str | None
        objects_name: str | None
        color: str

        def require_image_name(self) -> str:
            if self.image_name is None:
                raise RuntimeError("Image outline row has no image input.")
            return self.image_name

        def require_objects_name(self) -> str:
            if self.objects_name is None:
                raise RuntimeError("Object outline row has no object input.")
            return self.objects_name

        @property
        def input_name(self) -> str:
            return self.source_kind.resolve_row_input_name(self)

        @property
        def artifact_type(self) -> type[ArtifactType]:
            return self.source_kind.artifact_type

        def for_row_postprocess_bound_settings(self):
            """Handle row presence for OverlayOutlinesModule.postprocess_bound_settings."""
            if self.image_name is not None:
                yield self.image_name

        def for_row_postprocess_bound_settings_2(self):
            """Handle row presence for OverlayOutlinesModule.postprocess_bound_settings."""
            if self.objects_name is not None:
                yield self.objects_name

        def for_row_validate_outline_row(self, module: ModuleBlock) -> None:
            """Handle row presence for OverlayOutlinesModule._validate_outline_row."""
            if self.image_name is None:
                raise ValueError(f'Module {module.name}({module.module_num}) has an image outline row with no outline image input.')
            return

        def for_row_validate_outline_row_2(self, module: ModuleBlock) -> None:
            """Handle row presence for OverlayOutlinesModule._validate_outline_row."""
            if self.objects_name is None:
                raise ValueError(f'Module {module.name}({module.module_num}) has an object outline row with no object input.')

    @classmethod
    def postprocess_bound_settings(
        cls,
        module: ModuleBlock,
        bound: BoundModuleSettings,
    ) -> BoundModuleSettings:
        rows = cls.outline_rows(module)
        kwargs: dict[str, object] = {
            cls.blank_image_binding.require_parameter_name(): cls.uses_blank_image(
                module
            ),
            cls.display_mode_binding.require_parameter_name(): required_setting_value(
                module, cls.display_mode_binding.setting_name
            ),
            cls.line_mode_binding.require_parameter_name(): required_setting_value(
                module, cls.line_mode_binding.setting_name
            ),
            cls.max_type_binding.require_parameter_name(): required_setting_value(
                module, cls.max_type_binding.setting_name
            ),
            cls.source_kind_binding.require_parameter_name(): tuple(
                row.source_kind for row in rows
            ),
            cls.color_binding.require_parameter_name(): tuple(
                row.color for row in rows
            ),
        }
        image_names = tuple(_item for row in rows for _item in row.for_row_postprocess_bound_settings())
        object_names = tuple(_item for row in rows for _item in row.for_row_postprocess_bound_settings_2())
        if image_names:
            kwargs[cls.outline_image_binding.require_parameter_name()] = (
                image_names[0] if len(image_names) == 1 else image_names
            )
        if object_names:
            kwargs[cls.objects_binding.require_parameter_name()] = (
                object_names[0] if len(object_names) == 1 else object_names
            )
        return bound.with_kwargs(kwargs)

    @classmethod
    def _source_kinds(
        cls,
        module: ModuleBlock,
    ) -> tuple[OutlineSourceKind, ...]:
        source_kinds = tuple(
            coerce_cellprofiler_enum(OutlineSourceKind, value)
            for value in setting_values(module, cls.source_kind_setting)
        )
        if not source_kinds:
            raise ValueError("OverlayOutlines requires at least one outline row.")
        return source_kinds

    @classmethod
    def active_artifact_bindings(
        cls,
        module: ModuleBlock | None = None,
        *,
        invocation_key: FunctionInvocationKey | None = None,
    ) -> tuple[SettingToKeywordBinding, ...]:
        bindings = super().active_artifact_bindings(
            module,
            invocation_key=invocation_key,
        )
        if module is None:
            return bindings
        source_kinds = (
            cls._source_kinds(module)
            if setting_values(module, cls.source_kind_setting)
            else (OutlineSourceKind.OBJECTS,)
        )
        has_image_outlines = any(kind.is_image for kind in source_kinds)
        has_object_outlines = any(kind.is_objects for kind in source_kinds)
        return tuple(
            binding
            for binding in bindings
            if not cls.uses_blank_image(module) or binding is not cls.base_image_binding
            if has_image_outlines or binding is not cls.outline_image_binding
            if has_object_outlines or binding is not cls.objects_binding
        )

    @classmethod
    def finalize_module_blocks_for_invocation(
        cls,
        blocks,
        *,
        invocation: NormalizedFunctionItem,
        step_context: ArtifactDeclarationStepContext,
    ) -> tuple[ModuleBlock, ...]:
        """Reconstruct every ordered outline row on the nominal declaration."""

        blocks = super().finalize_module_blocks_for_invocation(
            blocks,
            invocation=invocation,
            step_context=step_context,
        )
        reconstructed_blocks = tuple(
            reconstructed
            for block in blocks
            if (reconstructed := cls._block_with_outline_rows(block)) is not None
        )
        return reconstructed_blocks

    @classmethod
    def _block_with_outline_rows(cls, block: ModuleBlock) -> ModuleBlock | None:
        source_kinds = cls._source_kinds(block)
        if len(cls._outline_names(block, setting=cls.outline_image_setting)) != sum(
            kind.is_image for kind in source_kinds
        ) or len(cls._outline_names(block, setting=cls.objects_setting)) != sum(
            kind.is_objects for kind in source_kinds
        ):
            return None
        rows = cls._outline_rows_from_columns(block)
        records = [
            record
            for record in block.iter_settings()
            if not (
                setting_name_matches(
                    record.name,
                    cls.source_kind_binding.setting_name,
                )
                or setting_name_matches(
                    record.name,
                    cls.color_binding.setting_name,
                )
                or setting_name_matches(
                    record.name,
                    cls.outline_image_binding.setting_name,
                )
                or setting_name_matches(
                    record.name,
                    cls.objects_binding.setting_name,
                )
            )
        ]
        for row in rows:
            records.extend(
                (
                    ModuleSetting(
                        setting_names(cls.outline_image_setting)[0],
                        row.image_name or "None",
                    ),
                    ModuleSetting(
                        setting_names(cls.objects_setting)[0],
                        row.objects_name or "None",
                    ),
                    ModuleSetting(
                        cls.source_kind_setting,
                        row.source_kind.value,
                    ),
                    ModuleSetting(cls.color_setting, row.color),
                )
            )
        return replace(
            block,
            setting_records=records,
        )

    @classmethod
    def _outline_colors(cls, block: ModuleBlock, row_count: int) -> tuple[str, ...]:
        colors = setting_values(block, cls.color_setting)
        if len(colors) == 1:
            return colors * row_count
        if len(colors) != row_count:
            raise ValueError(
                "OverlayOutlines colors must contain one shared value or one "
                f"value for each of {row_count} rows, got {colors!r}."
            )
        return colors

    @classmethod
    def _required_outline_names(
        cls,
        block: ModuleBlock,
        *,
        setting: str | SettingNameFamily,
        count: int,
    ) -> tuple[str, ...]:
        names = cls._outline_names(block, setting=setting)
        if len(names) != count:
            raise ValueError(
                "OverlayOutlines row reconstruction requires "
                f"{count} value(s) for {setting_names(setting)[0]!r}, got "
                f"{names!r}."
            )
        return names

    @classmethod
    def _outline_names(
        cls,
        block: ModuleBlock,
        *,
        setting: str | SettingNameFamily,
    ) -> tuple[str, ...]:
        return tuple(
            name
            for value in setting_values(block, setting)
            if (name := normalized_symbol_name(value)) is not None
        )

    @classmethod
    def uses_blank_image(cls, module: ModuleBlock) -> bool:
        return parse_cellprofiler_bool(
            required_setting_value(module, cls.blank_image_binding.setting_name)
        )

    @classmethod
    def base_image_name(cls, module: ModuleBlock) -> str | None:
        if cls.uses_blank_image(module):
            return None
        return required_setting_value(module, cls.base_image_setting)

    @classmethod
    def artifact_output_relations(
        cls,
        module: ModuleBlock,
        *,
        invocation_key,
        step_context,
        binding,
        name,
        artifact_inputs: ArtifactSpecCollection,
        output_position: int,
    ):
        """Anchor output provenance to the declared canvas source."""

        del invocation_key, step_context, binding, name, output_position
        base_image_name = cls.base_image_name(module)
        if base_image_name is None:
            first_row = cls.outline_rows(module)[0]
            source_name = first_row.input_name
            source_type = first_row.artifact_type
        else:
            source_name = base_image_name
            source_type = ImageArtifactType
        source = artifact_inputs.require_by_name_and_artifact_type(
            source_name,
            source_type,
        )
        return (SourceStackLineageSourceRelation(source=source.ref()),)

    @classmethod
    def outline_rows(
        cls, module: ModuleBlock
    ) -> tuple[OverlayOutlinesModule.OutlineRow, ...]:
        rows = (
            cls._ordered_outline_rows(module)
            if setting_values(module, cls.source_kind_setting)
            else cls._object_outline_rows(module)
        )
        if not rows:
            raise ValueError(
                f"Module {module.name}({module.module_num}) declares no OverlayOutlines rows."
            )
        return rows

    @classmethod
    def _object_outline_rows(
        cls,
        module: ModuleBlock,
    ) -> tuple[OverlayOutlinesModule.OutlineRow, ...]:
        """Return the CP3 object/color row schema in declared column order."""

        object_names = setting_values(module, cls.objects_setting)
        colors = setting_values(module, cls.color_setting)
        if len(object_names) != len(colors):
            raise ValueError(
                "OverlayOutlines object rows require one color per object: "
                f"objects={object_names!r}, colors={colors!r}."
            )
        return tuple(
            cls._outline_row_from_fields(
                module,
                image_name=None,
                objects_name=normalized_symbol_name(object_name),
                source_kind=OutlineSourceKind.OBJECTS,
                color=color,
            )
            for object_name, color in zip(object_names, colors, strict=True)
        )

    @classmethod
    def _ordered_outline_rows(
        cls, module: ModuleBlock
    ) -> tuple[OverlayOutlinesModule.OutlineRow, ...]:
        image_blocks = repeating_setting_blocks(
            module.iter_settings(), start_name=cls.outline_image_setting
        )
        if image_blocks and all(
            block_setting_value(block, cls.source_kind_setting, default="").strip()
            for block in image_blocks
        ):
            return tuple(
                (cls._outline_row_from_block(module, block) for block in image_blocks)
            )
        return cls._outline_rows_from_columns(module)

    @classmethod
    def _outline_rows_from_columns(
        cls,
        module: ModuleBlock,
    ) -> tuple[OverlayOutlinesModule.OutlineRow, ...]:
        source_kinds = cls._source_kinds(module)
        colors = cls._outline_colors(module, len(source_kinds))
        image_names = iter(
            cls._required_outline_names(
                module,
                setting=cls.outline_image_setting,
                count=sum(kind.is_image for kind in source_kinds),
            )
        )
        object_names = iter(
            cls._required_outline_names(
                module,
                setting=cls.objects_setting,
                count=sum(kind.is_objects for kind in source_kinds),
            )
        )
        return tuple(
            cls._outline_row_from_fields(
                module,
                image_name=(
                    next(image_names)
                    if source_kind.is_image
                    else None
                ),
                objects_name=(
                    next(object_names)
                    if source_kind.is_objects
                    else None
                ),
                source_kind=source_kind,
                color=color,
            )
            for source_kind, color in zip(source_kinds, colors, strict=True)
        )

    @classmethod
    def _outline_row_from_block(
        cls, module: ModuleBlock, block: Sequence[ModuleSetting]
    ) -> OverlayOutlinesModule.OutlineRow:
        return cls._outline_row_from_fields(
            module,
            image_name=normalized_symbol_name(
                block_setting_value(block, cls.outline_image_setting)
            ),
            objects_name=normalized_symbol_name(
                block_setting_value(block, cls.objects_setting)
            ),
            source_kind=coerce_cellprofiler_enum(
                OutlineSourceKind,
                block_setting_value(block, cls.source_kind_setting),
            ),
            color=block_setting_value(block, cls.color_setting, default="Red"),
        )

    @classmethod
    def _outline_row_from_fields(
        cls,
        module: ModuleBlock,
        *,
        image_name: str | None,
        objects_name: str | None,
        source_kind: OutlineSourceKind,
        color: str,
    ) -> OverlayOutlinesModule.OutlineRow:
        row = cls.OutlineRow(
            source_kind=source_kind,
            image_name=image_name,
            objects_name=objects_name,
            color=color,
        )
        cls._validate_outline_row(module, row)
        return row

    @classmethod
    def _validate_outline_row(
        cls, module: ModuleBlock, row: OverlayOutlinesModule.OutlineRow
    ) -> None:
        if row.source_kind.is_image:
            return row.for_row_validate_outline_row(module)
        row.for_row_validate_outline_row_2(module)

    @classmethod
    def artifact_contract_inputs(
        cls,
        module: ModuleBlock,
        *,
        invocation_key: FunctionInvocationKey,
        step_context: ArtifactDeclarationStepContext,
    ) -> tuple[ArtifactSpec, ...]:
        """Preserve base-image then mixed outline-row input order."""

        inputs: list[ArtifactSpec] = []
        base_image_name = cls.base_image_name(module)
        if base_image_name is not None:
            inputs.append(
                cls.require_available_artifact_input(
                    module,
                    binding=cls.base_image_binding,
                    name=base_image_name,
                    invocation_key=invocation_key,
                    step_context=step_context,
                )
            )
        for row in cls.outline_rows(module):
            inputs.append(
                cls.require_available_artifact_input(
                    module,
                    binding=(
                        cls.outline_image_binding
                        if row.source_kind.is_image
                        else cls.objects_binding
                    ),
                    name=row.input_name,
                    invocation_key=invocation_key,
                    step_context=step_context,
                )
            )
        return tuple(inputs)


class ObjectOutlineBackendStrategy(
    CellProfilerBackendStrategyMixin, ABC, metaclass=AutoRegisterMeta
):
    """Object outline operations keyed by OpenHCS memory type/provider."""


    @abstractmethod
    def outline(self, labels: np.ndarray) -> np.ndarray:
        """Return a labeled inner outline image."""

    @classmethod
    def handle_requires_persistent_kernel_cache(cls) -> bool:
        return any((strategy.requires_explicit_prepare_backend() for strategy in cls.__registry__.values()))


class NumbaNumpyObjectOutlineBackendStrategy(NumbaNumpyDefaultBackend, ObjectOutlineBackendStrategy):
    """Numba-accelerated NumPy object outline primitives."""
    def prepare_backend(self) -> None:
        labels = np.array([[0, 1, 1], [0, 1, 0], [2, 2, 0]], dtype=np.int32)
        self.outline(labels)

    def outline(self, labels: np.ndarray) -> np.ndarray:
        label_array = np.asarray(labels, dtype=np.int32)
        if label_array.ndim > 2:
            label_array = np.max(label_array, axis=tuple(range(label_array.ndim - 2)))
        if label_array.ndim != 2:
            raise NotImplementedError("Object outlines currently support 2-D labels.")
        return _outline_numba(np.ascontiguousarray(label_array))


class CentrosomeNumpyObjectOutlineBackendStrategy(
    NumbaNumpyObjectOutlineBackendStrategy
):
    """Compatibility provider backed by the absorbed outline primitive."""

    memory_type = MemoryType.NUMPY
    backend_provider = CentrosomeBackendProvider
    is_default_backend = False


@njit(cache=True)
def _outline_numba(labels: np.ndarray) -> np.ndarray:
    height, width = labels.shape
    output = np.zeros((height, width), dtype=labels.dtype)
    for y in range(height):
        for x in range(width):
            center = labels[y, x]
            if center <= 0:
                continue
            min_label = center
            max_label = center
            for dy in range(-1, 2):
                ny = y + dy
                for dx in range(-1, 2):
                    nx = x + dx
                    if ny < 0 or ny >= height or nx < 0 or (nx >= width):
                        value = 0
                    else:
                        value = labels[ny, nx]
                    if value < min_label:
                        min_label = value
                    if value > max_label:
                        max_label = value
            if max_label != min_label:
                output[y, x] = center
    return output


class LineMode(Enum):
    """Closed CellProfiler outline boundary modes."""

    INNER = ("inner", "Inner")
    OUTER = ("outer", "Outer")
    THICK = ("thick", "Thick")

    @property
    def skimage_mode(self) -> str:
        return self.value[0]


class OutlineDisplayMode(Enum):
    """Closed CellProfiler outline display modes."""

    COLOR = ("color", "Color")
    GRAYSCALE = ("grayscale", "Grayscale")

    def base_image(
        self,
        *,
        image_sources: tuple[np.ndarray, ...],
        object_labels: Sequence[ObjectLabelValue],
        blank_image: bool,
    ) -> np.ndarray:
        """Build the float32 rendering canvas for this display mode."""
        import skimage.color
        from skimage import img_as_float

        if blank_image:
            shape = _blank_shape(image_sources, object_labels)
            if self is OutlineDisplayMode.COLOR:
                return np.zeros((*shape, 3), dtype=np.float32)
            return np.zeros(shape, dtype=np.float32)
        if not image_sources:
            raise ValueError("OverlayOutlines requires a base image outside blank mode.")
        base = img_as_float(image_sources[0])
        if self is OutlineDisplayMode.COLOR:
            if base.ndim == 2:
                return skimage.color.gray2rgb(base).astype(np.float32)
            return base.astype(np.float32)
        if base.ndim == 3:
            return skimage.color.rgb2gray(base).astype(np.float32)
        return base.astype(np.float32)

    def paint_mask(
        self,
        output: np.ndarray,
        mask: np.ndarray,
        color: tuple[float, float, float],
        outline_intensity: float,
    ) -> np.ndarray:
        """Paint one boolean boundary mask onto the canvas for this mode."""
        import skimage.color

        if self is OutlineDisplayMode.COLOR:
            if output.ndim == 2:
                output = skimage.color.gray2rgb(output)
            output[mask] = color
            return output
        output[mask] = outline_intensity
        return output

    def finalize_output(self, output: np.ndarray) -> np.ndarray:
        """Finalize rendered pixels in the dimensionality owned by this mode."""
        import skimage.color

        if self is OutlineDisplayMode.GRAYSCALE and output.ndim == 3:
            return skimage.color.rgb2gray(output).astype(np.float32)
        return output.astype(np.float32)

    def colour_sample_position(self) -> PositionPresence:
        """Return colour-sample axis presence for output payload metadata."""
        return PositionPresence.from_optional(
            -1 if self is OutlineDisplayMode.COLOR else None
        )


class MaxType(Enum):
    """Closed CellProfiler grayscale outline intensity modes."""

    MAX_IMAGE = ("max_image", "Max of image")
    MAX_POSSIBLE = ("max_possible", "Max possible")

    def outline_intensity(self, output: np.ndarray, *, blank_image: bool) -> float:
        """Resolve grayscale outline intensity for this mode."""
        if blank_image or self is MaxType.MAX_POSSIBLE:
            return 1.0
        return float(np.max(output))


@dataclass(frozen=True, slots=True)
class OverlayOutlineRuntimeRow:
    """One runtime OverlayOutlines row after compiler lowering."""

    source_kind: OutlineSourceKind
    color: tuple[float, float, float]

    @classmethod
    def from_literals(
        cls, source_kind: OutlineSourceKind | str, color: str | Sequence[float]
    ) -> OverlayOutlineRuntimeRow:
        return cls(
            source_kind=coerce_cellprofiler_enum(OutlineSourceKind, source_kind),
            color=coerce_rgb_color(color),
        )


@dataclass(frozen=True, slots=True)
class OverlayOutlineExecutionContext:
    """Runtime OverlayOutlines plan shared by plane and single-slice execution."""

    rows: tuple[OverlayOutlineRuntimeRow, ...]
    object_labels: tuple[ObjectLabelValue, ...]
    blank_image: bool
    display_mode: OutlineDisplayMode
    line_mode: LineMode
    max_type: MaxType

    def __post_init__(self) -> None:
        if len(self.object_labels) != self.object_row_count:
            raise ValueError(
                "OverlayOutlines object_labels count must match object rows."
            )
        if not all(
            True for labels in self.object_labels
        ):
            raise TypeError(
                "OverlayOutlines requires runtime-projected ObjectLabelValue inputs."
            )

    @property
    def image_row_count(self) -> int:
        return sum((row.source_kind.is_image for row in self.rows))

    @property
    def object_row_count(self) -> int:
        return sum((row.source_kind.is_objects for row in self.rows))

    @property
    def first_outline_image_index(self) -> int:
        return 0 if self.blank_image else 1

    def render(self, image_sources: tuple[np.ndarray, ...]) -> np.ndarray:
        return self.render_single_plane(image_sources)

    def render_single_plane(self, image_sources: tuple[np.ndarray, ...]) -> np.ndarray:
        output = self.display_mode.base_image(
            image_sources=image_sources,
            object_labels=self.object_labels,
            blank_image=self.blank_image,
        )
        outline_intensity = self.max_type.outline_intensity(
            output, blank_image=self.blank_image
        )
        image_index = self.first_outline_image_index
        object_index = 0
        for row in self.rows:
            if row.source_kind.is_image:
                output = _draw_outline_image(
                    output,
                    image_sources[image_index],
                    row.color,
                    outline_intensity=outline_intensity,
                    display_mode=self.display_mode,
                )
                image_index += 1
                continue
            output = _draw_object_labels(
                output,
                self.object_labels[object_index],
                row.color,
                outline_intensity=outline_intensity,
                display_mode=self.display_mode,
                line_mode=self.line_mode,
            )
            object_index += 1
        return self.display_mode.finalize_output(output)


@numpy(contract=FlexibleContract)
@object_label_input_execution_mode(MatchImageStackLabels)
@special_inputs("object_labels")
def overlay_outlines(
    image: ImagePayload,
    *,
    blank_image: bool = False,
    display_mode: OutlineDisplayMode = OutlineDisplayMode.COLOR,
    line_mode: LineMode = LineMode.INNER,
    max_type: MaxType = MaxType.MAX_IMAGE,
    outline_source_kinds: Sequence[OutlineSourceKind] = (OutlineSourceKind.OBJECTS,),
    outline_colors: Sequence[str | Sequence[float]] = ("Red",),
    object_labels: Sequence[ObjectLabelValue] = (),
) -> np.ndarray:
    """Overlay object-derived or image-derived outlines onto one output image.

    Args:
        object_labels: Object-label inputs consumed by ``objects`` rows in
            ``outline_source_kinds``, in matching row order.
    """
    context = OverlayOutlineExecutionContext(
        rows=_runtime_rows(outline_source_kinds, outline_colors),
        object_labels=tuple(object_labels),
        blank_image=blank_image,
        display_mode=display_mode,
        line_mode=line_mode,
        max_type=max_type,
    )
    image_sources = _image_sources_from_payload(
        image, blank_image=context.blank_image, image_row_count=context.image_row_count
    )
    output = context.render(image_sources)
    return image.with_pixels(output,
        metadata=replace(
            image.metadata,
            axes=PayloadAxes.colour_samples(
                context.display_mode.colour_sample_position()
            ),
        ),)


@numpy(contract=FlexibleContract)
@object_label_input_execution_mode(MatchImageStackLabels)
@special_inputs("labels")
def overlay_objects(
    image: ImagePayload,
    labels: ObjectLabelValue,
    opacity: float = 0.3,
    max_label: int | None = None,
    seed: int | None = None,
    colormap: str = "jet",
) -> np.ndarray:
    """Overlay object labels onto a 2-D image or one 3-D image volume.

    Args:
        labels: Two-dimensional label image or three-dimensional label volume whose
            regions receive colored overlays.
        max_label: Upper label ID used to normalize colormap sampling; omit to use
            the largest observed positive label.
        seed: Optional random seed for reproducible stochastic colormap behavior;
            omit for deterministic named colormaps.
        colormap: Matplotlib colormap name used to assign RGB colors across positive
            object labels.
    """
    if not isinstance(labels, ObjectLabelValue):
        raise TypeError("OverlayObjects requires a runtime-projected ObjectLabelValue.")
    label_data = object_label_dense_array(labels, dtype=np.int32)
    image_data = np.asarray(image.data)
    channel_axis = image.metadata.axis_index(ColourAxis, image)
    grayscale = (
        np.mean(image_data, axis=channel_axis)
        if channel_axis is not None
        else image_data
    )
    renderer = ImageModeRenderer.for_enum_member(ImageMode.COLOR)
    overlay = renderer.blend_image(
        grayscale,
        label_data,
        opacity=opacity,
        max_label=max_label,
        seed=seed,
        colormap_value=colormap,
    )
    return image.with_pixels(overlay,
        metadata=image.metadata.with_axis(ColourSampleAxisSpec(), -1),)


def _runtime_rows(
    source_kinds: Sequence[OutlineSourceKind],
    colors: Sequence[str | Sequence[float]],
) -> tuple[OverlayOutlineRuntimeRow, ...]:
    if not source_kinds:
        raise ValueError("OverlayOutlines requires at least one outline row.")
    return tuple(
        (
            OverlayOutlineRuntimeRow.from_literals(
                source_kind, _indexed_value(colors, index, default="Red")
            )
            for index, source_kind in enumerate(source_kinds)
        )
    )


def _image_sources_from_payload(
    image: np.ndarray, *, blank_image: bool, image_row_count: int
) -> tuple[np.ndarray, ...]:
    expected_count = image_row_count if blank_image else image_row_count + 1
    if expected_count == 0:
        return ()
    if expected_count == 1:
        return (image,)
    if image.ndim < 3 or image.shape[0] != expected_count:
        raise ValueError(
            f"OverlayOutlines expected a stack whose first axis contains the base image plus outline images; expected {expected_count} planes, got shape {getattr(image, 'shape', None)}."
        )
    return tuple((image[index] for index in range(expected_count)))


def _blank_shape(
    image_sources: tuple[np.ndarray, ...], object_labels: Sequence[ObjectLabelValue]
) -> tuple[int, ...]:
    if object_labels:
        labels = object_label_dense_array(next(iter(object_labels)))
        if labels.ndim != 2:
            raise ValueError(
                "OverlayOutlines requires runtime-projected 2-D object labels."
            )
        return tuple(labels.shape)
    if image_sources:
        return tuple(image_sources[0].shape[:2])
    raise ValueError("OverlayOutlines blank mode requires an outline source.")


def _draw_object_labels(
    output: np.ndarray,
    labels: ObjectLabelValue,
    color: tuple[float, float, float],
    *,
    outline_intensity: float,
    display_mode: OutlineDisplayMode,
    line_mode: LineMode,
) -> np.ndarray:
    import skimage.segmentation

    for label_plane in ObjectLabelStorageStrategy.for_value(labels).rendering_layers(
        labels, source_spatial_shape_yx=labels.source_spatial_shape_yx,
    ):
        if label_plane.ndim != 2:
            raise ValueError(
                "OverlayOutlines requires runtime-projected 2-D object labels."
            )
        labels_2d = align_label_plane_to_shape(label_plane, output.shape[:2])
        boundaries = skimage.segmentation.find_boundaries(
            labels_2d, mode=line_mode.skimage_mode
        )
        if np.any(boundaries):
            output = display_mode.paint_mask(
                output, boundaries, color, outline_intensity
            )
    return output


def _draw_outline_image(
    output: np.ndarray,
    outline_image: RuntimeArrayData,
    color: tuple[float, float, float],
    *,
    outline_intensity: float,
    display_mode: OutlineDisplayMode,
) -> np.ndarray:
    mask = _outline_image_mask(outline_image)
    mask = align_binary_mask_to_shape(mask, output.shape[:2])
    return display_mode.paint_mask(output, mask, color, outline_intensity)


def _outline_image_mask(outline_image: RuntimeArrayData) -> np.ndarray:
    outline_image = ImagePayload.of(outline_image)
    mask = np.asarray(outline_image.data) > 0
    channel_axis = outline_image.metadata.axis_index(ColourAxis, 
        outline_image
    )
    if channel_axis is not None:
        return np.any(mask, axis=channel_axis)
    return mask


def _indexed_value(values: Sequence[Any], index: int, *, default: Any) -> Any:
    if not values:
        return default
    if index < len(values):
        return values[index]
    return values[-1]


__all__ = public_names_from_objects(
    CentrosomeNumpyObjectOutlineBackendStrategy,
    LineMode,
    MaxType,
    NumbaNumpyObjectOutlineBackendStrategy,
    ObjectOutlineBackendStrategy,
    OutlineDisplayMode,
    OutlineSourceKind,
    OverlayOutlineExecutionContext,
    OverlayOutlineRuntimeRow,
    overlay_objects,
    overlay_outlines,
)
