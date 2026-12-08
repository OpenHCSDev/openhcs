from __future__ import annotations

from abc import ABC, abstractmethod
from collections.abc import Mapping, Sequence
from dataclasses import dataclass, replace
from enum import Enum
from typing import Any, ClassVar

import numpy as np
from metaclass_registry import AutoRegisterMeta

from openhcs.core.artifacts.kinds import ImageArtifactType
from openhcs.core.artifacts.plans import ArtifactInputPlan
from openhcs.core.artifacts.relations import (
    ArtifactSpecRelation,
    GroupLineageSourceRelation,
)
from openhcs.core.artifacts.specs import ArtifactSpecCollection
from openhcs.core.axes.axis_declarations import ColourAxis, TileAxis
from openhcs.core.callable.callable_decorators import creates_payload_axis
from openhcs.core.callable.function_patterns import FunctionInvocationKey
from openhcs.core.callable.invocation_artifacts import ArtifactDeclarationStepContext
from openhcs.core.callable.processing_contracts import Pure3DContract
from openhcs.core.memory.decorators import numpy
from openhcs.core.payload.payload_axes import ColourSampleAxisSpec
from openhcs.core.payload.runtime_image_values import ImagePayload
from openhcs.core.payload.runtime_slice_projection import RuntimeSliceProjection
from openhcs.core.pipeline.function_contracts import (
    composed_image_payload,
    required_axis_roles,
)
from openhcs.core.steps.function_runtime import RuntimeCallableKwargs
from openhcs.interop.cellprofiler.module_declarations import (
    CellProfilerModule,
    ValidatedHighConfidenceModule,
)
from openhcs.interop.cellprofiler.module_settings import BoundModuleSettings
from openhcs.interop.cellprofiler.parser import ModuleBlock
from openhcs.interop.cellprofiler.setting_names import (
    SettingNameFamily,
    normalized_symbol_name,
    setting_names,
)
from openhcs.interop.cellprofiler.settings_binder import (
    SettingsBinder,
    SettingToKeywordBinding,
    cellprofiler_enum_setting_parser,
    normalize_cellprofiler_setting_name,
    parse_cellprofiler_bool,
)
from openhcs.processing.backends.cellprofiler.image_processing.color_formats import coerce_rgb_color


class GrayToColorModule(
    ValidatedHighConfidenceModule, CellProfilerModule,
):
    module_name = "GrayToColor"
    function_name = "gray_to_color"
    group_by_role = TileAxis
    color_scheme_setting = SettingNameFamily("Select a color scheme")
    rescale_setting = SettingNameFamily("Rescale intensity")
    current_rescale_default = "Yes"
    revision_3_upgraded_rescale_default = "No"
    output_image_setting = "Name the output image"
    ignored_settings = ("Hidden",)

    class Scheme(str, Enum):
        RGB = "RGB"
        CMYK = "CMYK"
        STACK = "Stack"
        COMPOSITE = "Composite"

        @property
        def is_indexed(self) -> bool:
            return self in (GrayToColorModule.Scheme.RGB, GrayToColorModule.Scheme.CMYK)

        @property
        def includes_channel_colors(self) -> bool:
            return self is GrayToColorModule.Scheme.COMPOSITE

        def indexed_channels_for(
            self,
            module_cls: type[GrayToColorModule],
        ) -> tuple[GrayToColorModule.IndexedChannel, ...]:
            if self is GrayToColorModule.Scheme.RGB:
                return module_cls.rgb_channels
            if self is GrayToColorModule.Scheme.CMYK:
                return module_cls.cmyk_channels
            raise ValueError(f"{self.value!r} is not an indexed color scheme.")

        def active_input_bindings(
            self,
            module_cls: type[GrayToColorModule],
        ) -> tuple[SettingToKeywordBinding, ...]:
            if self.is_indexed:
                return tuple(
                    channel.image_binding
                    for channel in self.indexed_channels_for(module_cls)
                )
            return (module_cls.stack_rows.image_binding,)

        def reconstruct_indexed_kwargs(
            self,
            module_cls: type[GrayToColorModule],
            explicit_kwargs: Mapping[str, object],
        ) -> dict[str, object] | None:
            if not self.is_indexed:
                return None
            channels = self.indexed_channels_for(module_cls)
            if not any(
                channel.channel_parameter in explicit_kwargs
                or channel.image_binding.require_parameter_name() in explicit_kwargs
                for channel in channels
            ):
                return None
            reconstructed_kwargs = dict(explicit_kwargs)
            for channel in channels:
                selector = channel.image_binding.require_parameter_name()
                if (
                    selector not in explicit_kwargs
                    and explicit_kwargs.get(channel.channel_parameter, -1) < 0
                ):
                    reconstructed_kwargs[selector] = None
            return reconstructed_kwargs

        def build_kwargs(
            self,
            module_cls: type[GrayToColorModule],
            module: ModuleBlock,
            binder: SettingsBinder,
        ) -> RuntimeCallableKwargs:
            if self.is_indexed:
                return module_cls.indexed_scheme_kwargs(
                    module,
                    binder,
                    scheme=self,
                    channels=self.indexed_channels_for(module_cls),
                )
            return module_cls.stack_scheme_kwargs(module, binder, scheme=self)

    @dataclass(frozen=True, slots=True)
    class IndexedChannel:
        image_binding: SettingToKeywordBinding
        channel_parameter: str
        weight_binding: SettingToKeywordBinding

    @dataclass(frozen=True, slots=True)
    class StackRows:
        image_binding: SettingToKeywordBinding
        color_setting: str
        weight_setting: str
        default_color: str
        default_weight: str

    rgb_channels = (
        IndexedChannel(
            SettingToKeywordBinding.input(
                "Select the image to be colored red", ImageArtifactType
            ),
            "red_channel",
            SettingToKeywordBinding(
                "Relative weight for the red image",
                "red_weight",
                float,
            ),
        ),
        IndexedChannel(
            SettingToKeywordBinding.input(
                "Select the image to be colored green", ImageArtifactType
            ),
            "green_channel",
            SettingToKeywordBinding(
                "Relative weight for the green image",
                "green_weight",
                float,
            ),
        ),
        IndexedChannel(
            SettingToKeywordBinding.input(
                "Select the image to be colored blue", ImageArtifactType
            ),
            "blue_channel",
            SettingToKeywordBinding(
                "Relative weight for the blue image",
                "blue_weight",
                float,
            ),
        ),
    )
    cmyk_channels = (
        IndexedChannel(
            SettingToKeywordBinding.input(
                "Select the image to be colored cyan", ImageArtifactType
            ),
            "cyan_channel",
            SettingToKeywordBinding(
                "Relative weight for the cyan image",
                "cyan_weight",
                float,
            ),
        ),
        IndexedChannel(
            SettingToKeywordBinding.input(
                "Select the image to be colored magenta", ImageArtifactType
            ),
            "magenta_channel",
            SettingToKeywordBinding(
                "Relative weight for the magenta image",
                "magenta_weight",
                float,
            ),
        ),
        IndexedChannel(
            SettingToKeywordBinding.input(
                "Select the image to be colored yellow", ImageArtifactType
            ),
            "yellow_channel",
            SettingToKeywordBinding(
                "Relative weight for the yellow image",
                "yellow_weight",
                float,
            ),
        ),
        IndexedChannel(
            SettingToKeywordBinding.input(
                "Select the image that determines brightness", ImageArtifactType
            ),
            "gray_channel",
            SettingToKeywordBinding(
                "Relative weight for the brightness image",
                "gray_weight",
                float,
            ),
        ),
    )
    stack_rows = StackRows(
        image_binding=SettingToKeywordBinding.input(
            "Image name", ImageArtifactType, repeated=True
        ),
        color_setting="Color",
        weight_setting="Weight",
        default_color="#ff0000",
        default_weight="1.0",
    )
    output_image_binding = SettingToKeywordBinding.output(
        output_image_setting, ImageArtifactType
    )
    setting_bindings: ClassVar[tuple[SettingToKeywordBinding, ...]] = (
        *(channel.image_binding for channel in (*rgb_channels, *cmyk_channels)),
        stack_rows.image_binding,
        output_image_binding,
        SettingToKeywordBinding(
            color_scheme_setting,
            "color_scheme",
            cellprofiler_enum_setting_parser(Scheme),
        ),
        SettingToKeywordBinding(
            rescale_setting,
            "rescale_intensity",
            parse_cellprofiler_bool,
        ),
        *(channel.weight_binding for channel in (*rgb_channels, *cmyk_channels)),
    )

    @classmethod
    def artifact_output_relations(
        cls,
        module: ModuleBlock,
        *,
        invocation_key: FunctionInvocationKey,
        step_context: ArtifactDeclarationStepContext,
        binding: SettingToKeywordBinding,
        name: str,
        artifact_inputs: ArtifactSpecCollection,
        output_position: int,
    ) -> tuple[ArtifactSpecRelation, ...]:
        """Use the first composed channel as the RGB image's parent context."""

        del cls, module, invocation_key, step_context, binding, name, output_position
        image_inputs = artifact_inputs.for_artifact_type(ImageArtifactType).specs
        if not image_inputs:
            raise ValueError("GrayToColor requires at least one image input.")
        return (GroupLineageSourceRelation(source=image_inputs[0].ref()),)

    @classmethod
    def active_artifact_bindings(cls, module=None, *, invocation_key=None):
        bindings = super().active_artifact_bindings(
            module,
            invocation_key=invocation_key,
        )
        if module is None:
            return bindings
        scheme = cls.scheme(module)
        active_inputs = scheme.active_input_bindings(cls)
        declared_inputs = frozenset(
            cls.declared_artifact_bindings(
                plan_type=ArtifactInputPlan,
                artifact_type=ImageArtifactType,
            )
        )
        return tuple(
            binding
            for binding in bindings
            if binding not in declared_inputs or binding in active_inputs
        )

    @classmethod
    def module_blocks_for_invocation(cls, *, invocation, step_context):
        """Project explicit callable channel choices into CellProfiler rows."""

        explicit_kwargs = invocation.kwargs_dict
        scheme = cls.coerce_scheme(
            explicit_kwargs.get("color_scheme", cls.Scheme.RGB.value)
        )
        reconstructed_kwargs = scheme.reconstruct_indexed_kwargs(cls, explicit_kwargs)
        if reconstructed_kwargs is None:
            return super().module_blocks_for_invocation(
                invocation=invocation,
                step_context=step_context,
            )
        blocks, consumed = super().module_blocks_for_invocation(
            invocation=replace(
                invocation,
                kwargs=tuple(reconstructed_kwargs.items()),
            ),
            step_context=step_context,
        )
        explicit_names = frozenset(explicit_kwargs)
        return blocks, tuple(name for name in consumed if name in explicit_names)

    @classmethod
    def authoring_default_kwargs(cls, module, *, authored_kwargs):
        """Use the existing setting projection for named channel defaults."""

        inherited = super().authoring_default_kwargs(
            module, authored_kwargs=authored_kwargs,
        )
        if not any(
            binding.require_parameter_name() in authored_kwargs
            for binding in cls.declared_artifact_bindings(plan_type=ArtifactInputPlan)
        ):
            return inherited
        return {**inherited, **cls._gray_to_color_kwargs(module, SettingsBinder())}

    @dataclass(frozen=True, slots=True)
    class StackChannel:
        """One repeated Stack/Composite source channel row."""

        image_name: str
        color: str
        weight: str

    @classmethod
    def bind_settings(
        cls,
        module: ModuleBlock,
        *,
        binder: SettingsBinder,
    ) -> BoundModuleSettings:
        """Bind indexed and repeated channel rows through this declaration."""

        bound = cls._bind_declared_settings(module, binder=binder)
        kwargs = {**dict(bound.kwargs), **cls._gray_to_color_kwargs(module, binder)}
        stack_images = tuple(
            channel.image_name for channel in cls.stack_channels(module)
        )
        if stack_images:
            kwargs[cls.stack_rows.image_binding.require_parameter_name()] = stack_images
        unmapped_kwargs = dict(bound.unmapped_kwargs)
        for setting in (
            cls.stack_rows.color_setting,
            cls.stack_rows.weight_setting,
        ):
            unmapped_kwargs.pop(normalize_cellprofiler_setting_name(setting), None)
        return cls._finalize_bound_settings(
            module,
            binder=binder,
            bound=BoundModuleSettings(kwargs, unmapped_kwargs),
        )

    @classmethod
    def _gray_to_color_kwargs(
        cls, module: ModuleBlock, binder: SettingsBinder
    ) -> RuntimeCallableKwargs:
        return cls.scheme(module).build_kwargs(cls, module, binder)

    @classmethod
    def scheme(cls, module: ModuleBlock) -> GrayToColorModule.Scheme:
        return cls.coerce_scheme(
            module.get_setting(cls.color_scheme_setting.canonical, cls.Scheme.RGB.value)
        )

    @classmethod
    def coerce_scheme(
        cls, value: GrayToColorModule.Scheme | str
    ) -> GrayToColorModule.Scheme:
        if isinstance(value, cls.Scheme):
            return value
        normalized = value.strip()
        for scheme in cls.Scheme:
            if scheme.value == normalized:
                return scheme
        raise ValueError(f"Unsupported GrayToColor scheme: {value!r}.")

    @classmethod
    def indexed_scheme_kwargs(
        cls,
        module: ModuleBlock,
        binder: SettingsBinder,
        *,
        scheme: GrayToColorModule.Scheme,
        channels: tuple[GrayToColorModule.IndexedChannel, ...],
    ) -> RuntimeCallableKwargs:
        kwargs: dict[str, Any] = cls.base_kwargs(module, binder, scheme)
        channel_index = 0
        for channel in channels:
            setting_name = setting_names(channel.image_binding.setting_name)[0]
            kwargs[channel.channel_parameter] = -1
            image_name = normalized_symbol_name(module.get_setting(setting_name, ""))
            if image_name is None:
                continue
            kwargs[channel.channel_parameter] = channel_index
            channel_index += 1
        for channel in channels:
            setting_name = setting_names(channel.weight_binding.setting_name)[0]
            kwargs[channel.weight_binding.require_parameter_name()] = float(
                binder.parse_value(
                    setting_name, module.get_setting(setting_name, "1.0")
                )
            )
        return kwargs

    @classmethod
    def indexed_channels(
        cls,
        scheme: GrayToColorModule.Scheme,
    ) -> tuple[GrayToColorModule.IndexedChannel, ...]:
        return scheme.indexed_channels_for(cls)

    @classmethod
    def stack_scheme_kwargs(
        cls,
        module: ModuleBlock,
        binder: SettingsBinder,
        *,
        scheme: GrayToColorModule.Scheme,
    ) -> RuntimeCallableKwargs:
        channels = cls.stack_channels(module)
        kwargs: dict[str, Any] = cls.base_kwargs(module, binder, scheme)
        kwargs["channel_weights"] = tuple(
            float(binder.parse_value(cls.stack_rows.weight_setting, channel.weight))
            for channel in channels
        )
        if scheme.includes_channel_colors:
            kwargs["channel_colors"] = tuple((channel.color for channel in channels))
        return kwargs

    @classmethod
    def base_kwargs(
        cls,
        module: ModuleBlock,
        binder: SettingsBinder,
        scheme: GrayToColorModule.Scheme,
    ) -> dict[str, Any]:
        return {
            "color_scheme": scheme.value,
            "rescale_intensity": bool(
                binder.parse_value(
                    cls.rescale_setting.canonical,
                    module.get_setting(
                        cls.rescale_setting.canonical, cls.rescale_default(module)
                    ),
                )
            ),
        }

    @classmethod
    def rescale_default(cls, module: ModuleBlock) -> str:
        revision = module.variable_revision_number
        if revision is not None and revision <= 3:
            return cls.revision_3_upgraded_rescale_default
        return cls.current_rescale_default

    @classmethod
    def stack_channels(
        cls, module: ModuleBlock
    ) -> tuple[GrayToColorModule.StackChannel, ...]:
        channels: list[GrayToColorModule.StackChannel] = []
        image_name: str | None = None
        color = cls.stack_rows.default_color
        weight = cls.stack_rows.default_weight
        image_setting = setting_names(cls.stack_rows.image_binding.setting_name)[0]
        for setting in module.iter_settings():
            if setting.name == image_setting:
                cls.append_stack_channel(
                    channels, image_name=image_name, color=color, weight=weight
                )
                image_name = setting.value.strip()
                color = cls.stack_rows.default_color
                weight = cls.stack_rows.default_weight
                continue
            if image_name is None:
                continue
            if setting.name == cls.stack_rows.color_setting:
                color = setting.value.strip()
                continue
            if setting.name == cls.stack_rows.weight_setting:
                weight = setting.value.strip()
        cls.append_stack_channel(
            channels, image_name=image_name, color=color, weight=weight
        )
        return tuple(channels)

    @classmethod
    def append_stack_channel(
        cls,
        channels: list[GrayToColorModule.StackChannel],
        *,
        image_name: str | None,
        color: str,
        weight: str,
    ) -> None:
        normalized_image_name = normalized_symbol_name(image_name or "")
        if normalized_image_name is None:
            return
        channels.append(
            cls.StackChannel(
                image_name=normalized_image_name, color=color, weight=weight
            )
        )


@dataclass(frozen=True, slots=True)
class GrayToColorRequest:
    """Typed request record for one GrayToColor dispatch."""

    image: np.ndarray
    rescale_intensity: bool = True
    red_channel: int = -1
    green_channel: int = -1
    blue_channel: int = -1
    cyan_channel: int = -1
    magenta_channel: int = -1
    yellow_channel: int = -1
    gray_channel: int = -1
    red_weight: float = 1.0
    green_weight: float = 1.0
    blue_weight: float = 1.0
    cyan_weight: float = 1.0
    magenta_weight: float = 1.0
    yellow_weight: float = 1.0
    gray_weight: float = 1.0
    channel_colors: Sequence[str] = ()
    channel_weights: Sequence[float] = ()

    def __post_init__(self) -> None:
        object.__setattr__(self, "channel_colors", tuple(self.channel_colors))
        object.__setattr__(self, "channel_weights", tuple(self.channel_weights))


class GrayToColorSchemeRunner(ABC, metaclass=AutoRegisterMeta):
    """Nominal closed family for GrayToColor scheme dispatch."""

    __registry_key__ = "scheme_literal"
    __skip_if_no_key__ = True
    scheme_literal: ClassVar[str | None] = None

    @classmethod
    def for_scheme(cls, scheme: GrayToColorModule.Scheme) -> GrayToColorSchemeRunner:
        runner_type = cls.__registry__.get(scheme.value)
        if runner_type is None:
            raise ValueError(f"Unsupported GrayToColor scheme: {scheme.value!r}")
        return runner_type()

    @abstractmethod
    def run(self, request: GrayToColorRequest) -> np.ndarray:
        """Execute one GrayToColor request for the scheme owned by this runner."""

    def channel_or_black(
        self, image: np.ndarray, channel_index: int, height: int, width: int
    ) -> np.ndarray:
        if channel_index < 0 or channel_index >= image.shape[0]:
            return np.zeros((height, width), dtype=np.float64)
        return image[channel_index].astype(np.float64)

    def rescale_positive_channel(self, channel: np.ndarray) -> np.ndarray:
        maximum = np.max(channel)
        if maximum > 0:
            return channel / maximum
        return channel

    def final_rgb(
        self, rgb_image: np.ndarray, request: GrayToColorRequest
    ) -> np.ndarray:
        if request.rescale_intensity:
            rgb_image = np.clip(rgb_image, 0, 1)
        return rgb_image.astype(np.float32)


class RGBGrayToColorRunner(GrayToColorSchemeRunner):
    scheme_literal = GrayToColorModule.Scheme.RGB.value

    def run(self, request: GrayToColorRequest) -> np.ndarray:
        image = request.image
        height, width = (image.shape[1], image.shape[2])
        red_img = self.channel_or_black(image, request.red_channel, height, width)
        green_img = self.channel_or_black(image, request.green_channel, height, width)
        blue_img = self.channel_or_black(image, request.blue_channel, height, width)
        if request.rescale_intensity:
            red_img = self.rescale_positive_channel(red_img)
            green_img = self.rescale_positive_channel(green_img)
            blue_img = self.rescale_positive_channel(blue_img)
        rgb_image = np.dstack(
            [
                red_img * request.red_weight,
                green_img * request.green_weight,
                blue_img * request.blue_weight,
            ]
        )
        return self.final_rgb(rgb_image, request)


class CMYKGrayToColorRunner(GrayToColorSchemeRunner):
    scheme_literal = GrayToColorModule.Scheme.CMYK.value

    def run(self, request: GrayToColorRequest) -> np.ndarray:
        image = request.image
        height, width = (image.shape[1], image.shape[2])
        cyan_img = self.channel_or_black(image, request.cyan_channel, height, width)
        magenta_img = self.channel_or_black(
            image, request.magenta_channel, height, width
        )
        yellow_img = self.channel_or_black(image, request.yellow_channel, height, width)
        gray_img = self.channel_or_black(image, request.gray_channel, height, width)
        if request.rescale_intensity:
            cyan_img = self.rescale_positive_channel(cyan_img)
            magenta_img = self.rescale_positive_channel(magenta_img)
            yellow_img = self.rescale_positive_channel(yellow_img)
            gray_img = self.rescale_positive_channel(gray_img)
        rgb_image = np.zeros((height, width, 3), dtype=np.float64)
        rgb_image[:, :, 1] += cyan_img * request.cyan_weight * 0.5
        rgb_image[:, :, 2] += cyan_img * request.cyan_weight * 0.5
        rgb_image[:, :, 0] += magenta_img * request.magenta_weight * 0.5
        rgb_image[:, :, 2] += magenta_img * request.magenta_weight * 0.5
        rgb_image[:, :, 0] += yellow_img * request.yellow_weight * 0.5
        rgb_image[:, :, 1] += yellow_img * request.yellow_weight * 0.5
        rgb_image[:, :, 0] += gray_img * request.gray_weight * (1.0 / 3.0)
        rgb_image[:, :, 1] += gray_img * request.gray_weight * (1.0 / 3.0)
        rgb_image[:, :, 2] += gray_img * request.gray_weight * (1.0 / 3.0)
        return self.final_rgb(rgb_image, request)


class StackGrayToColorRunner(GrayToColorSchemeRunner):
    scheme_literal = GrayToColorModule.Scheme.STACK.value

    def run(self, request: GrayToColorRequest) -> np.ndarray:
        return np.transpose(request.image, (1, 2, 0)).astype(np.float32)


class CompositeGrayToColorRunner(GrayToColorSchemeRunner):
    scheme_literal = GrayToColorModule.Scheme.COMPOSITE.value
    default_colors: ClassVar[tuple[str, ...]] = (
        "#ff0000",
        "#00ff00",
        "#0000ff",
        "#808000",
        "#800080",
        "#008080",
    )

    def run(self, request: GrayToColorRequest) -> np.ndarray:
        image = request.image
        colors = list(request.channel_colors) or [
            self.default_colors[index % len(self.default_colors)]
            for index in range(image.shape[0])
        ]
        weights = list(request.channel_weights) or [1.0] * image.shape[0]
        height, width = (image.shape[1], image.shape[2])
        rgb_image = np.zeros((height, width, 3), dtype=np.float64)
        for index in range(image.shape[0]):
            channel_img = image[index].astype(np.float64)
            if request.rescale_intensity:
                channel_img = self.rescale_positive_channel(channel_img)
            red, green, blue = coerce_rgb_color(colors[index])
            weight = weights[index]
            rgb_image[:, :, 0] += channel_img * red * weight
            rgb_image[:, :, 1] += channel_img * green * weight
            rgb_image[:, :, 2] += channel_img * blue * weight
        return self.final_rgb(rgb_image, request)


@creates_payload_axis(ColourAxis)
@required_axis_roles(ColourAxis)
@composed_image_payload
@numpy(contract=Pure3DContract)
def gray_to_color(
    image: ImagePayload,
    color_scheme: GrayToColorModule.Scheme = GrayToColorModule.Scheme.RGB,
    rescale_intensity: bool = True,
    red_channel: int = -1,
    green_channel: int = -1,
    blue_channel: int = -1,
    cyan_channel: int = -1,
    magenta_channel: int = -1,
    yellow_channel: int = -1,
    gray_channel: int = -1,
    red_weight: float = 1.0,
    green_weight: float = 1.0,
    blue_weight: float = 1.0,
    cyan_weight: float = 1.0,
    magenta_weight: float = 1.0,
    yellow_weight: float = 1.0,
    gray_weight: float = 1.0,
    channel_colors: Sequence[str] = (),
    channel_weights: Sequence[float] = (),
) -> np.ndarray:
    """Dispatch GrayToColor across its RGB, CMYK, Stack, and Composite variants.

    Args:
        red_channel: Zero-based source channel mapped to red; ``-1`` omits it.
        green_channel: Zero-based source channel mapped to green; ``-1`` omits it.
        blue_channel: Zero-based source channel mapped to blue; ``-1`` omits it.
        cyan_channel: Zero-based source channel mapped to cyan; ``-1`` omits it.
        magenta_channel: Zero-based source channel mapped to magenta; ``-1`` omits
            it.
        yellow_channel: Zero-based source channel mapped to yellow; ``-1`` omits
            it.
        gray_channel: Zero-based source channel added equally to RGB; ``-1`` omits
            it.
        channel_colors: Per-channel color names or RGB specifications for composite
            mode; the sequence must cover each input channel.
        channel_weights: Per-channel intensity multipliers for composite mode; an
            empty sequence uses unit weights.
    """
    scheme = color_scheme
    request = GrayToColorRequest(
        image=image,
        rescale_intensity=rescale_intensity,
        red_channel=red_channel,
        green_channel=green_channel,
        blue_channel=blue_channel,
        cyan_channel=cyan_channel,
        magenta_channel=magenta_channel,
        yellow_channel=yellow_channel,
        gray_channel=gray_channel,
        red_weight=red_weight,
        green_weight=green_weight,
        blue_weight=blue_weight,
        cyan_weight=cyan_weight,
        magenta_weight=magenta_weight,
        yellow_weight=yellow_weight,
        gray_weight=gray_weight,
        channel_colors=channel_colors,
        channel_weights=channel_weights,
    )
    output = GrayToColorSchemeRunner.for_scheme(scheme).run(request)
    metadata = image.metadata

    parent_image, output_metadata = metadata.plane_axis.gray_to_color_parent_image(
        image, metadata, RuntimeSliceProjection
    )
    return output_metadata.with_axis(ColourSampleAxisSpec(), -1).payload_with(
        output,
        parent_image.mask,
    )
