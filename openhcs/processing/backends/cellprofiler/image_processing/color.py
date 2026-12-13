"""Shared CellProfiler color literal semantics."""

from __future__ import annotations

from arraypipe.artifacts.payload_kinds import ImageArtifactType
from arraypipe.axes.axis_declarations import ColourAxis
from arraypipe.callable.callable_decorators import requires_payload_axis
from arraypipe.callable.processing_contracts import FlexibleContract
from arraypipe.memory.decorators import numpy
from arraypipe.payload.aligned_image_payload import pack_aligned_image_outputs
from arraypipe.payload.aligned_image_stacks import AlignedImageStack
from arraypipe.payload.runtime_image_values import ImagePayload

import openhcs.processing.backends.cellprofiler.image_processing.gray_to_color
import openhcs.processing.backends.cellprofiler.image_processing.invert_for_printing
import openhcs.processing.backends.cellprofiler.image_processing.invert_for_printing_ops
import openhcs.processing.backends.cellprofiler.image_processing.unmix_colors

import re
from dataclasses import dataclass
from typing import ClassVar

import numpy as np

from openhcs.interop.cellprofiler.module_setting_coverage import BoundModuleSettings
from openhcs.interop.cellprofiler.parser_models import ModuleBlock, ModuleSetting
from openhcs.processing.backends.cellprofiler.image_processing.color_projections import (
    ColorToGrayMode,
    ImageChannelType,
    color_to_gray_combine_output_metadata,
    combine_color_to_gray,
    split_color_to_gray,
)
from openhcs.interop.cellprofiler.module_declarations import (
    PlannedCellProfilerModule,
)
from openhcs.interop.cellprofiler.setting_names import (
    SettingNameFamily,
    optional_setting_value,
    required_setting_value,
    setting_name_matches,
    setting_values,
)
from openhcs.interop.cellprofiler.settings_binder import (
    SettingToKeywordBinding,
    cellprofiler_enum_setting_parser,
    coerce_cellprofiler_enum,
    normalize_cellprofiler_setting_name,
)

from openhcs.interop.cellprofiler.settings_binder import SettingsBinder


class ColorToGrayModule(PlannedCellProfilerModule):
    module_name = "ColorToGray"
    function_name = "color_to_gray"
    input_image_setting = SettingNameFamily("Select the input image")
    output_image_setting = SettingNameFamily("Name the output image")
    channel_output_image_setting = SettingNameFamily("Image name")
    conversion_method_setting = "Conversion method"
    image_type_setting = "Image type"
    channel_number_setting = "Channel number"
    channel_weight_setting = "Relative weight of the channel"
    channel_count_setting = "Channel count"

    ConversionMethod = ColorToGrayMode
    ImageType = ImageChannelType

    @dataclass(frozen=True, slots=True)
    class FixedChannel:
        output_flag: str
        output_suffix: str
        weight_setting: str | None = None

        def for_channel_compound_setting_names(self):
            """Handle channel presence for ColorToGrayModule._compound_setting_names."""
            if self.weight_setting is not None:
                yield self.weight_setting

    @dataclass(frozen=True, slots=True)
    class FixedImageType:
        output_offset: int
        fixed_channels: tuple[ColorToGrayModule.FixedChannel, ...]

    rgb_fixed_image_type = FixedImageType(
        output_offset=1,
        fixed_channels=(
            FixedChannel(
                "Convert red to gray?",
                "Red",
                "Relative weight of the red channel",
            ),
            FixedChannel(
                "Convert green to gray?",
                "Green",
                "Relative weight of the green channel",
            ),
            FixedChannel(
                "Convert blue to gray?",
                "Blue",
                "Relative weight of the blue channel",
            ),
        ),
    )
    hsv_fixed_image_type = FixedImageType(
        output_offset=4,
        fixed_channels=(
            FixedChannel("Convert hue to gray?", "Hue"),
            FixedChannel("Convert saturation to gray?", "Saturation"),
            FixedChannel("Convert value to gray?", "Value"),
        ),
    )
    default_channel_indices = tuple(range(len(rgb_fixed_image_type.fixed_channels)))

    input_image_binding = SettingToKeywordBinding.input(
        input_image_setting, ImageArtifactType
    )
    output_image_binding = SettingToKeywordBinding.output(
        output_image_setting, ImageArtifactType
    )
    channel_output_image_binding = SettingToKeywordBinding.output(
        channel_output_image_setting,
        ImageArtifactType,
        repeated=True,
    )
    setting_bindings: ClassVar[tuple[SettingToKeywordBinding, ...]] = (
        input_image_binding,
        output_image_binding,
        channel_output_image_binding,
        SettingToKeywordBinding(
            conversion_method_setting,
            "mode",
            cellprofiler_enum_setting_parser(ConversionMethod),
        ),
        SettingToKeywordBinding(
            image_type_setting,
            "image_type",
            cellprofiler_enum_setting_parser(ImageType),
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
        split_channels = (
            cls.conversion_method(module) is cls.ConversionMethod.SPLIT
            and cls.image_type(module) is cls.ImageType.CHANNELS
        )
        inactive = (
            cls.output_image_binding
            if split_channels
            else cls.channel_output_image_binding
        )
        return tuple(binding for binding in bindings if binding is not inactive)

    @classmethod
    def artifact_names_for_binding(cls, module, binding):
        """Project only output rows active under the selected conversion mode."""

        if binding in (
            cls.output_image_binding,
            cls.channel_output_image_binding,
        ):
            return cls.output_image_names(module)
        return super().artifact_names_for_binding(module, binding)

    @dataclass(frozen=True, slots=True)
    class Plan:
        input_image_name: str
        output_image_names: tuple[str, ...]
        mode: ColorToGrayModule.ConversionMethod
        image_type: ColorToGrayModule.ImageType
        channel_indices: tuple[int, ...]
        contributions: tuple[float, ...]

        @property
        def kwargs(self) -> dict[str, object]:
            return {
                "mode": self.mode.value,
                "image_type": self.image_type.value,
                "channel_indices": self.channel_indices,
                "contributions": self.contributions,
            }

    @classmethod
    def bind_settings(
        cls,
        module: ModuleBlock,
        *,
        binder: SettingsBinder,
    ) -> BoundModuleSettings:
        """Bind behavior and artifact identities from the same module rows."""

        bound = cls._bind_declared_settings(module, binder=binder)
        plan = cls.plan(module, binder)
        kwargs = {**dict(bound.kwargs), **plan.kwargs}
        output_binding = (
            cls.channel_output_image_binding
            if plan.mode is cls.ConversionMethod.SPLIT
            and plan.image_type is cls.ImageType.CHANNELS
            else cls.output_image_binding
        )
        kwargs[output_binding.require_parameter_name()] = (
            plan.output_image_names[0]
            if len(plan.output_image_names) == 1
            else plan.output_image_names
        )
        unmapped_kwargs = dict(bound.unmapped_kwargs)
        for setting in cls._compound_setting_names():
            unmapped_kwargs.pop(normalize_cellprofiler_setting_name(setting), None)
        return cls._finalize_bound_settings(
            module,
            binder=binder,
            bound=BoundModuleSettings(kwargs, unmapped_kwargs),
        )

    @classmethod
    def _derived_identity_setting_records(
        cls,
        *,
        invocation,
        block_position,
        existing_records,
        step_context,
    ):
        """Rebuild sparse ColorToGray image-output rows from public settings."""

        if cls._setting_values(
            existing_records, cls.output_image_setting
        ) or cls._setting_values(existing_records, cls.channel_output_image_setting):
            own_records = ()
        else:
            input_name = cls._single_setting_value(
                existing_records, cls.input_image_setting
            )
            mode_literal = cls._single_setting_value(
                existing_records, cls.conversion_method_setting
            )
            image_type_literal = cls._single_setting_value(
                existing_records, cls.image_type_setting
            )
            if input_name is None or mode_literal is None or image_type_literal is None:
                own_records = ()
            else:
                mode = coerce_cellprofiler_enum(cls.ConversionMethod, mode_literal)
                image_type = coerce_cellprofiler_enum(cls.ImageType, image_type_literal)
                channel_indices = tuple(
                    int(index)
                    for index in invocation.kwargs_dict.get(
                        "channel_indices",
                        cls.default_channel_indices,
                    )
                )
                output_names = cls._canonical_output_names(
                    input_name,
                    mode=mode,
                    image_type=image_type,
                    channel_indices=channel_indices,
                )
                setting_name = (
                    cls.channel_output_image_setting.canonical
                    if image_type is cls.ImageType.CHANNELS
                    and mode is cls.ConversionMethod.SPLIT
                    else cls.output_image_setting.canonical
                )
                own_records = tuple(
                    ModuleSetting(setting_name, name) for name in output_names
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

    @classmethod
    def _canonical_output_names(
        cls,
        input_name: str,
        *,
        mode: ColorToGrayModule.ConversionMethod,
        image_type: ColorToGrayModule.ImageType,
        channel_indices: tuple[int, ...],
    ) -> tuple[str, ...]:
        """Return declaration-owned ColorToGray output names for sparse source."""
        base_name = cls._grayscale_base_name(input_name)
        if mode is cls.ConversionMethod.COMBINE:
            return (f"{base_name}Gray",)
        if image_type is cls.ImageType.CHANNELS:
            return tuple(f"{base_name}Channel{index + 1}" for index in channel_indices)
        declaration = cls.fixed_image_type(image_type)
        if any(
            index < 0 or index >= len(declaration.fixed_channels) for index in channel_indices
        ):
            raise ValueError(
                f"ColorToGray channel indices must address {image_type.value} "
                f"channels, got {channel_indices!r}."
            )
        return tuple(
            f"{base_name}{declaration.fixed_channels[index].output_suffix}"
            for index in channel_indices
        )

    @classmethod
    def _compound_setting_names(cls) -> tuple[str, ...]:
        return (
            cls.channel_count_setting,
            cls.channel_number_setting,
            cls.channel_weight_setting,
            *(_item for channel in cls.rgb_fixed_image_type.fixed_channels for _item in channel.for_channel_compound_setting_names()),
            *(
                channel.output_flag
                for declaration in (
                    cls.rgb_fixed_image_type,
                    cls.hsv_fixed_image_type,
                )
                for channel in declaration.fixed_channels
            ),
        )

    @classmethod
    def _setting_values(cls, records, setting_name) -> tuple[str, ...]:
        """Return sparse transient setting values owned by this module."""

        return tuple(
            record.value
            for record in records
            if setting_name_matches(record.name, setting_name)
        )

    @classmethod
    def _single_setting_value(cls, records, setting_name) -> str | None:
        """Return one sparse compile-time setting value for this module."""
        values = cls._setting_values(records, setting_name)
        if not values:
            return None
        if len(values) != 1:
            raise ValueError(
                "Expected one ColorToGray transient setting row for "
                f"{setting_name!r}, got {values!r}."
            )
        return values[0]

    @staticmethod
    def _grayscale_base_name(input_name: str) -> str:
        """Return the source-name stem used for canonical grayscale outputs."""
        for suffix in ("Color", "Colour"):
            if input_name.endswith(suffix) and len(input_name) > len(suffix):
                return input_name[: -len(suffix)]
        return input_name

    @classmethod
    def plan(
        cls, module: ModuleBlock, binder: SettingsBinder | None = None
    ) -> ColorToGrayModule.Plan:
        active_binder = SettingsBinder() if binder is None else binder
        mode = cls.conversion_method(module)
        image_type = cls.image_type(module)
        channel_indices = cls.channel_indices(module, mode, image_type, active_binder)
        return cls.Plan(
            input_image_name=cls.input_name(module),
            output_image_names=cls.output_image_names(
                module, mode, image_type, active_binder
            ),
            mode=mode,
            image_type=image_type,
            channel_indices=channel_indices,
            contributions=cls.contributions(
                module, mode, channel_indices, active_binder
            ),
        )

    @classmethod
    def input_name(cls, module: ModuleBlock) -> str:
        return required_setting_value(module, cls.input_image_setting)

    @classmethod
    def output_image_names(
        cls,
        module: ModuleBlock,
        mode: ColorToGrayModule.ConversionMethod | None = None,
        image_type: ColorToGrayModule.ImageType | None = None,
        binder: SettingsBinder | None = None,
    ) -> tuple[str, ...]:
        if binder is None:

            binder = SettingsBinder()
        if mode is None:
            mode = cls.conversion_method(module)
        if image_type is None:
            image_type = cls.image_type(module)
        if mode is cls.ConversionMethod.COMBINE:
            return (required_setting_value(module, cls.output_image_setting),)
        if image_type is cls.ImageType.CHANNELS:
            return setting_values(module, cls.channel_output_image_setting)
        declaration = cls.fixed_image_type(image_type)
        output_names = setting_values(module, cls.output_image_setting)
        output_flag_values = tuple(
            optional_setting_value(module, channel.output_flag)
            for channel in declaration.fixed_channels
        )
        if all(value is None for value in output_flag_values):
            if not output_names:
                raise ValueError(
                    f"ColorToGray({module.module_num}) sparse split mode declares "
                    "no output images."
                )
            return output_names
        enabled_indices = tuple(
            index
            for index, (channel, value) in enumerate(
                zip(declaration.fixed_channels, output_flag_values, strict=True)
            )
            if value is not None
            and cls.flag_enabled(module, binder, channel.output_flag)
        )
        if not enabled_indices:
            raise ValueError(
                f"ColorToGray({module.module_num}) split mode must declare at least one enabled output channel."
            )
        full_cellprofiler_row_count = declaration.output_offset + len(
            declaration.fixed_channels
        )
        if len(output_names) >= full_cellprofiler_row_count:
            return tuple(
                output_names[declaration.output_offset + index]
                for index in enabled_indices
            )
        if len(output_names) == len(enabled_indices):
            return output_names
        raise ValueError(
            f"ColorToGray({module.module_num}) split mode expected either "
            f"{full_cellprofiler_row_count} CellProfiler output rows or "
            f"{len(enabled_indices)} sparse public output rows, got "
            f"{len(output_names)}."
        )

    @classmethod
    def conversion_method(
        cls, module: ModuleBlock
    ) -> ColorToGrayModule.ConversionMethod:
        return coerce_cellprofiler_enum(
            cls.ConversionMethod,
            required_setting_value(module, cls.conversion_method_setting),
        )

    @classmethod
    def image_type(cls, module: ModuleBlock) -> ColorToGrayModule.ImageType:
        return coerce_cellprofiler_enum(
            cls.ImageType, required_setting_value(module, cls.image_type_setting)
        )

    @classmethod
    def channel_indices(
        cls,
        module: ModuleBlock,
        mode: ColorToGrayModule.ConversionMethod,
        image_type: ColorToGrayModule.ImageType,
        binder: SettingsBinder,
    ) -> tuple[int, ...]:
        if image_type is cls.ImageType.CHANNELS:
            channel_numbers = setting_values(module, cls.channel_number_setting)
            if not channel_numbers:
                return (0,)
            indices = tuple(
                (cls.channel_number_index(value) for value in channel_numbers)
            )
            if mode is cls.ConversionMethod.SPLIT:
                output_count = len(
                    setting_values(module, cls.channel_output_image_setting)
                )
                return indices[:output_count]
            return indices
        if mode is cls.ConversionMethod.COMBINE:
            return (0, 1, 2)
        declaration = cls.fixed_image_type(image_type)
        return tuple(
            index
            for index, channel in enumerate(declaration.fixed_channels)
            if cls.flag_enabled(module, binder, channel.output_flag)
        )

    @classmethod
    def contributions(
        cls,
        module: ModuleBlock,
        mode: ColorToGrayModule.ConversionMethod,
        channel_indices: tuple[int, ...],
        binder: SettingsBinder,
    ) -> tuple[float, ...]:
        if mode is cls.ConversionMethod.SPLIT:
            return tuple((1.0 for _index in channel_indices))
        if len(channel_indices) == 3:
            return tuple(
                (
                    float(
                        binder.parse_value(
                            setting, required_setting_value(module, setting)
                        )
                    )
                    for channel in cls.rgb_fixed_image_type.fixed_channels
                    if (setting := channel.weight_setting) is not None
                )
            )
        return tuple(
            (
                float(binder.parse_value(cls.channel_weight_setting, value))
                for value in setting_values(module, cls.channel_weight_setting)
            )
        )

    @classmethod
    def fixed_image_type(
        cls, image_type: ColorToGrayModule.ImageType
    ) -> ColorToGrayModule.FixedImageType:
        if image_type is cls.ImageType.RGB:
            return cls.rgb_fixed_image_type
        if image_type is cls.ImageType.HSV:
            return cls.hsv_fixed_image_type
        raise ValueError(f"{image_type.value!r} is not a fixed-channel image type.")

    @classmethod
    def flag_enabled(
        cls, module: ModuleBlock, binder: SettingsBinder, setting_name: str
    ) -> bool:
        return bool(
            binder.parse_value(
                setting_name, required_setting_value(module, setting_name)
            )
        )

    @staticmethod
    def channel_number_index(literal: str) -> int:
        match = re.search("([0-9]+)$", literal.strip())
        if match is None:
            raise ValueError(
                f"ColorToGray channel number lacks an integer suffix: {literal!r}"
            )
        return int(match.group(1)) - 1


@requires_payload_axis(ColourAxis)
@numpy(contract=FlexibleContract)
def color_to_gray(
    image: ImagePayload,
    mode: ColorToGrayMode = ColorToGrayMode.SPLIT,
    image_type: ImageChannelType = ImageChannelType.RGB,
    channel_indices: tuple[int, ...] = ColorToGrayModule.default_channel_indices,
    contributions: tuple[float, ...] = (1.0, 1.0, 1.0),
) -> np.ndarray | AlignedImageStack:
    """Convert a channel-last color image to selected grayscale outputs.

    Args:
        channel_indices: Zero-based color-channel positions to split or combine.
        contributions: Relative weights for the selected channels in combine mode;
            values cannot all be zero.
    """
    if mode is ColorToGrayMode.COMBINE:
        output = combine_color_to_gray(image, channel_indices, contributions)
        return image.with_pixels(output,
            metadata=color_to_gray_combine_output_metadata(image),)
    outputs = split_color_to_gray(image, image_type, channel_indices)
    return pack_aligned_image_outputs(
        tuple(
            image_type.scalar_output_projection.channel_output(
                image, channel_index=channel_index, output=output,
            )
            for channel_index, output in zip(channel_indices, outputs, strict=True)
        )
    )
