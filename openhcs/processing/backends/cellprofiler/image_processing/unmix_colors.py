from __future__ import annotations

from collections.abc import Sequence
from dataclasses import dataclass
from enum import Enum
from typing import ClassVar

import numpy as np

from openhcs.core.artifacts.kinds import ImageArtifactType
from openhcs.core.axes.axis_declarations import ColourAxis
from openhcs.core.callable.processing_contracts import FlexibleContract
from openhcs.core.memory.decorators import numpy
from openhcs.core.payload.aligned_image_payload import pack_aligned_image_outputs
from openhcs.core.payload.aligned_image_stacks import AlignedImageStack
from openhcs.core.payload.runtime_array_values import RuntimeArrayData
from openhcs.core.payload.runtime_image_values import ImagePayload
from openhcs.interop.cellprofiler.module_declarations import (
    CellProfilerModule,
    ValidatedHighConfidenceModule,
)
from openhcs.interop.cellprofiler.module_settings import BoundModuleSettings
from openhcs.interop.cellprofiler.parser import ModuleBlock, ModuleSetting
from openhcs.interop.cellprofiler.setting_names import (
    SettingNameFamily,
    block_setting_value,
    optional_setting_value,
    repeating_setting_blocks,
)
from openhcs.interop.cellprofiler.settings_binder import SettingToKeywordBinding


class UnmixColorsModule(
    ValidatedHighConfidenceModule, CellProfilerModule,
):
    module_name = "UnmixColors"
    function_name = "unmix_colors"
    input_image_setting = SettingNameFamily(
        "Select the input color image", aliases=("Color image",)
    )
    output_image_setting = SettingNameFamily(
        "Name the output image", aliases=("Image name",)
    )
    stain_setting = "Stain"
    red_absorbance_setting = "Red absorbance"
    green_absorbance_setting = "Green absorbance"
    blue_absorbance_setting = "Blue absorbance"
    stain_count_setting = "Stain count"
    input_image_binding = SettingToKeywordBinding.input(
        input_image_setting, ImageArtifactType
    )
    output_image_binding = SettingToKeywordBinding.output(
        output_image_setting, ImageArtifactType
    )
    setting_bindings: ClassVar[tuple[SettingToKeywordBinding, ...]] = (
        input_image_binding,
        output_image_binding,
    )

    @dataclass(frozen=True, slots=True)
    class OutputRow:
        image_name: str
        stain_name: str
        custom_absorbance: tuple[float, float, float]

    @classmethod
    def postprocess_bound_settings(
        cls,
        module: ModuleBlock,
        bound: BoundModuleSettings,
    ) -> BoundModuleSettings:
        rows = cls.output_rows(module)
        return bound.with_kwargs(
            {
                "stain_names": tuple((row.stain_name for row in rows)),
                "custom_absorbances": tuple((row.custom_absorbance for row in rows)),
            }
        ).with_consumed_settings(
            cls.stain_count_setting,
            cls.stain_setting,
            cls.red_absorbance_setting,
            cls.green_absorbance_setting,
            cls.blue_absorbance_setting,
        )

    @classmethod
    def output_rows(
        cls, module: ModuleBlock
    ) -> tuple[UnmixColorsModule.OutputRow, ...]:
        rows = tuple(
            (
                cls.output_row_from_block(module, block)
                for block in repeating_setting_blocks(
                    module.iter_settings(), start_name=cls.output_image_setting
                )
            )
        )
        cls.validate_output_rows(module, rows)
        return rows

    @classmethod
    def output_row_from_block(
        cls, module: ModuleBlock, block: tuple[ModuleSetting, ...]
    ) -> UnmixColorsModule.OutputRow:
        image_name = cls.symbol_name(
            block_setting_value(block, cls.output_image_setting)
        )
        stain_name = block_setting_value(block, cls.stain_setting)
        if not stain_name.strip():
            raise ValueError(
                f"Module {module.name}({module.module_num}) has an UnmixColors output row for {image_name!r} without a stain."
            )
        return cls.OutputRow(
            image_name=image_name,
            stain_name=stain_name,
            custom_absorbance=(
                float(
                    block_setting_value(
                        block, cls.red_absorbance_setting, default="0.5"
                    )
                ),
                float(
                    block_setting_value(
                        block, cls.green_absorbance_setting, default="0.5"
                    )
                ),
                float(
                    block_setting_value(
                        block, cls.blue_absorbance_setting, default="0.5"
                    )
                ),
            ),
        )

    @classmethod
    def validate_output_rows(
        cls, module: ModuleBlock, rows: tuple[UnmixColorsModule.OutputRow, ...]
    ) -> None:
        if not rows:
            raise ValueError(
                f"Module {module.name}({module.module_num}) declares no UnmixColors output rows."
            )
        expected_count = cls.expected_output_count(module)
        if expected_count is not None and expected_count != len(rows):
            raise ValueError(
                f"Module {module.name}({module.module_num}) declares stain count {expected_count}, but {len(rows)} UnmixColors output rows were parsed."
            )

    @classmethod
    def expected_output_count(cls, module: ModuleBlock) -> int | None:
        value = optional_setting_value(module, cls.stain_count_setting)
        if value is None:
            return None
        return int(value)

    @staticmethod
    def symbol_name(raw_value: str) -> str:
        normalized = raw_value.strip()
        if not normalized:
            raise ValueError("CellProfiler symbol names cannot be empty.")
        return normalized


class StainType(Enum):
    """Closed family of CellProfiler UnmixColors stain choices."""

    HEMATOXYLIN = ("Hematoxylin", (0.644, 0.717, 0.267))
    EOSIN = ("Eosin", (0.093, 0.954, 0.283))
    DAB = ("DAB", (0.268, 0.57, 0.776))
    FAST_RED = ("Fast red", (0.214, 0.851, 0.478))
    FAST_BLUE = ("Fast blue", (0.749, 0.606, 0.267))
    METHYL_BLUE = ("Methyl blue", (0.799, 0.591, 0.105))
    METHYL_GREEN = ("Methyl green", (0.98, 0.144, 0.133))
    AEC = ("AEC", (0.274, 0.679, 0.68))
    ANILINE_BLUE = ("Aniline blue", (0.853, 0.509, 0.113))
    AZOCARMINE = ("Azocarmine", (0.071, 0.977, 0.198))
    ALCIAN_BLUE = ("Alcian blue", (0.875, 0.458, 0.158))
    PAS = ("PAS", (0.175, 0.972, 0.155))
    HEMATOXYLIN_AND_PAS = ("Hematoxylin and PAS", (0.553, 0.754, 0.354))
    FEULGEN = ("Feulgen", (0.464, 0.83, 0.308))
    METHYLENE_BLUE = ("Methylene blue", (0.553, 0.754, 0.354))
    ORANGE_G = ("Orange-G", (0.107, 0.368, 0.923))
    PONCEAU_FUCHSIN = ("Ponceau-fuchsin", (0.1, 0.737, 0.668))
    CUSTOM = ("Custom", None)

    @property
    def display_name(self) -> str:
        return self.value[0]

    @property
    def calibrated_absorbance(self) -> tuple[float, float, float]:
        absorbance = self.value[1]
        if absorbance is None:
            raise ValueError("Custom stains require explicit absorbance values.")
        return absorbance


@dataclass(frozen=True, slots=True)
class StainDefinition:
    """One stain row participating in CellProfiler color deconvolution."""

    stain: StainType
    custom_absorbance: tuple[float, float, float] | None = None

    @property
    def absorbance(self) -> np.ndarray:
        if self.stain is StainType.CUSTOM:
            if self.custom_absorbance is None:
                raise ValueError("Custom UnmixColors rows require absorbance values.")
            absorbance = self.custom_absorbance
        else:
            absorbance = self.stain.calibrated_absorbance
        return _normalized_absorbance(absorbance)


@numpy(contract=FlexibleContract)
def unmix_colors(
    image: ImagePayload,
    stain_names: Sequence[StainType] = (StainType.HEMATOXYLIN, StainType.EOSIN),
    custom_absorbances: Sequence[Sequence[float] | None] = (None, None),
) -> RuntimeArrayData | AlignedImageStack:
    """Unmix one RGB image into one image per configured CellProfiler stain row.

    Args:
        stain_names: Ordered stain types to unmix into separate output images.
        custom_absorbances: Optional RGB optical-density vector corresponding to
            each stain in ``stain_names``.
    """
    if not stain_names:
        raise ValueError("UnmixColors requires at least one stain in stain_names.")
    rgb_image = _as_rgb_image(image)
    output_metadata = image.metadata.without_axis(ColourAxis)
    return pack_aligned_image_outputs(
        tuple(
            image.with_pixels(
                output,
                metadata=output_metadata,
            )
            for output in _unmix_stain_outputs(
                rgb_image,
                _stain_definitions(stain_names, custom_absorbances),
            )
        )
    )


def _stain_definitions(
    stain_names: Sequence[StainType],
    custom_absorbances: Sequence[Sequence[float] | None],
) -> tuple[StainDefinition, ...]:
    if len(stain_names) != len(custom_absorbances):
        raise ValueError(
            "UnmixColors stain_names and custom_absorbances must have the same length."
        )
    return tuple(
        (
            StainDefinition(
                stain=stain_name,
                custom_absorbance=(
                    None
                    if custom_absorbance is None
                    else _coerce_custom_absorbance(custom_absorbance)
                ),
            )
            for stain_name, custom_absorbance in zip(
                stain_names, custom_absorbances, strict=True
            )
        )
    )


def _unmix_stain_outputs(
    image: np.ndarray, definitions: tuple[StainDefinition, ...]
) -> tuple[np.ndarray, ...]:
    if not definitions:
        raise ValueError("UnmixColors requires at least one stain definition.")
    inverse_matrix = np.linalg.pinv(
        np.asarray([definition.absorbance for definition in definitions])
    )
    return tuple(
        (
            _run_unmix_output(image, inverse_matrix[:, index])
            for index in range(len(definitions))
        )
    )


def _run_unmix_output(image: np.ndarray, inverse_absorbances: np.ndarray) -> np.ndarray:
    eps = 1.0 / 256.0 / 2.0
    log_image = np.log(image + eps)
    broadcast_shape = (1,) * (log_image.ndim - 1) + (3,)
    scaled_image = log_image * inverse_absorbances.reshape(broadcast_shape)
    result = np.exp(np.sum(scaled_image, axis=-1)) - eps
    return (1.0 - np.clip(result, 0.0, 1.0)).astype(np.float32)


def _as_rgb_image(image: np.ndarray) -> np.ndarray:
    array = np.asarray(image, dtype=np.float32)
    if array.ndim == 2:
        return np.stack((array, array, array), axis=-1)
    if array.ndim >= 3 and array.shape[-1] == 3:
        return array
    if array.ndim == 3 and array.shape[0] == 3:
        return np.moveaxis(array, 0, -1)
    if array.ndim >= 4 and array.shape[1] == 3:
        return np.moveaxis(array, 1, -1)
    raise ValueError(
        f"UnmixColors expects an RGB image with three color channels on the first or last channel axis, got shape {array.shape}."
    )


def _normalized_absorbance(absorbance: Sequence[float]) -> np.ndarray:
    vector = np.asarray(tuple((float(channel) for channel in absorbance)))
    if vector.shape != (3,):
        raise ValueError(
            f"UnmixColors absorbance vectors must have three channels, got {vector}."
        )
    norm = np.sqrt(np.sum(vector**2))
    if norm <= 0:
        raise ValueError("UnmixColors absorbance vectors cannot be zero.")
    return vector / norm


def _coerce_custom_absorbance(
    absorbance: Sequence[float],
) -> tuple[float, float, float]:
    red, green, blue = absorbance
    return (float(red), float(green), float(blue))
