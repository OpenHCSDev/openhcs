from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass
from enum import Enum
from typing import Any, ClassVar

import numpy as np

from openhcs.core.artifacts.kinds import ImageArtifactType
from openhcs.core.artifacts.relations import (
    GroupLineageSourceRelation,
    SourceStackLineageSourceRelation,
)
from openhcs.core.artifacts.specs import ArtifactSpecCollection
from openhcs.core.callable.callable_contract import CallableContract
from openhcs.core.callable.function_pattern_syntax import FunctionInvocationKey
from openhcs.core.callable.processing_contracts import Pure2DContract, Pure3DContract
from openhcs.core.config.pipeline_config import StepSourceBindingsConfig
from openhcs.core.memory.decorators import numpy
from openhcs.core.payload.image_shapes import trailing_spatial_target_shape
from openhcs.core.payload.runtime_array_values import RuntimeArrayData
from openhcs.core.payload.runtime_image_values import ImagePayload
from openhcs.core.steps.function_runtime import RuntimeCallableKwargs
from openhcs.interop.cellprofiler.module_declarations import CellProfilerModule
from openhcs.interop.cellprofiler.parser_models import ModuleBlock
from openhcs.interop.cellprofiler.setting_names import (
    SettingNameFamily,
    optional_setting_value,
    required_setting_value,
    setting_values,
)
from openhcs.interop.cellprofiler.settings_binder import (
    SettingsBinder,
    SettingToKeywordBinding,
    coerce_cellprofiler_enum,
    parse_cellprofiler_float,
    parse_cellprofiler_int,
)


class ResizeDimensionSpecification(Enum):
    """Resize target-size authorities exposed by CellProfiler settings."""

    MANUAL = "Manual"
    IMAGE = "Image"


def _parse_resize_method_setting(value: str) -> str:
    normalized = value.strip().lower()
    if "fraction" in normalized or "multiple" in normalized:
        return "by_factor"
    if "specific" in normalized or "dimension" in normalized or "manual" in normalized:
        return "to_size"
    return coerce_cellprofiler_enum(ResizeMethod, value).value


def _parse_resize_interpolation_setting(value: str) -> str:
    return coerce_cellprofiler_enum(InterpolationMethod, value).value


class ResizeModule(CellProfilerModule):
    module_name = "Resize"
    function_name = "resize"
    function_variants = ("resize_volumetric",)
    input_image_setting = SettingNameFamily("Select the input image")
    desired_dimensions_image_setting = SettingNameFamily(
        "Select the image with the desired dimensions"
    )
    output_image_setting = SettingNameFamily("Name the output image")
    input_image_binding = SettingToKeywordBinding.input(
        input_image_setting, ImageArtifactType
    )
    desired_dimensions_image_binding = SettingToKeywordBinding.input(
        desired_dimensions_image_setting, ImageArtifactType
    )
    output_image_binding = SettingToKeywordBinding.output(
        output_image_setting, ImageArtifactType
    )
    method_setting = SettingNameFamily("Resizing method")
    factor_setting = SettingNameFamily("Resizing factor")
    factor_x_setting = SettingNameFamily("X Resizing factor")
    factor_y_setting = SettingNameFamily("Y Resizing factor")
    factor_z_setting = SettingNameFamily("Z Resizing factor")
    width_setting = SettingNameFamily(
        "Width of the final image", aliases=("Width (x) of the final image",)
    )
    height_setting = SettingNameFamily(
        "Height of the final image", aliases=("Height (y) of the final image",)
    )
    planes_setting = SettingNameFamily("# of planes (z) in the final image")
    interpolation_setting = SettingNameFamily("Interpolation method")
    setting_bindings: ClassVar[tuple[SettingToKeywordBinding, ...]] = (
        input_image_binding,
        desired_dimensions_image_binding,
        output_image_binding,
        SettingToKeywordBinding(
            method_setting,
            "resize_method",
            _parse_resize_method_setting,
        ),
        SettingToKeywordBinding(
            factor_x_setting,
            "resizing_factor_x",
            parse_cellprofiler_float,
        ),
        SettingToKeywordBinding(
            factor_y_setting,
            "resizing_factor_y",
            parse_cellprofiler_float,
        ),
        SettingToKeywordBinding(
            factor_z_setting,
            "resizing_factor_z",
            parse_cellprofiler_float,
        ),
        SettingToKeywordBinding(
            width_setting,
            "specific_width",
            parse_cellprofiler_int,
        ),
        SettingToKeywordBinding(
            height_setting,
            "specific_height",
            parse_cellprofiler_int,
        ),
        SettingToKeywordBinding(
            planes_setting,
            "specific_planes",
            parse_cellprofiler_int,
        ),
        SettingToKeywordBinding(
            interpolation_setting,
            "interpolation",
            _parse_resize_interpolation_setting,
        ),
    )
    dimension_specification_setting = SettingNameFamily(
        "Method to specify the dimensions"
    )
    additional_image_count_setting = SettingNameFamily("Additional image count")
    volumetric_settings = (factor_z_setting, planes_setting)

    @classmethod
    def bind_settings(cls, module, *, binder):
        """Bind scalar rows and the legacy shared X/Y factor row."""

        dimension_method = optional_setting_value(
            module, cls.dimension_specification_setting
        )
        resizing_method = optional_setting_value(module, cls.method_setting)
        if dimension_method is not None and resizing_method is not None:
            cls.resize_method(resizing_method).require_supported_dimension_method(
                dimension_method
            )
        bound = cls._bind_declared_settings(module, binder=binder)
        bound = bound.with_kwargs(cls._resize_kwargs(module, binder))
        bound = bound.with_consumed_settings(
            cls.factor_setting,
            cls.dimension_specification_setting,
            cls.additional_image_count_setting,
        )
        return cls._finalize_bound_settings(module, binder=binder, bound=bound)

    @classmethod
    def _resize_kwargs(
        cls, module: ModuleBlock, binder: SettingsBinder
    ) -> RuntimeCallableKwargs:
        del binder
        kwargs: dict[str, Any] = {}
        resizing_method = optional_setting_value(module, cls.method_setting)
        if resizing_method is not None:
            kwargs["resize_method"] = cls.resize_method(resizing_method).value
        resizing_factor = optional_setting_value(module, cls.factor_setting)
        if resizing_factor is not None:
            factor = parse_cellprofiler_float(resizing_factor)
            kwargs["resizing_factor_x"] = factor
            kwargs["resizing_factor_y"] = factor
        factor_x = optional_setting_value(module, cls.factor_x_setting)
        if factor_x is not None:
            kwargs["resizing_factor_x"] = parse_cellprofiler_float(factor_x)
        factor_y = optional_setting_value(module, cls.factor_y_setting)
        if factor_y is not None:
            kwargs["resizing_factor_y"] = parse_cellprofiler_float(factor_y)
        factor_z = optional_setting_value(module, cls.factor_z_setting)
        if factor_z is not None:
            kwargs["resizing_factor_z"] = parse_cellprofiler_float(factor_z)
        width = optional_setting_value(module, cls.width_setting)
        if width is not None:
            kwargs["specific_width"] = parse_cellprofiler_int(width)
        height = optional_setting_value(module, cls.height_setting)
        if height is not None:
            kwargs["specific_height"] = parse_cellprofiler_int(height)
        planes = optional_setting_value(module, cls.planes_setting)
        if planes is not None:
            kwargs["specific_planes"] = parse_cellprofiler_int(planes)
        interpolation = optional_setting_value(module, cls.interpolation_setting)
        if interpolation is not None:
            kwargs["interpolation"] = coerce_cellprofiler_enum(
                InterpolationMethod, interpolation
            ).value
        return kwargs

    @staticmethod
    def resize_method(value: str) -> ResizeMethod:
        return ResizeMethod(_parse_resize_method_setting(value))

    @classmethod
    def resolve_function(
        cls,
        module: ModuleBlock,
        *,
        contract: CallableContract,
        source_bindings: StepSourceBindingsConfig,
    ) -> Callable[..., object]:
        del contract, source_bindings
        function_name = (
            cls.function_variants[0]
            if any(
                (setting_values(module, setting) for setting in cls.volumetric_settings)
            )
            else str(cls.function_name)
        )
        return cls.require_callable(function_name)

    @classmethod
    def active_artifact_bindings(
        cls,
        module: ModuleBlock | None = None,
        *,
        invocation_key: FunctionInvocationKey | None = None,
    ) -> tuple[SettingToKeywordBinding, ...]:
        """Declare the size-reference role selected by Resize behavior."""

        bindings = super().active_artifact_bindings(
            module,
            invocation_key=invocation_key,
        )
        if module is None:
            return bindings
        resize_method = optional_setting_value(module, cls.method_setting)
        dimension_specification = optional_setting_value(
            module,
            cls.dimension_specification_setting,
        )
        uses_dimensions_image = (
            resize_method is not None
            and cls.resize_method(resize_method) is ResizeMethod.TO_SIZE
            and dimension_specification is not None
            and coerce_cellprofiler_enum(
                ResizeDimensionSpecification,
                dimension_specification,
            )
            is ResizeDimensionSpecification.IMAGE
        )
        return tuple(
            binding
            for binding in bindings
            if uses_dimensions_image
            or binding is not cls.desired_dimensions_image_binding
        )

    @classmethod
    def artifact_output_relations(
        cls,
        module,
        *,
        invocation_key,
        step_context,
        binding,
        name,
        artifact_inputs: ArtifactSpecCollection,
        output_position: int,
    ):
        """Preserve plane identity unless volumetric resizing changes that axis."""

        del invocation_key, step_context, binding, name, output_position
        source = artifact_inputs.require_by_name_and_artifact_type(
            required_setting_value(module, cls.input_image_setting),
            ImageArtifactType,
        )
        relation_type = SourceStackLineageSourceRelation
        if any(setting_values(module, item) for item in cls.volumetric_settings):
            resize_method = cls.resize_method(
                required_setting_value(module, cls.method_setting)
            )
            if (
                resize_method is ResizeMethod.TO_SIZE
                or parse_cellprofiler_float(
                    required_setting_value(module, cls.factor_z_setting)
                )
                != 1.0
            ):
                relation_type = GroupLineageSourceRelation
        return (relation_type(source=source.ref()),)


class ResizeMethod(Enum):
    BY_FACTOR = "by_factor"
    TO_SIZE = "to_size"

    def require_supported_dimension_method(self, dimension_method: str) -> None:
        if self is ResizeMethod.TO_SIZE and "manual" not in dimension_method.casefold():
            raise NotImplementedError(
                "Resize-to-size currently requires manually declared dimensions."
            )

    def resolve_shape(
        self,
        input_shape: tuple[int, ...],
        resizing_factors: tuple[float, ...],
        specific_shape: tuple[int, ...],
    ) -> tuple[int, ...]:
        """Compute the resized spatial shape owned by this resize method."""
        if self is ResizeMethod.BY_FACTOR:
            return tuple(
                int(np.round(axis_size * factor))
                for axis_size, factor in zip(input_shape, resizing_factors, strict=True)
            )
        return specific_shape


class InterpolationMethod(Enum):
    NEAREST_NEIGHBOR = "nearest_neighbor"
    BILINEAR = "bilinear"
    BICUBIC = "bicubic"

    @property
    def order(self) -> int:
        """Spline interpolation order passed to skimage.transform.resize."""
        if self is InterpolationMethod.NEAREST_NEIGHBOR:
            return 0
        if self is InterpolationMethod.BILINEAR:
            return 1
        if self is InterpolationMethod.BICUBIC:
            return 3
        raise TypeError(f"Unsupported Resize interpolation {self!r}.")


@dataclass(frozen=True, slots=True)
class ResizeGeometry:
    """CellProfiler resize geometry for pixels and per-pixel validity masks."""

    output_shape: tuple[int, ...]
    interpolation_order: int

    @classmethod
    def from_parameters(
        cls,
        input_shape: tuple[int, ...],
        *,
        resize_method: ResizeMethod,
        resizing_factors: tuple[float, ...],
        specific_shape: tuple[int, ...],
        interpolation: InterpolationMethod,
    ) -> ResizeGeometry:
        return cls(
            output_shape=resize_method.resolve_shape(
                input_shape, resizing_factors, specific_shape
            ),
            interpolation_order=interpolation.order,
        )

    @classmethod
    def from_trailing_spatial_parameters(
        cls,
        input_shape: tuple[int, ...],
        *,
        resize_method: ResizeMethod,
        resizing_factors: tuple[float, ...],
        specific_shape: tuple[int, ...],
        interpolation: InterpolationMethod,
    ) -> ResizeGeometry:
        resizing_factors, specific_shape = cls.effective_trailing_spatial_parameters(
            input_shape=input_shape,
            resizing_factors=resizing_factors,
            specific_shape=specific_shape,
        )
        spatial_rank = len(resizing_factors)
        output_spatial_shape = resize_method.resolve_shape(
            input_shape[-spatial_rank:], resizing_factors, specific_shape
        )
        return cls(
            output_shape=trailing_spatial_target_shape(
                input_shape, output_spatial_shape
            ),
            interpolation_order=interpolation.order,
        )

    @staticmethod
    def effective_trailing_spatial_parameters(
        *,
        input_shape: tuple[int, ...],
        resizing_factors: tuple[float, ...],
        specific_shape: tuple[int, ...],
    ) -> tuple[tuple[float, ...], tuple[int, ...]]:
        """Project declared trailing spatial parameters onto the runtime array rank."""
        spatial_rank = min(len(input_shape), len(resizing_factors), len(specific_shape))
        if spatial_rank <= 0:
            raise ValueError(
                "Resize requires at least one runtime axis and one declared spatial axis."
            )
        return (resizing_factors[-spatial_rank:], specific_shape[-spatial_rank:])

    @staticmethod
    def resolve_interpolation_order(interpolation: InterpolationMethod) -> int:
        return interpolation.order

    def resize_pixels(self, pixels: Any) -> np.ndarray:
        import skimage.transform

        return skimage.transform.resize(
            pixels,
            self.output_shape,
            order=self.interpolation_order,
            mode="symmetric",
            preserve_range=True,
        ).astype(np.asarray(pixels).dtype, copy=False)

    def resize_mask(self, mask: np.ndarray) -> np.ndarray:
        """Resize CP image validity masks using the same geometry as pixels."""
        mask_array = np.asarray(mask, dtype=bool)
        output_shape = self.output_shape[-mask_array.ndim :]
        resized = mask_array
        valid_axes: list[np.ndarray] = []
        for axis, (input_size, output_size) in enumerate(
            zip(mask_array.shape, output_shape, strict=True)
        ):
            grid_positions = (
                (np.arange(output_size, dtype=np.float64) + 0.5)
                * input_size
                / output_size
            )
            source_indices = np.clip(
                np.floor(grid_positions).astype(np.intp), 0, input_size - 1
            )
            resized = np.take(resized, source_indices, axis=axis)
            valid_axes.append(
                (grid_positions >= 0.5) & (grid_positions <= input_size - 0.5)
            )
        for axis, valid in enumerate(valid_axes):
            axis_shape = [1] * resized.ndim
            axis_shape[axis] = valid.size
            resized &= valid.reshape(axis_shape)
        return resized

    def resize_payload(self, image: Any) -> Any:
        pixels = image.data
        output_pixels = self.resize_pixels(pixels)
        mask = image.mask_for_data(pixels)
        metadata = image.metadata
        output_spatial_shape = metadata.spatial_shape_yx(output_pixels)
        if output_spatial_shape is None:
            raise ValueError("Resize output does not declare two spatial axes.")
        metadata = metadata.with_spatial_resize(output_spatial_shape)
        if self.interpolation_order != 0:
            metadata = metadata.without_unit_interval_intensity_scale()
        mask_array = (
            np.ones(tuple(np.asarray(pixels).shape), dtype=bool)
            if mask is None
            else np.asarray(mask, dtype=bool)
        )
        return metadata.payload_with(
            output_pixels,
            self.resize_mask(mask_array),
        )


@numpy(contract=Pure2DContract)
def resize(
    image: ImagePayload,
    resize_method: ResizeMethod = ResizeMethod.BY_FACTOR,
    resizing_factor_x: float = 0.25,
    resizing_factor_y: float = 0.25,
    specific_width: int = 100,
    specific_height: int = 100,
    interpolation: InterpolationMethod = InterpolationMethod.NEAREST_NEIGHBOR,
) -> RuntimeArrayData:
    """Resize a CellProfiler image plane by factor or explicit dimensions."""
    pixels = image.data
    geometry = ResizeGeometry.from_parameters(
        tuple(np.asarray(pixels).shape[:2]),
        resize_method=resize_method,
        resizing_factors=(resizing_factor_y, resizing_factor_x),
        specific_shape=(specific_height, specific_width),
        interpolation=interpolation,
    )
    return geometry.resize_payload(image)


@numpy(contract=Pure3DContract)
def resize_volumetric(
    image: ImagePayload,
    resize_method: ResizeMethod = ResizeMethod.BY_FACTOR,
    resizing_factor_x: float = 0.25,
    resizing_factor_y: float = 0.25,
    resizing_factor_z: float = 0.25,
    specific_width: int = 100,
    specific_height: int = 100,
    specific_planes: int = 10,
    interpolation: InterpolationMethod = InterpolationMethod.NEAREST_NEIGHBOR,
) -> RuntimeArrayData:
    """Resize a CellProfiler ZYX image volume by factor or explicit dimensions."""
    pixels = image.data
    geometry = ResizeGeometry.from_trailing_spatial_parameters(
        tuple(np.asarray(pixels).shape),
        resize_method=resize_method,
        resizing_factors=(resizing_factor_z, resizing_factor_y, resizing_factor_x),
        specific_shape=(specific_planes, specific_height, specific_width),
        interpolation=interpolation,
    )
    return geometry.resize_payload(image)
