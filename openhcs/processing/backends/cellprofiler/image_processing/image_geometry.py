"""Shared CellProfiler image-plane geometry semantics."""

from __future__ import annotations

from typing import ClassVar

from openhcs.core.callable.function_pattern_syntax import FunctionInvocationKey
from dataclasses import replace
from enum import Enum
from openhcs.core.artifacts.specs import ArtifactSpecCollection
from openhcs.core.artifacts.relations import InputStackBroadcastSourceRelation
from openhcs.core.artifacts.kinds import ImageArtifactType, ObjectLabelsArtifactType
from openhcs.interop.cellprofiler.parser_models import ModuleBlock
from openhcs.interop.cellprofiler.settings_binder import coerce_cellprofiler_enum
from openhcs.interop.cellprofiler.setting_names import SettingNameFamily
from openhcs.interop.cellprofiler.settings_binder import (
    SettingToKeywordBinding,
    cellprofiler_enum_setting_parser,
    parse_cellprofiler_bool,
)
from openhcs.interop.cellprofiler.module_artifact_declarations import ObjectArtifactInputModule
from openhcs.interop.cellprofiler.setting_names import setting_values

from openhcs.processing.backends.cellprofiler.image_processing.flip_and_rotate import (
    FlipMethod,
    RotateMethod,
)


class MaskSource(Enum):
    """Mask source domains exposed by MaskImage settings."""

    OBJECTS = "objects"
    IMAGE = "image"


class MaskImageModule(ObjectArtifactInputModule):
    module_name = "MaskImage"
    function_name = "mask_image"
    input_image_setting = SettingNameFamily("Select the input image")
    masking_image_setting = SettingNameFamily("Select image for mask")
    masking_objects_setting = SettingNameFamily("Select object for mask")
    output_image_setting = SettingNameFamily("Name the output image")
    mask_source_setting = SettingNameFamily("Use objects or an image as a mask?")
    input_image_binding = SettingToKeywordBinding.input(
        input_image_setting, ImageArtifactType
    )
    masking_image_binding = SettingToKeywordBinding.input(
        masking_image_setting,
        ImageArtifactType,
        runtime_parameter_name="mask",
    )
    masking_objects_binding = SettingToKeywordBinding.input(
        masking_objects_setting,
        ObjectLabelsArtifactType,
        runtime_parameter_name="mask",
    )
    output_image_binding = SettingToKeywordBinding.output(
        output_image_setting, ImageArtifactType
    )
    mask_source_binding = SettingToKeywordBinding(
        mask_source_setting,
        "mask_source",
        cellprofiler_enum_setting_parser(MaskSource),
    )
    setting_bindings: ClassVar[tuple[SettingToKeywordBinding, ...]] = (
        input_image_binding,
        masking_image_binding,
        masking_objects_binding,
        output_image_binding,
        mask_source_binding,
        SettingToKeywordBinding(
            "Invert the mask?", "invert_mask", parse_cellprofiler_bool
        ),
    )

    @classmethod
    def active_artifact_bindings(
        cls,
        module: ModuleBlock | None = None,
        *,
        invocation_key: FunctionInvocationKey | None = None,
    ) -> tuple[SettingToKeywordBinding, ...]:
        """Return the image or object mask selected by this module."""

        bindings = super().active_artifact_bindings(
            module,
            invocation_key=invocation_key,
        )
        if module is None:
            return bindings
        if cls._mask_source(module) is MaskSource.IMAGE:
            inactive = cls.masking_objects_binding
        else:
            inactive = cls.masking_image_binding
        return tuple(binding for binding in bindings if binding is not inactive)

    @classmethod
    def _mask_source(cls, module: ModuleBlock) -> MaskSource:
        values = setting_values(module, cls.mask_source_setting)
        if len(values) > 1:
            raise ValueError(
                f"MaskImage declares multiple mask-source rows: {values!r}."
            )
        return coerce_cellprofiler_enum(
            MaskSource,
            values[0] if values else MaskSource.IMAGE.value,
        )

    @classmethod
    def finalize_artifact_contract_inputs(
        cls,
        module,
        *,
        invocation_key,
        step_context,
        artifact_inputs: ArtifactSpecCollection,
    ):
        inputs = ArtifactSpecCollection(
            super().finalize_artifact_contract_inputs(
                module,
                invocation_key=invocation_key,
                step_context=step_context,
                artifact_inputs=artifact_inputs,
            )
        )
        if cls._mask_source(module) is not MaskSource.IMAGE:
            return inputs.specs

        image_names = setting_values(module, cls.input_image_setting)
        mask_names = setting_values(module, cls.masking_image_setting)
        if len(image_names) != 1 or len(mask_names) != 1:
            raise ValueError(
                f"Module {module.name}({module.module_num}) requires exactly one "
                "primary image and one image-mask input to declare stack broadcast; "
                f"got primary={image_names!r}, mask={mask_names!r}."
            )
        image = inputs.require_by_name_and_artifact_type(
            image_names[0],
            ImageArtifactType,
        )
        mask = inputs.require_by_name_and_artifact_type(
            mask_names[0],
            ImageArtifactType,
        )
        if mask.ref() == image.ref():
            raise ValueError(
                f"Module {module.name}({module.module_num}) cannot declare image "
                f"{image.name!r} as both the primary image and image-mask input; "
                "stack broadcast requires an exact distinct source."
            )
        related_mask = mask.with_group_scope_relation(
            InputStackBroadcastSourceRelation(source=image.ref())
        )
        return tuple(
            related_mask if spec.ref() == mask.ref() else spec for spec in inputs.specs
        )


from dataclasses import dataclass
from typing import Any
import numpy as np
from openhcs.core.payload.runtime_image_values import PlainImagePayload
from openhcs.core.payload.runtime_slice_projection import RuntimeSliceProjection
from openhcs.core.memory.decorators import numpy
from openhcs.core.payload.runtime_array_values import RuntimeArrayData
from openhcs.core.object_labels.runtime_object_labels import (
    ObjectLabelValue,
)
from openhcs.core.pipeline.function_contracts import special_inputs
from openhcs.core.callable.processing_contracts import (
    FlexibleContract,
    Pure2DContract,
)
from openhcs.core.axes.axis_declarations import ColourAxis
from openhcs.core.payload.runtime_image_values import ImagePayload


FlipMethod.NONE.cellprofiler_literals = ("Do not flip",)
FlipMethod.LEFT_TO_RIGHT.cellprofiler_literals = ("Left to right",)
FlipMethod.TOP_TO_BOTTOM.cellprofiler_literals = ("Top to bottom",)
FlipMethod.BOTH.cellprofiler_literals = ("Left to right and top to bottom",)
RotateMethod.NONE.cellprofiler_literals = ("Do not rotate",)
RotateMethod.ANGLE.cellprofiler_literals = ("Enter angle",)
RotateMethod.COORDINATES.cellprofiler_literals = ("Enter coordinates",)


@dataclass(frozen=True, slots=True)
class CellProfilerPlaneGeometry:
    """One CellProfiler XY plane coordinate system."""

    shape: tuple[int, int]

    @classmethod
    def from_image_plane(cls, image: Any) -> CellProfilerPlaneGeometry:
        image = ImagePayload.of(image)
        image_array = np.asarray(image.data)
        metadata = image.metadata
        metadata.plane_axis.require_unstacked(
            "CellProfiler plane geometry requires an already-projected image; "
            f"got declared {metadata.plane_axis.name!r} plane axis."
        )
        channel_axis = metadata.axis_index(ColourAxis, image_array)
        expected_rank = 2 if channel_axis is None else 3
        if image_array.ndim != expected_rank:
            raise ValueError(
                "CellProfiler XY plane storage does not match its declared channel "
                f"layout: shape {image_array.shape!r}, channel axis {channel_axis!r}."
            )
        spatial_shape = metadata.spatial_shape_yx(image_array)
        if spatial_shape is None:
            raise ValueError(
                "CellProfiler XY plane metadata does not declare two spatial axes."
            )
        return cls(spatial_shape)

    @property
    def spatial_shape(self) -> tuple[int, ...]:
        return self.shape

    def binary_mask(
        self,
        mask: np.ndarray | ObjectLabelValue,
        *,
        threshold: float = 0.5,
        labels: bool = False,
    ) -> np.ndarray:
        mask_array = binary_mask_plane(mask, threshold=threshold, labels=labels)
        if tuple(mask_array.shape) != self.spatial_shape:
            raise ValueError(
                "CellProfiler mask shape must exactly match the selected image "
                f"domain; got {mask_array.shape!r} for {self.spatial_shape!r}."
            )
        return mask_array.astype(bool, copy=False)

    def label_plane(self, labels: np.ndarray) -> np.ndarray:
        return align_label_plane_to_shape(
            labels.astype(np.int32),
            self.spatial_shape,
        )


@dataclass(frozen=True, slots=True)
class CellProfilerImageMaskPlane:
    """One image plane paired with a binary mask in the same XY geometry."""

    image: np.ndarray
    mask: np.ndarray

    def __post_init__(self) -> None:
        geometry = CellProfilerPlaneGeometry.from_image_plane(self.image)
        if tuple(self.mask.shape) != geometry.spatial_shape:
            raise ValueError(
                f"CellProfilerImageMaskPlane mask shape must match image spatial shape; got mask {self.mask.shape!r} for image {geometry.shape!r}."
            )


def aligned_image_mask_planes(
    image: np.ndarray,
    mask: np.ndarray | ObjectLabelValue,
    *,
    threshold: float = 0.5,
    labels: bool = False,
) -> tuple[CellProfilerImageMaskPlane, ...]:
    """Pair image and mask planes with exact declared runtime cardinality."""
    image_planes = RuntimeSliceProjection.alignment_slices(image)
    mask_planes = RuntimeSliceProjection.alignment_slices(mask)
    if len(image_planes) != len(mask_planes):
        raise ValueError(
            "CellProfiler image and mask cardinalities must exactly match after "
            f"typed runtime projection; got {len(image_planes)} image plane(s) "
            f"and {len(mask_planes)} mask plane(s)."
        )
    return tuple(
        CellProfilerImageMaskPlane(
            image=image_plane,
            mask=CellProfilerPlaneGeometry.from_image_plane(image_plane).binary_mask(
                mask_plane,
                threshold=threshold,
                labels=labels,
            ),
        )
        for image_plane, mask_plane in zip(image_planes, mask_planes, strict=True)
    )


def restore_image_mask_planes(
    original_image: np.ndarray, masked_planes: tuple[np.ndarray, ...]
) -> Any:
    """Restore masked planes through the image payload's declared owner."""
    if not masked_planes:
        raise ValueError("Cannot restore an empty CellProfiler image plane set.")
    return ImagePayload.of(original_image).restore_masked_planes(masked_planes)


def binary_mask_plane(
    mask: np.ndarray | ObjectLabelValue,
    *,
    threshold: float = 0.5,
    labels: bool = False,
) -> np.ndarray:
    """Convert one CellProfiler mask/label plane to a 2D boolean mask."""
    mask = ImagePayload.of(mask)
    mask_array = np.asarray(mask.dense_label_array())
    if labels:
        if mask_array.ndim != 2:
            raise ValueError(
                "CellProfiler object masks require one projected 2-D label plane, "
                f"got shape {mask_array.shape!r}."
            )
        return mask_array > 0
    channel_axis = mask.metadata.axis_index(ColourAxis, mask)
    if channel_axis is not None:
        return np.any(mask_array > threshold, axis=channel_axis)
    if mask_array.ndim != 2:
        raise ValueError(
            "CellProfiler image masks require a projected 2-D image or an "
            "explicit source channel axis; "
            f"got shape {mask_array.shape!r}."
        )
    return mask_array > threshold


def align_binary_mask_to_shape(mask: np.ndarray, shape: tuple[int, ...]) -> np.ndarray:
    """Validate a boolean mask against an explicitly selected image domain."""
    if tuple(mask.shape) != tuple(shape):
        raise ValueError(
            "CellProfiler binary mask shape must exactly match the selected "
            f"image domain; got {mask.shape!r} for {shape!r}."
        )
    return mask.astype(bool, copy=False)


def align_volume_mask_to_shape(
    mask: np.ndarray, shape_yx: tuple[int, int]
) -> np.ndarray:
    """Validate a volume mask's spatial shape after domain selection."""
    if mask.ndim != 3 or tuple(mask.shape[-2:]) != tuple(shape_yx):
        raise ValueError(
            "CellProfiler volume mask must be ZYX with the selected XY shape; "
            f"got {mask.shape!r} for {shape_yx!r}."
        )
    return mask.astype(bool, copy=False)


def align_label_plane_to_shape(
    labels: np.ndarray, shape: tuple[int, ...]
) -> np.ndarray:
    """Validate dense labels against an explicitly selected image domain."""
    labels = np.asarray(labels)
    if tuple(labels.shape) != tuple(shape):
        raise ValueError(
            "CellProfiler label shape must exactly match the selected image "
            f"domain; got {labels.shape!r} for {shape!r}."
        )
    return labels.astype(np.int32, copy=False)


@numpy(contract=FlexibleContract)
@special_inputs("mask")
def mask_image(
    image: ImagePayload,
    mask: np.ndarray | ObjectLabelValue,
    mask_source: MaskSource = MaskSource.IMAGE,
    invert_mask: bool = False,
    binary_threshold: float = 0.5,
) -> RuntimeArrayData:
    """Mask an image using CellProfiler image/object mask semantics.

    Args:
        mask: Mask image when ``mask_source`` is ``Image``, or object-label value
            when it is ``Objects``; its spatial shape must match the input image.
        binary_threshold: Image-mask pixels above this value are foreground;
            ignored when masking from object labels.
    """
    masked_plane_results = tuple(
        (
            masked_image_plane(plane.image, plane.mask, invert_mask=invert_mask)
            for plane in aligned_image_mask_planes(
                image,
                mask,
                threshold=binary_threshold,
                labels=mask_source is MaskSource.OBJECTS,
            )
        )
    )
    masked_data = restore_image_mask_planes(
        image.data, tuple((result[0] for result in masked_plane_results))
    )
    output_mask = restore_image_mask_planes(
        image.data, tuple((result[1] for result in masked_plane_results))
    )
    return replace(
        image.metadata, mask_defines_border=True
    ).payload_with(masked_data, output_mask)


def masked_image_plane(
    image: RuntimeArrayData, binary_mask: np.ndarray, *, invert_mask: bool
) -> tuple[np.ndarray, np.ndarray]:
    image_data = image.data
    if invert_mask:
        binary_mask = ~binary_mask
    bare_image = PlainImagePayload(image_data)
    projected_mask = bare_image.mask_for_data(image_data, mask=binary_mask)
    if projected_mask is None:
        raise ValueError(
            f"MaskImage mask cannot be projected into the image data domain; got mask={np.shape(binary_mask)!r}, image={np.shape(image_data)!r}."
        )
    binary_mask = np.asarray(projected_mask, dtype=bool)
    existing_mask = image.mask
    if existing_mask is not None:
        existing_projected_mask = bare_image.mask_for_data(
            image_data, mask=existing_mask,
        )
        if existing_projected_mask is not None:
            binary_mask = binary_mask & np.asarray(existing_projected_mask, dtype=bool)
    masked = image_data.copy()
    masked[~binary_mask] = 0
    return (masked, np.asarray(binary_mask, dtype=bool))


@numpy(contract=Pure2DContract)
def mask_image_with_binary(
    image: ImagePayload, invert_mask: bool = False
) -> RuntimeArrayData:
    """Return a binary mask plane, optionally inverted."""
    binary_mask = image.data > 0.5
    if invert_mask:
        binary_mask = ~binary_mask
    return image.metadata.payload_with(
        binary_mask.astype(np.float32),
        image.mask,
    )
