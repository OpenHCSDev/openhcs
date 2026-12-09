from __future__ import annotations

from dataclasses import dataclass
from enum import Enum
from typing import Annotated

import numpy as np

from openhcs.core.artifacts.kinds import ImageArtifactType
from openhcs.core.artifacts.relations import ImageMeasurementSubjectRelation
from openhcs.core.artifacts.specs import ArtifactSpec, ArtifactSpecCollection
from openhcs.core.callable.processing_contracts import Pure2DContract
from openhcs.core.measurements.measurement_row_materialization import (
    DataclassMeasurementColumnarRows,
    MeasurementProjectedColumnarRows,
)
from openhcs.core.measurements.runtime_measurements import MeasurementRowAxisField
from openhcs.core.memory.decorators import numpy
from openhcs.core.payload.runtime_array_values import RuntimeArrayData
from openhcs.core.payload.runtime_image_values import ImagePayload
from openhcs.core.steps.function_runtime import RuntimeCallableKwargs
from openhcs.interop.cellprofiler.cellprofiler_literals import CellProfilerLiteralEnumMixin
from openhcs.interop.cellprofiler.module_artifact_declarations import MeasurementArtifactOutputModule
from openhcs.interop.cellprofiler.module_measurement_features import FormattingMeasurementFeatureTemplate
from openhcs.interop.cellprofiler.runtime.field_derived_measurement_features import MeasurementFeatureRecord
from openhcs.interop.cellprofiler.runtime.measurement_record_mixins import (
    NoObjectNameMeasurementRecordMixin,
    ProducedImageMeasurementRecordMixin,
)
from openhcs.interop.cellprofiler.runtime.measurement_rows import ModuleOwnedResultMeasurementRows
from openhcs.interop.cellprofiler.setting_names import (
    SettingNameFamily,
    optional_setting_value,
)
from openhcs.interop.cellprofiler.settings_binder import (
    SettingToKeywordBinding,
    cellprofiler_enum_setting_parser,
    parse_cellprofiler_bool,
    parse_cellprofiler_float,
)


class FlipMethod(CellProfilerLiteralEnumMixin, Enum):
    NONE = "none"
    LEFT_TO_RIGHT = "left_to_right"
    TOP_TO_BOTTOM = "top_to_bottom"
    BOTH = "both"

    def apply(self, pixel_data: np.ndarray) -> np.ndarray:
        """Apply the reflection declared by this flip mode."""
        if self is FlipMethod.NONE:
            return pixel_data
        if self is FlipMethod.LEFT_TO_RIGHT:
            return np.flip(pixel_data, axis=1)
        if self is FlipMethod.TOP_TO_BOTTOM:
            return np.flip(pixel_data, axis=0)
        return np.flip(np.flip(pixel_data, axis=1), axis=0)


class AlignmentDirection(Enum):
    HORIZONTALLY = "horizontally"
    VERTICALLY = "vertically"

    def coordinate_angle(self, xdiff: int, ydiff: int) -> float:
        """Compute counterclockwise alignment angle in degrees for a vector."""
        if self is AlignmentDirection.VERTICALLY:
            return float(-np.arctan2(ydiff, xdiff) * 180.0 / np.pi)
        return float(np.arctan2(xdiff, ydiff) * 180.0 / np.pi)


class RotateMethod(CellProfilerLiteralEnumMixin, Enum):
    NONE = "none"
    ANGLE = "angle"
    COORDINATES = "coordinates"

    def angle_degrees(
        self,
        *,
        rotation_angle: float,
        first_pixel_x: int,
        first_pixel_y: int,
        second_pixel_x: int,
        second_pixel_y: int,
        alignment_direction: AlignmentDirection,
    ) -> float:
        """Resolve the counterclockwise rotation angle in degrees for this mode."""
        if self is RotateMethod.NONE:
            return 0.0
        if self is RotateMethod.ANGLE:
            return rotation_angle
        return alignment_direction.coordinate_angle(
            second_pixel_x - first_pixel_x,
            second_pixel_y - first_pixel_y,
        )


def _parse_flip_coordinate_pair(value: str) -> tuple[int, int]:
    parts = tuple(part.strip() for part in value.split(","))
    if len(parts) != 2:
        raise ValueError(
            f"FlipAndRotate coordinate setting must be x,y, got {value!r}."
        )
    return (int(float(parts[0])), int(float(parts[1])))


@dataclass(frozen=True, slots=True)
class RotationResult(MeasurementFeatureRecord):
    slice_index: Annotated[int, MeasurementRowAxisField.SLICE_INDEX]
    rotation_angle: float


@numpy(contract=Pure2DContract)
def flip_and_rotate(
    image: ImagePayload,
    flip_method: FlipMethod = FlipMethod.NONE,
    rotate_method: RotateMethod = RotateMethod.NONE,
    rotation_angle: float = 0.0,
    first_pixel_x: int = 0,
    first_pixel_y: int = 0,
    second_pixel_x: int = 0,
    second_pixel_y: int = 100,
    alignment_direction: AlignmentDirection = AlignmentDirection.HORIZONTALLY,
    crop_rotated_edges: bool = True,
) -> tuple[RuntimeArrayData, DataclassMeasurementColumnarRows]:
    """Flip and/or rotate a CellProfiler image plane.

    Args:
        flip_method: Reflection to apply before any rotation.
        rotate_method: Choose no rotation, a direct angle, or alignment from two
            pixel coordinates.
        rotation_angle: Counterclockwise rotation in degrees for angle mode.
        first_pixel_x: Horizontal coordinate of the first alignment point.
        first_pixel_y: Vertical coordinate of the first alignment point.
        second_pixel_x: Horizontal coordinate of the second alignment point.
        second_pixel_y: Vertical coordinate of the second alignment point.
        alignment_direction: Orient the line through the two alignment points
            horizontally or vertically in coordinate mode.
        crop_rotated_edges: Remove padded rotation borders by retaining the
            largest centered rectangular image region.
    """
    from scipy.ndimage import rotate as scipy_rotate

    image_data = image.data
    pixel_data = flip_method.apply(image_data.copy())
    angle = rotate_method.angle_degrees(
        rotation_angle=rotation_angle,
        first_pixel_x=first_pixel_x,
        first_pixel_y=first_pixel_y,
        second_pixel_x=second_pixel_x,
        second_pixel_y=second_pixel_y,
        alignment_direction=alignment_direction,
    )
    if angle != 0.0:
        pixel_data = scipy_rotate(pixel_data, angle, reshape=True, order=1)
        if crop_rotated_edges:
            crop_mask = (
                scipy_rotate(np.ones(image_data.shape[:2]), angle, reshape=True)
                > 0.5
            )
            half = (np.array(crop_mask.shape) // 2).astype(int)
            quartercrop = crop_mask[half[0] :, half[1] :]
            ci = np.cumsum(quartercrop, 0)
            cj = np.cumsum(quartercrop, 1)
            carea_d = ci * cj
            carea_d[quartercrop == 0] = 0
            quartercrop_u = crop_mask[
                crop_mask.shape[0] - half[0] - 1 :: -1, half[1] :
            ]
            ci = np.cumsum(quartercrop_u, 0)
            cj = np.cumsum(quartercrop_u, 1)
            carea_u = ci * cj
            carea_u[quartercrop_u == 0] = 0
            min_shape = min(carea_d.shape[0], carea_u.shape[0])
            carea = carea_d[:min_shape] + carea_u[:min_shape]
            if carea.size > 0:
                max_carea = np.max(carea)
                if max_carea > 0:
                    max_area_idx = np.argwhere(carea == max_carea)[0] + half
                    min_i = max(crop_mask.shape[0] - max_area_idx[0] - 1, 0)
                    max_i = max_area_idx[0] + 1
                    min_j = max(crop_mask.shape[1] - max_area_idx[1] - 1, 0)
                    max_j = max_area_idx[1] + 1
                    pixel_data = pixel_data[min_i:max_i, min_j:max_j]
    return (
        image.metadata
        .with_spatial_resize(pixel_data.shape[:2])
        .payload_with(pixel_data.astype(np.float32), None),
        DataclassMeasurementColumnarRows(
            (RotationResult(slice_index=0, rotation_angle=angle),),
            row_type=RotationResult,
        ),
    )


class FlipAndRotateModule(
    NoObjectNameMeasurementRecordMixin,
    ProducedImageMeasurementRecordMixin,
    MeasurementArtifactOutputModule,
):
    module_name = "FlipAndRotate"
    function_name = "flip_and_rotate"

    input_image_setting = SettingNameFamily("Select the input image")
    output_image_setting = SettingNameFamily("Name the output image")
    flip_method_setting = SettingNameFamily("Select method to flip image")
    rotate_method_setting = SettingNameFamily("Select method to rotate image")
    crop_rotated_edges_setting = SettingNameFamily("Crop away the rotated edges?")
    calculate_rotation_setting = SettingNameFamily("Calculate rotation")
    first_pixel_setting = SettingNameFamily(
        "Enter coordinates of the top or left pixel"
    )
    second_pixel_setting = SettingNameFamily(
        "Enter the coordinates of the bottom or right pixel"
    )
    alignment_direction_setting = SettingNameFamily(
        "Select how the specified points should be aligned"
    )
    rotation_angle_setting = SettingNameFamily("Enter angle of rotation")

    input_image_binding = SettingToKeywordBinding.input(
        input_image_setting,
        ImageArtifactType,
    )
    output_image_binding = SettingToKeywordBinding.output(
        output_image_setting,
        ImageArtifactType,
    )
    setting_bindings = (
        input_image_binding,
        output_image_binding,
        SettingToKeywordBinding(
            flip_method_setting,
            "flip_method",
            cellprofiler_enum_setting_parser(FlipMethod),
        ),
        SettingToKeywordBinding(
            rotate_method_setting,
            "rotate_method",
            cellprofiler_enum_setting_parser(RotateMethod),
        ),
        SettingToKeywordBinding(
            crop_rotated_edges_setting,
            "crop_rotated_edges",
            parse_cellprofiler_bool,
        ),
        SettingToKeywordBinding(
            alignment_direction_setting,
            "alignment_direction",
            cellprofiler_enum_setting_parser(AlignmentDirection),
        ),
        SettingToKeywordBinding(
            rotation_angle_setting,
            "rotation_angle",
            parse_cellprofiler_float,
        ),
    )
    ignored_settings = (calculate_rotation_setting,)

    class MeasurementFeatureTemplate(FormattingMeasurementFeatureTemplate):
        """Exact native image measurement emitted by FlipAndRotate."""

        ROTATION = ("Rotation_{output_image_name}", float)

    @dataclass(frozen=True, slots=True)
    class MeasurementRows(ModuleOwnedResultMeasurementRows):
        """Project the rotation result through its declared output image name."""

        output_image_name: str

        @classmethod
        def for_request(cls, module_type, request):
            output_names = (
                request.callable_contract.artifact_outputs.names_of_artifact_type(
                    ImageArtifactType
                )
            )
            if len(output_names) != 1:
                raise ValueError(
                    f"{module_type.__name__} requires exactly one image output, "
                    f"got {output_names!r}."
                )
            return cls(
                request.output_value,
                module_type=module_type,
                output_image_name=output_names[0],
            )

        def rows(self) -> MeasurementProjectedColumnarRows:
            source_rows = self.results
            slice_field = self.source_field_annotated_by(
                RotationResult,
                MeasurementRowAxisField.SLICE_INDEX,
            )
            angle_field = self.source_field("rotation_angle")
            feature = self.module_type.MeasurementFeatureTemplate.ROTATION
            feature_name = feature.feature_name(
                output_image_name=self.output_image_name,
            )
            return MeasurementProjectedColumnarRows(
                {
                    slice_field.name: source_rows.column_values(slice_field.name),
                    feature_name: source_rows.column_values(angle_field.name),
                },
                fields=(
                    slice_field,
                    feature.field_spec(feature_name),
                ),
            )

    @classmethod
    def bind_settings(cls, module, *, binder):
        """Bind scalar settings and expand CellProfiler coordinate pairs."""

        bound = cls._bind_declared_settings(module, binder=binder)
        coordinate_kwargs: RuntimeCallableKwargs = {}
        first_pixel = optional_setting_value(module, cls.first_pixel_setting)
        if first_pixel is not None:
            first_pixel_x, first_pixel_y = _parse_flip_coordinate_pair(first_pixel)
            coordinate_kwargs.update(
                first_pixel_x=first_pixel_x,
                first_pixel_y=first_pixel_y,
            )
        second_pixel = optional_setting_value(module, cls.second_pixel_setting)
        if second_pixel is not None:
            second_pixel_x, second_pixel_y = _parse_flip_coordinate_pair(second_pixel)
            coordinate_kwargs.update(
                second_pixel_x=second_pixel_x,
                second_pixel_y=second_pixel_y,
            )
        bound = bound.with_kwargs(coordinate_kwargs)
        bound = bound.with_consumed_settings(
            cls.first_pixel_setting,
            cls.second_pixel_setting,
        )
        return cls._finalize_bound_settings(module, binder=binder, bound=bound)

    @classmethod
    def measurement_output_relations(
        cls,
        module,
        *,
        invocation_key,
        step_context,
        artifact_inputs: ArtifactSpecCollection,
    ):
        """Declare the transformed image as the native rotation subject."""

        inherited = super().measurement_output_relations(
            module,
            invocation_key=invocation_key,
            step_context=step_context,
            artifact_inputs=artifact_inputs,
        )
        output_name = optional_setting_value(module, cls.output_image_setting)
        if output_name is None:
            return inherited
        return (
            *inherited,
            ImageMeasurementSubjectRelation(
                source=ArtifactSpec.output(output_name, ImageArtifactType).ref()
            ),
        )
