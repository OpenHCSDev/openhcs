"""CellProfiler image outputs published through the OpenHCS main flow."""

from __future__ import annotations

from abc import ABC, abstractmethod
from dataclasses import dataclass

from openhcs.core.payload.runtime_plane_projection import RuntimePlaneAxisValueProjection
from openhcs.core.steps.function_runtime import RuntimeCallableArgument
from openhcs.core.payload.runtime_array_values import array_geometry
from openhcs.core.payload.runtime_image_values import owned_runtime_value


class PlaneProjectionPresence8(ABC):
    """Presence family for plane_projection in cellprofiler_main_flow_output."""

    @abstractmethod
    def for_plane_projection_cellprofiler_main_flow_output(self, output_axis, output_image: RuntimeCallableArgument, input_image: RuntimeCallableArgument) -> RuntimeCallableArgument:
        """Apply plane_projection presence in cellprofiler_main_flow_output."""
        ...

    @classmethod
    def from_optional(cls, value: RuntimePlaneAxisValueProjection | None) -> PlaneProjectionPresence8:
        return AbsentPlaneProjectionPresence8() if value is None else HeldPlaneProjectionPresence8(value)


@dataclass(frozen=True)
class AbsentPlaneProjectionPresence8(PlaneProjectionPresence8):
    """Absent `PlaneProjectionPresence8` carrying no value."""

    def for_plane_projection_cellprofiler_main_flow_output(self, output_axis, output_image: RuntimeCallableArgument, input_image: RuntimeCallableArgument) -> RuntimeCallableArgument:
        raise ValueError('CellProfiler main-flow output declares a plane axis but the invocation supplied no plane projection.')


@dataclass(frozen=True)
class HeldPlaneProjectionPresence8(PlaneProjectionPresence8):
    """Held `PlaneProjectionPresence8` carrying its present value."""

    value: RuntimePlaneAxisValueProjection

    def for_plane_projection_cellprofiler_main_flow_output(self, output_axis, output_image: RuntimeCallableArgument, input_image: RuntimeCallableArgument) -> RuntimeCallableArgument:
        if output_axis is not self.value.axis:
            raise ValueError(f'CellProfiler main-flow output axis conflicts with the invocation projection: {output_axis.name!r} != {self.value.axis.name!r}.')
        self.value.validate_shape(array_geometry(output_image).shape, value_name='CellProfiler main-flow output')
        input_axis = input_image.metadata.plane_axis

        def _validate_leading_input(axis) -> None:
            if axis is not self.value.axis:
                raise ValueError(
                    f'CellProfiler main-flow input axis conflicts with the output projection: {axis.name!r} != {self.value.axis.name!r}.'
                )
            self.value.validate_shape(
                array_geometry(input_image).shape, value_name='CellProfiler input image'
            )

        input_axis.when_leading(_validate_leading_input)
        if output_image.metadata.has_complete_source_identity(output_image, self.value):
            return output_image
        return input_image.metadata.derive_payload(input_image, output_image, plane_projection=self.value)


def cellprofiler_main_flow_output(
    input_image: RuntimeCallableArgument,
    output_image: RuntimeCallableArgument,
    plane_projection: PlaneProjectionPresence8,
) -> RuntimeCallableArgument:
    """Preserve the declared OpenHCS plane axis on a CP output image."""
    output_image = owned_runtime_value(output_image)
    output_axis = output_image.metadata.plane_axis
    unstacked_output = output_axis.when_unstacked(lambda _axis: output_image)
    if unstacked_output is not None:
        return unstacked_output
    return plane_projection.for_plane_projection_cellprofiler_main_flow_output(output_axis, output_image, input_image)
