"""CellProfiler image outputs published through the OpenHCS main flow."""

from __future__ import annotations

from openhcs.core.payload.runtime_plane_projection import RuntimePlaneAxisValueProjection
from openhcs.core.steps.function_runtime import RuntimeCallableArgument
from openhcs.core.payload.runtime_array_values import array_geometry
from openhcs.core.payload.runtime_image_values import owned_runtime_value


def cellprofiler_main_flow_output(
    input_image: RuntimeCallableArgument,
    output_image: RuntimeCallableArgument,
    plane_projection: RuntimePlaneAxisValueProjection | None = None,
) -> RuntimeCallableArgument:
    """Preserve the declared OpenHCS plane axis on a CP output image."""
    output_image = owned_runtime_value(output_image)
    return output_image.metadata.plane_axis.project_cellprofiler_main_flow_output(
        output_image,
        input_image,
        output_shape=array_geometry(output_image).shape,
        input_shape=array_geometry(input_image).shape,
        plane_projection=plane_projection,
    )
