"""
Converted from CellProfiler: IdentifyObjectsManually
Original: IdentifyObjectsManually.run

Note: This module in CellProfiler requires interactive user input via a GUI dialog.
OpenHCS requires an explicit interactive label payload because headless execution
cannot infer a user's manual segmentation.

For actual manual annotation, use external tools (napari, Fiji, etc.) and import
the resulting label images.
"""
from __future__ import annotations


from dataclasses import dataclass
from typing import ClassVar

import numpy as np
from arraypipe.array_artifacts.payload_kinds import (
    ImageArtifactType,
    ObjectLabelsArtifactType,
)
from arraypipe.artifacts.specs import ArtifactSpec
from arraypipe.array_callable.processing_contracts import Pure2DContract
from arraypipe.measurements.measurement_row_materialization import DataclassMeasurementColumnarRows
from arraypipe.memory.decorators import numpy
from arraypipe.object_labels.object_label_storage import object_label_dense_array
from arraypipe.object_labels.runtime_object_label_building import SourceImageObjectLabelBuildRequest
from arraypipe.object_labels.runtime_object_labels import ObjectLabelValue
from arraypipe.payload.runtime_image_values import ImagePayload
from arraypipe.callable.function_contracts import artifact_inputs

from openhcs.interop.cellprofiler.module_artifact_declarations import (
    MeasurementArtifactOutputModule,
    NonExecutableCellProfilerModule,
)
from openhcs.interop.cellprofiler.parser_models import ModuleBlock
from openhcs.interop.cellprofiler.module_object_artifact_declarations import LabelDimensionObjectArtifactOutputModule
from openhcs.interop.cellprofiler.setting_names import SettingNameFamily
from openhcs.interop.cellprofiler.settings_binder import SettingToKeywordBinding
from openhcs.processing.backends.cellprofiler.segmentation.watershed_types import WatershedStats
from skimage.measure import regionprops


@dataclass(frozen=True, slots=True)
class ManualObjectStats(WatershedStats):
    """Statistics for manually identified objects."""

    mean_centroid_x: float
    mean_centroid_y: float


@artifact_inputs(
    ArtifactSpec.input(
        "labels_input",
        ObjectLabelsArtifactType,
        parameter_name="labels_input",
    )
)
@numpy(contract=Pure2DContract)
def identify_objects_manually(
    image: ImagePayload,
    labels_input: np.ndarray | None = None,
) -> tuple[
    np.ndarray,
    DataclassMeasurementColumnarRows,
    ObjectLabelValue,
]:
    """
    Placeholder for manual object identification.

    In CellProfiler, this module displays an interactive UI where users can
    manually outline objects using mouse tools (outline, zoom, erase).

    In OpenHCS batch processing context, this function requires a pre-annotated
    label payload and fails explicitly when no interactive result is supplied.

    For actual manual annotation workflows:
    - Use napari, Fiji, or other annotation tools to create label images
    - Import the label images as a separate channel/input
    - Pass them via labels_input parameter

    Args:
        image: Input image to display for annotation, shape (H, W)
        labels_input: Optional pre-annotated label image, shape (H, W).
    Returns:
        Tuple of:
        - Original image (unchanged)
        - ManualObjectStats dataclass with object measurements
        - Label image where each object has a unique integer ID

    Note:
        This module cannot be used in batch mode in CellProfiler.
        The OpenHCS version provides a passthrough for pre-annotated labels
        or returns empty results for pipeline compatibility.
    """

    image_array = np.asarray(image)
    if image_array.ndim != 2:
        raise ValueError(
            "IdentifyObjectsManually requires one 2-D guiding image plane, got "
            f"shape {image_array.shape!r}."
        )
    h, w = image_array.shape
    if labels_input is None:
        raise NotImplementedError(
            "IdentifyObjectsManually requires an explicit interactive label payload; "
            "headless execution cannot silently synthesize empty objects."
        )
    labels = object_label_dense_array(labels_input, dtype=np.int32)
    if labels.shape != (h, w):
        raise ValueError(
            "IdentifyObjectsManually labels must match the guiding image plane; "
            f"got labels {labels.shape!r} and image {(h, w)!r}."
        )
    # Calculate object statistics
    object_ids = tuple(
        int(label_id) for label_id in np.unique(labels) if int(label_id) > 0
    )
    object_count = len(object_ids)

    if object_count > 0:
        props = regionprops(labels)
        areas = [p.area for p in props]
        centroids_y = [p.centroid[0] for p in props]
        centroids_x = [p.centroid[1] for p in props]

        mean_area = float(np.mean(areas))
        mean_centroid_x = float(np.mean(centroids_x))
        mean_centroid_y = float(np.mean(centroids_y))
    else:
        mean_area = 0.0
        mean_centroid_x = 0.0
        mean_centroid_y = 0.0

    stats = ManualObjectStats(
        slice_index=0,
        object_count=object_count,
        mean_area=mean_area,
        mean_centroid_x=mean_centroid_x,
        mean_centroid_y=mean_centroid_y,
    )

    # Return image unchanged, stats, and labels
    return (
        image,
        DataclassMeasurementColumnarRows((stats,), row_type=ManualObjectStats),
        SourceImageObjectLabelBuildRequest(
            image=image,
            labels=labels,
            declared_object_count=object_count,
            declared_object_ids=object_ids,
        ).payload(),
    )


class IdentifyObjectsManuallyModule(
    MeasurementArtifactOutputModule,
    LabelDimensionObjectArtifactOutputModule,
    NonExecutableCellProfilerModule,
):
    validated: ClassVar[bool] = False
    confidence: ClassVar[float] = 0.5
    module_name = "IdentifyObjectsManually"
    image_input_setting = SettingNameFamily("Select the input image")
    object_output_setting = SettingNameFamily("Name the objects to be identified")
    setting_bindings = (
        SettingToKeywordBinding.input(image_input_setting, ImageArtifactType),
        SettingToKeywordBinding.output(
            object_output_setting,
            ObjectLabelsArtifactType,
        ),
    )

    @classmethod
    def validate_pipeline_import(cls, module: ModuleBlock) -> None:
        """Reject headless import instead of silently omitting interaction."""

        del module
        raise ValueError(
            f"CellProfiler module {cls.require_module_name()!r} requires "
            "interactive desktop input and cannot be imported as a headless "
            "OpenHCS FunctionStep."
        )
