"""Per-slice skeletonization with tabular measurements and ROI output."""

from dataclasses import dataclass
from typing import Optional

import numpy as np
from arraypipe.array_artifacts.payload_kinds import (
    MeasurementsArtifactType,
    ObjectLabelsArtifactType,
)
from arraypipe.array_artifacts.payload_relations import ArtifactMeasurementSubjectRelation
from arraypipe.artifacts.specs import ArtifactSpec
from arraypipe.materialization.contracts import MaterializationSpec
from arraypipe.materialization.options import CsvOptions
from arraypipe.measurements.measurement_row_materialization import DataclassMeasurementColumnarRows
from arraypipe.memory import numpy
from arraypipe.callable.function_contracts import artifact_outputs
from skimage.filters import threshold_otsu
from skimage.measure import label
from skimage.morphology import remove_small_objects, skeletonize

from openhcs.domains.microscopy.roi.options import ROIOptions


@dataclass(frozen=True)
class SkeletonizationResult:
    """Canonical per-slice measurements for skeleton analysis."""

    slice_index: int
    skeleton_count: int
    skeleton_length_pixels: int
    foreground_area_pixels: int
    threshold: float


@numpy
@artifact_outputs(
    ArtifactSpec(
        name="skeleton_measurements",
        artifact_type=MeasurementsArtifactType,
        materialization=MaterializationSpec(CsvOptions(filename_suffix="_details.csv")),
        relations=(ArtifactMeasurementSubjectRelation(),),
    ),
    ArtifactSpec(
        name="skeleton_rois",
        artifact_type=ObjectLabelsArtifactType,
        materialization=MaterializationSpec(ROIOptions(min_area=1)),
    ),
)
def skeletonize_and_save(
    image,
    threshold: Optional[float] = None,
    min_component_size: int = 1,
    threshold_multiplier: float = 1.0,
) -> tuple[np.ndarray, DataclassMeasurementColumnarRows, np.ndarray]:
    """Skeletonize each image plane and emit CSV measurements and labeled ROIs.

    Each plane along the first axis is thresholded independently. When
    ``threshold`` is ``None``, Otsu's method is used for that plane and falls
    back to its mean intensity if Otsu cannot determine a threshold. The resolved
    threshold is multiplied by ``threshold_multiplier`` before segmentation;
    the measurement records this actual applied threshold. Connected
    skeleton components smaller than ``min_component_size`` pixels are removed.

    The ``skeleton_measurements`` special output is materialized as CSV and is
    automatically eligible for OpenHCS plate-level MetaXpress-style analysis
    consolidation. The ``skeleton_rois`` output is materialized as labeled ROI
    masks using the standard ROI writer.

    Args:
        image: A 3D array with shape ``(Z, Y, X)`` or ``(C, Y, X)``. The first
            axis is treated as independent image planes. The original object is
            returned unchanged as the primary output.
        threshold: Optional global intensity threshold applied to every plane.
            When omitted, a threshold is calculated independently per plane.
        min_component_size: Minimum connected skeleton length, in pixels, to
            retain. Must be at least ``1``.
        threshold_multiplier: Finite positive factor applied to the resolved
            threshold of every plane, including an explicit ``threshold``.
            The default ``1.0`` preserves the original threshold; ``0.5`` uses
            half of each plane's threshold without specifying per-plane values.

    Returns:
        A tuple containing the unchanged input image, typed per-plane measurement
        rows, and one sequentially labeled ``int32`` skeleton mask per
        input plane.

    Raises:
        ValueError: If ``image`` is not three-dimensional, has empty spatial
            dimensions, ``min_component_size`` is less than ``1``, or
            ``threshold_multiplier`` is not finite and positive.
    """

    image_array = np.asarray(image)
    if image_array.ndim != 3:
        raise ValueError(
            "skeletonize_and_save expects a 3D array with shape (Z, Y, X) or (C, Y, X)"
        )
    if image_array.shape[1] == 0 or image_array.shape[2] == 0:
        raise ValueError("skeletonize_and_save requires non-empty image planes")
    if min_component_size < 1:
        raise ValueError("min_component_size must be at least 1")
    if not np.isfinite(threshold_multiplier) or threshold_multiplier <= 0:
        raise ValueError("threshold_multiplier must be finite and positive")

    results: list[SkeletonizationResult] = []
    masks: list[np.ndarray] = []

    for slice_index, slice_2d in enumerate(image_array):
        if threshold is None:
            try:
                slice_threshold = float(threshold_otsu(slice_2d))
            except (TypeError, ValueError):
                slice_threshold = float(np.mean(slice_2d))
        else:
            slice_threshold = float(threshold)

        slice_threshold *= threshold_multiplier
        binary = slice_2d > slice_threshold
        skeleton = skeletonize(binary)
        if min_component_size > 1:
            skeleton = remove_small_objects(
                skeleton.astype(bool, copy=False),
                min_size=min_component_size,
            )

        labeled_skeleton = label(skeleton).astype(np.int32, copy=False)
        result = SkeletonizationResult(
            slice_index=slice_index,
            skeleton_count=int(labeled_skeleton.max()),
            skeleton_length_pixels=int(np.count_nonzero(labeled_skeleton)),
            foreground_area_pixels=int(np.count_nonzero(binary)),
            threshold=slice_threshold,
        )
        results.append(result)
        masks.append(labeled_skeleton)

    return (
        image,
        DataclassMeasurementColumnarRows(
            tuple(results),
            row_type=SkeletonizationResult,
        ),
        np.stack(masks),
    )
