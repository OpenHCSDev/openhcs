from __future__ import annotations

from dataclasses import dataclass
from typing import Annotated

import numpy as np
from arraypipe.array_artifacts.payload_kinds import (
    ImageArtifactType,
    ObjectLabelsArtifactType,
)
from arraypipe.array_callable.processing_contracts import Pure2DContract
from arraypipe.measurements.concatenated_columnar_rows import ConcatenatedColumnarRows
from arraypipe.measurements.measurement_row_materialization import DataclassMeasurementColumnarRows
from arraypipe.measurements.measurement_sparse_columnar_rows import MeasurementSparseColumnarRows
from arraypipe.measurements.runtime_measurements import (
    MeasurementRowAxisField,
    RuntimeMeasurementFeature,
)
from arraypipe.memory.decorators import numpy
from arraypipe.object_labels.runtime_object_label_building import SourceImageObjectLabelBuildRequest
from arraypipe.object_labels.runtime_object_labels import ObjectLabelValue
from arraypipe.util.field_spec import FieldSpec
from arraypipe.payload.runtime_image_values import ImagePayload
from arraypipe.payload.runtime_tabular_values import MeasurementObjectRowIdentity

from openhcs.interop.cellprofiler.module_artifact_declarations import MeasurementArtifactOutputModule
from openhcs.interop.cellprofiler.module_object_artifact_declarations import ObjectArtifactOutputModule
from openhcs.processing.backends.cellprofiler.shared.field_mixins import AnnotatedSliceObjectCountStatsMixin
from openhcs.interop.cellprofiler.runtime.field_derived_measurement_features import (
    FieldDerivedMeasurementFeatureModule,
    MeasurementFeatureRecord,
)
from openhcs.interop.cellprofiler.runtime.measurement_rows import ModuleOwnedResultMeasurementRows
from openhcs.interop.cellprofiler.setting_names import SettingNameFamily
from openhcs.interop.cellprofiler.settings_binder import (
    SettingToKeywordBinding,
    parse_cellprofiler_bool,
    parse_cellprofiler_float,
    parse_cellprofiler_int,
)
from scipy.ndimage import binary_erosion
from scipy.ndimage import binary_fill_holes


@dataclass(frozen=True, slots=True)
class DeadWormStats(AnnotatedSliceObjectCountStatsMixin, MeasurementFeatureRecord):
    """IdentifyDeadWorms summary carrier retained for runtime diagnostics."""

    mean_center_x: float
    mean_center_y: float
    mean_angle: float


@dataclass(frozen=True, slots=True)
class DeadWormAngleMeasurement(MeasurementFeatureRecord):
    """IdentifyDeadWorms per-object angle measurement."""

    slice_index: Annotated[int, MeasurementRowAxisField.SLICE_INDEX]
    object_label: Annotated[int, MeasurementRowAxisField.OBJECT_LABEL]
    angle: float


def _dead_worm_diamond_footprint(
    worm_width: int, worm_length: int, angle: float
) -> np.ndarray:
    """Build a diamond-shaped dead-worm structuring element at one angle."""
    x0 = int(np.sin(angle) * worm_length / 2)
    x1 = int(np.cos(angle) * worm_width / 2)
    y2 = int(np.cos(angle) * worm_length / 2)
    y1 = int(np.sin(angle) * worm_width / 2)
    xmax = max(abs(x0), abs(x1))
    ymax = max(abs(y1), abs(y2))
    footprint = np.zeros((ymax * 2 + 1, xmax * 2 + 1), bool)
    pts_y = np.array([-y2, y1, y2, -y1]) + ymax
    pts_x = np.array([x0, x1, -x0, -x1]) + xmax
    i_pts, j_pts = _line_segment_points(
        pts_y, pts_x, np.roll(pts_y, -1), np.roll(pts_x, -1)
    )
    valid = (
        (i_pts >= 0)
        & (i_pts < footprint.shape[0])
        & (j_pts >= 0)
        & (j_pts < footprint.shape[1])
    )
    footprint[i_pts[valid], j_pts[valid]] = True
    return binary_fill_holes(footprint)


def _line_segment_points(
    y0: np.ndarray, x0: np.ndarray, y1: np.ndarray, x1: np.ndarray
) -> tuple[np.ndarray, np.ndarray]:
    """Return integer points along one or more line segments."""
    all_i: list[int] = []
    all_j: list[int] = []
    for cy, cx, ty, tx in zip(y0, x0, y1, x1):
        dy, dx = abs(ty - cy), abs(tx - cx)
        sy = 1 if cy < ty else -1
        sx = 1 if cx < tx else -1
        err = dx - dy
        while True:
            all_i.append(cy)
            all_j.append(cx)
            if cy == ty and cx == tx:
                break
            e2 = 2 * err
            if e2 > -dy:
                err -= dy
                cx += sx
            if e2 < dx:
                err += dx
                cy += sy
    return (np.array(all_i), np.array(all_j))


def _connected_component_labels(first: np.ndarray, second: np.ndarray) -> np.ndarray:
    """Return contiguous union-find component labels for an integer edge list."""
    if len(first) == 0:
        return np.zeros(0, dtype=int)
    vertex_count = int(max(np.max(first), np.max(second))) + 1
    labels = np.arange(vertex_count)

    def find(vertex: int) -> int:
        root = vertex
        while labels[root] != root:
            root = labels[root]
        while labels[vertex] != root:
            labels[vertex], vertex = root, labels[vertex]
        return int(root)

    for left, right in zip(first, second):
        first_root, second_root = find(int(left)), find(int(right))
        if first_root != second_root:
            labels[first_root] = second_root
    for index in range(vertex_count):
        labels[index] = find(index)
    label_map = {old: new for new, old in enumerate(np.unique(labels))}
    return np.array([label_map[label] for label in labels])


def _dead_worm_adjacency_edges(
    i: np.ndarray,
    j: np.ndarray,
    angle: np.ndarray,
    space_dist: float,
    angle_dist: float,
) -> tuple[np.ndarray, np.ndarray]:
    """Return spatial/angle adjacency edges for dead-worm detections."""
    if len(i) < 2:
        return (np.zeros(0, dtype=int), np.zeros(0, dtype=int))
    order = np.lexsort((angle, j, i))
    i_sorted, j_sorted, angle_sorted = i[order], j[order], angle[order]
    space_dist_sq = space_dist**2
    first: list[int] = []
    second: list[int] = []
    for idx1 in range(len(i)):
        for idx2 in range(idx1 + 1, len(i)):
            if (i_sorted[idx1] - i_sorted[idx2]) ** 2 + (
                j_sorted[idx1] - j_sorted[idx2]
            ) ** 2 > space_dist_sq:
                continue
            angle_diff = abs(angle_sorted[idx1] - angle_sorted[idx2])
            if angle_diff <= angle_dist or np.pi - angle_diff <= angle_dist:
                first.append(order[idx1])
                second.append(order[idx2])
    return (np.array(first, dtype=int), np.array(second, dtype=int))


@numpy(contract=Pure2DContract)
def identify_dead_worms(
    image: ImagePayload,
    worm_width: int = 10,
    worm_length: int = 100,
    angle_count: int = 32,
    auto_distance: bool = True,
    space_distance: float = 5.0,
    angular_distance: float = 30.0,
) -> tuple[np.ndarray, ConcatenatedColumnarRows, ObjectLabelValue]:
    """Identify straight dead worms by diamond-template matches across angles.

    Args:
        worm_width: Expected worm width in pixels for the diamond template.
        worm_length: Expected worm length in pixels for the diamond template.
        angle_count: Number of evenly spaced orientations tested over 180 degrees.
        auto_distance: Derive spatial and angular clustering distances from worm
            dimensions when enabled.
        space_distance: Maximum center separation in pixels when automatic spacing
            is disabled.
        angular_distance: Maximum orientation difference in degrees when automatic
            spacing is disabled.
    """

    mask = image > 0
    i_coords: list[np.ndarray] = []
    j_coords: list[np.ndarray] = []
    a_coords: list[np.ndarray] = []
    ig, jg = np.mgrid[0 : mask.shape[0], 0 : mask.shape[1]]
    for angle_index in range(angle_count):
        angle = float(angle_index) * np.pi / float(angle_count)
        footprint = _dead_worm_diamond_footprint(worm_width, worm_length, angle)
        erosion = binary_erosion(mask, footprint)
        point_count = np.sum(erosion)
        if point_count <= 0:
            continue
        i_coords.append(ig[erosion])
        j_coords.append(jg[erosion])
        a_coords.append(np.ones(point_count) * angle)
    labels = np.zeros(mask.shape, dtype=np.int32)
    if not i_coords:
        label_count = 0
        center_x = center_y = angles = np.array([])
    else:
        i = np.concatenate(i_coords)
        j = np.concatenate(j_coords)
        a = np.concatenate(a_coords)
        if auto_distance:
            space_dist = float(worm_width)
            angle_dist = np.arctan2(worm_width, worm_length) + np.pi / angle_count
        else:
            space_dist = space_distance
            angle_dist = angular_distance * np.pi / 180.0
        first, second = _dead_worm_adjacency_edges(i, j, a, space_dist, angle_dist)
        if len(first) > 0:
            ij_labels = _connected_component_labels(first, second) + 1
            label_count = int(np.max(ij_labels))
            label_indexes = np.arange(1, label_count + 1)
            center_x = np.array([np.mean(j[ij_labels == label]) for label in label_indexes])
            center_y = np.array([np.mean(i[ij_labels == label]) for label in label_indexes])
            angles = np.array([np.mean(a[ij_labels == label]) for label in label_indexes])
            labels[i, j] = ij_labels
        else:
            label_count = len(i)
            labels[i, j] = np.arange(1, label_count + 1)
            center_x = j.astype(float)
            center_y = i.astype(float)
            angles = a
    stats = DeadWormStats(
        slice_index=0,
        object_count=label_count,
        mean_center_x=float(np.mean(center_x)) if len(center_x) > 0 else 0.0,
        mean_center_y=float(np.mean(center_y)) if len(center_y) > 0 else 0.0,
        mean_angle=float(np.mean(angles) * 180 / np.pi) if len(angles) > 0 else 0.0,
    )
    angle_measurements = tuple(
        DeadWormAngleMeasurement(
            slice_index=0,
            object_label=object_label,
            angle=float(angle * 180 / np.pi),
        )
        for object_label, angle in enumerate(angles, start=1)
    )
    return (
        image,
        ConcatenatedColumnarRows(
            (
                DataclassMeasurementColumnarRows(
                    (stats,),
                    row_type=DeadWormStats,
                ),
                DataclassMeasurementColumnarRows(
                    angle_measurements,
                    row_type=DeadWormAngleMeasurement,
                ),
            )
        ),
        SourceImageObjectLabelBuildRequest(
            image=image,
            labels=labels,
            declared_object_count=label_count,
            declared_object_ids=tuple(range(1, label_count + 1)) if label_count else None,
        ).payload(),
    )


class IdentifyDeadWormsModule(
    FieldDerivedMeasurementFeatureModule,
    MeasurementArtifactOutputModule,
    ObjectArtifactOutputModule,
):
    module_name = "IdentifyDeadWorms"
    function_name = "identify_dead_worms"
    measurement_feature_family = "Worm"
    measurement_category_prefixes = (("worm",),)

    class MeasurementFeature(RuntimeMeasurementFeature):
        """Exact IdentifyDeadWorms feature vocabulary beyond core object rows."""

        ANGLE = "Angle"

    @dataclass(frozen=True, slots=True)
    class MeasurementRows(ModuleOwnedResultMeasurementRows):
        """Project owned angle records to exact CellProfiler worm features."""

        object_name: str

        @classmethod
        def for_request(cls, module_type, request):
            object_outputs = (
                request.callable_contract.artifact_outputs.of_artifact_type(
                    ObjectLabelsArtifactType
                )
            )
            if len(object_outputs) != 1:
                raise ValueError(
                    "IdentifyDeadWorms measurement projection requires exactly one "
                    f"object output, got {[spec.name for spec in object_outputs]!r}."
                )
            return cls(
                request.output_value,
                module_type=module_type,
                object_name=object_outputs[0].name,
            )

        def rows(self) -> MeasurementSparseColumnarRows:
            source_rows = self.results
            if not isinstance(source_rows, ConcatenatedColumnarRows):
                raise TypeError(
                    "IdentifyDeadWorms measurement projection requires "
                    "ConcatenatedColumnarRows, got "
                    f"{type(source_rows).__name__}."
                )
            angle_batches = tuple(
                batch
                for batch in source_rows.row_batches
                if isinstance(batch, DataclassMeasurementColumnarRows)
                and batch.row_type is DeadWormAngleMeasurement
            )
            if len(angle_batches) != 1:
                raise TypeError(
                    "IdentifyDeadWorms measurement projection requires exactly one "
                    f"{DeadWormAngleMeasurement.__name__} batch, got "
                    f"{angle_batches!r}."
                )
            projected_rows = self.module_type.measurement_feature_rows_from_records(
                tuple(angle_batches[0].rows)
            )
            object_name_field = MeasurementRowAxisField.OBJECT_NAME.value
            for row in projected_rows:
                row[object_name_field] = self.object_name
            return MeasurementSparseColumnarRows.from_rows(
                projected_rows,
                fields=(
                    FieldSpec(object_name_field, str),
                    *self.module_type.measurement_feature_row_fields(
                        DeadWormAngleMeasurement
                    ),
                ),
                object_row_identity=MeasurementObjectRowIdentity.LABEL_ID,
            )

    input_image_setting = SettingNameFamily("Select the input image")
    output_objects_setting = SettingNameFamily(
        "Name the dead worm objects to be identified"
    )
    setting_bindings = (
        SettingToKeywordBinding.input(input_image_setting, ImageArtifactType),
        SettingToKeywordBinding.output(
            output_objects_setting,
            ObjectLabelsArtifactType,
        ),
        SettingToKeywordBinding(
            "Worm width",
            "worm_width",
            parse_cellprofiler_int,
        ),
        SettingToKeywordBinding(
            "Worm length",
            "worm_length",
            parse_cellprofiler_int,
        ),
        SettingToKeywordBinding(
            "Number of angles",
            "angle_count",
            parse_cellprofiler_int,
        ),
        SettingToKeywordBinding(
            "Automatically calculate distance parameters?",
            "auto_distance",
            parse_cellprofiler_bool,
        ),
        SettingToKeywordBinding(
            "Spatial distance",
            "space_distance",
            parse_cellprofiler_float,
        ),
        SettingToKeywordBinding(
            "Angular distance",
            "angular_distance",
            parse_cellprofiler_float,
        ),
    )
