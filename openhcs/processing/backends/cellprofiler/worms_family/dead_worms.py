from __future__ import annotations

from dataclasses import dataclass
from typing import Annotated

import numpy as np

from openhcs.core.artifacts.kinds import ImageArtifactType, ObjectLabelsArtifactType
from openhcs.core.callable.processing_contracts import Pure2DContract
from openhcs.core.measurements.concatenated_columnar_rows import ConcatenatedColumnarRows
from openhcs.core.measurements.measurement_row_materialization import DataclassMeasurementColumnarRows
from openhcs.core.measurements.measurement_sparse_columnar_rows import MeasurementSparseColumnarRows
from openhcs.core.measurements.runtime_measurements import (
    MeasurementRowAxisField,
    RuntimeMeasurementFeature,
)
from openhcs.core.memory.decorators import numpy
from openhcs.core.object_labels.runtime_object_label_building import SourceImageObjectLabelBuildRequest
from openhcs.core.object_labels.runtime_object_labels import ObjectLabelValue
from openhcs.core.payload.field_spec import FieldSpec
from openhcs.core.payload.runtime_image_values import ImagePayload
from openhcs.core.payload.runtime_tabular_values import MeasurementObjectRowIdentity
from openhcs.interop.cellprofiler.module_artifact_declarations import MeasurementArtifactOutputModule
from openhcs.interop.cellprofiler.module_declarations import CellProfilerModule
from openhcs.interop.cellprofiler.module_object_artifact_declarations import ObjectArtifactOutputModule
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


@dataclass(frozen=True, slots=True)
class DeadWormStats(MeasurementFeatureRecord):
    """IdentifyDeadWorms summary carrier retained for runtime diagnostics."""

    slice_index: Annotated[int, MeasurementRowAxisField.SLICE_INDEX]
    object_count: int
    mean_center_x: float
    mean_center_y: float
    mean_angle: float


@dataclass(frozen=True, slots=True)
class DeadWormAngleMeasurement(MeasurementFeatureRecord):
    """IdentifyDeadWorms per-object angle measurement."""

    slice_index: Annotated[int, MeasurementRowAxisField.SLICE_INDEX]
    object_label: Annotated[int, MeasurementRowAxisField.OBJECT_LABEL]
    angle: float


@dataclass(frozen=True, slots=True)
class DeadWormDiamondTemplate:
    """Diamond-shaped dead-worm structuring element at one angle."""

    worm_width: int
    worm_length: int
    angle: float

    def footprint(self) -> np.ndarray:
        from scipy.ndimage import binary_fill_holes

        x0 = int(np.sin(self.angle) * self.worm_length / 2)
        x1 = int(np.cos(self.angle) * self.worm_width / 2)
        x2 = -x0
        x3 = -x1
        y2 = int(np.cos(self.angle) * self.worm_length / 2)
        y1 = int(np.sin(self.angle) * self.worm_width / 2)
        y0 = -y2
        y3 = -y1
        xmax = np.max(np.abs([x0, x1, x2, x3]))
        ymax = np.max(np.abs([y0, y1, y2, y3]))
        footprint = np.zeros((ymax * 2 + 1, xmax * 2 + 1), bool)
        pts_y0 = np.array([y0, y1, y2, y3]) + ymax
        pts_x0 = np.array([x0, x1, x2, x3]) + xmax
        pts_y1 = np.array([y1, y2, y3, y0]) + ymax
        pts_x1 = np.array([x1, x2, x3, x0]) + xmax
        i_pts, j_pts = LineSegments.from_endpoints(
            pts_y0, pts_x0, pts_y1, pts_x1
        ).points()
        valid = (
            (i_pts >= 0)
            & (i_pts < footprint.shape[0])
            & (j_pts >= 0)
            & (j_pts < footprint.shape[1])
        )
        footprint[i_pts[valid], j_pts[valid]] = True
        return binary_fill_holes(footprint)


@dataclass(frozen=True, slots=True)
class LineSegments:
    """Integer points along one or more line segments."""

    y0: np.ndarray
    x0: np.ndarray
    y1: np.ndarray
    x1: np.ndarray

    @classmethod
    def from_endpoints(
        cls, y0: np.ndarray, x0: np.ndarray, y1: np.ndarray, x1: np.ndarray
    ) -> LineSegments:
        return cls(y0=y0, x0=x0, y1=y1, x1=x1)

    def points(self) -> tuple[np.ndarray, np.ndarray]:
        all_i: list[int] = []
        all_j: list[int] = []
        for index in range(len(self.y0)):
            dy = abs(self.y1[index] - self.y0[index])
            dx = abs(self.x1[index] - self.x0[index])
            sy = 1 if self.y0[index] < self.y1[index] else -1
            sx = 1 if self.x0[index] < self.x1[index] else -1
            err = dx - dy
            cy = self.y0[index]
            cx = self.x0[index]
            while True:
                all_i.append(cy)
                all_j.append(cx)
                if cy == self.y1[index] and cx == self.x1[index]:
                    break
                e2 = 2 * err
                if e2 > -dy:
                    err -= dy
                    cx += sx
                if e2 < dx:
                    err += dx
                    cy += sy
        return (np.array(all_i), np.array(all_j))


@dataclass(frozen=True, slots=True)
class ConnectedComponentEdges:
    """Union-find connected components for an integer edge list."""

    first: np.ndarray
    second: np.ndarray

    def labels(self) -> np.ndarray:
        if len(self.first) == 0:
            return np.zeros(0, dtype=int)
        vertex_count = max(np.max(self.first), np.max(self.second)) + 1
        labels = np.arange(vertex_count)

        def find(vertex: int) -> int:
            root = vertex
            while labels[root] != root:
                root = labels[root]
            while labels[vertex] != root:
                next_vertex = labels[vertex]
                labels[vertex] = root
                vertex = next_vertex
            return int(root)

        def union(first: int, second: int) -> None:
            first_root = find(first)
            second_root = find(second)
            if first_root != second_root:
                labels[first_root] = second_root

        for first, second in zip(self.first, self.second):
            union(int(first), int(second))
        for index in range(vertex_count):
            labels[index] = find(index)
        unique_labels = np.unique(labels)
        label_map = {old: new for new, old in enumerate(unique_labels)}
        return np.array([label_map[label] for label in labels])


@dataclass(frozen=True, slots=True)
class DeadWormAdjacencyPolicy:
    """CP dead-worm hit grouping policy in spatial/angle space."""

    i: np.ndarray
    j: np.ndarray
    angle: np.ndarray
    space_dist: float
    angle_dist: float

    def edges(self) -> tuple[np.ndarray, np.ndarray]:
        if len(self.i) < 2:
            return (np.zeros(0, dtype=int), np.zeros(0, dtype=int))
        order = np.lexsort((self.angle, self.j, self.i))
        i_sorted = self.i[order]
        j_sorted = self.j[order]
        angle_sorted = self.angle[order]
        first: list[int] = []
        second: list[int] = []
        for idx1 in range(len(self.i)):
            for idx2 in range(idx1 + 1, len(self.i)):
                spatial_dist_sq = (i_sorted[idx1] - i_sorted[idx2]) ** 2 + (
                    j_sorted[idx1] - j_sorted[idx2]
                ) ** 2
                if spatial_dist_sq > self.space_dist**2:
                    continue
                angle_diff = abs(angle_sorted[idx1] - angle_sorted[idx2])
                if (
                    angle_diff <= self.angle_dist
                    or np.pi - angle_diff <= self.angle_dist
                ):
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
    from scipy.ndimage import binary_erosion

    mask = image > 0
    i_coords: list[np.ndarray] = []
    j_coords: list[np.ndarray] = []
    a_coords: list[np.ndarray] = []
    ig, jg = np.mgrid[0 : mask.shape[0], 0 : mask.shape[1]]
    for angle_index in range(angle_count):
        angle = float(angle_index) * np.pi / float(angle_count)
        footprint = DeadWormDiamondTemplate(
            worm_width=worm_width, worm_length=worm_length, angle=angle
        ).footprint()
        erosion = binary_erosion(mask, footprint)
        point_count = np.sum(erosion)
        if point_count <= 0:
            continue
        i_coords.append(ig[erosion])
        j_coords.append(jg[erosion])
        a_coords.append(np.ones(point_count) * angle)
    if not i_coords:
        labels = np.zeros(mask.shape, dtype=np.int32)
        return (
            image,
            ConcatenatedColumnarRows(
                (
                    DataclassMeasurementColumnarRows(
                        (DeadWormStats(0, 0, 0.0, 0.0, 0.0),),
                        row_type=DeadWormStats,
                    ),
                    DataclassMeasurementColumnarRows(
                        (),
                        row_type=DeadWormAngleMeasurement,
                    ),
                )
            ),
            SourceImageObjectLabelBuildRequest(
                image=image,
                labels=labels,
                declared_object_count=0,
            ).payload(),
        )
    i = np.concatenate(i_coords)
    j = np.concatenate(j_coords)
    a = np.concatenate(a_coords)
    if auto_distance:
        space_dist = float(worm_width)
        angle_dist = np.arctan2(worm_width, worm_length) + np.pi / angle_count
    else:
        space_dist = space_distance
        angle_dist = angular_distance * np.pi / 180.0
    first, second = DeadWormAdjacencyPolicy(
        i=i, j=j, angle=a, space_dist=space_dist, angle_dist=angle_dist
    ).edges()
    if len(first) > 0:
        ij_labels = ConnectedComponentEdges(first, second).labels() + 1
        label_count = int(np.max(ij_labels))
        label_indexes = np.arange(1, label_count + 1)
        center_x = np.array([np.mean(j[ij_labels == label]) for label in label_indexes])
        center_y = np.array([np.mean(i[ij_labels == label]) for label in label_indexes])
        angles = np.array([np.mean(a[ij_labels == label]) for label in label_indexes])
        labels = np.zeros(mask.shape, dtype=np.int32)
        labels[i, j] = ij_labels
    else:
        label_count = len(i)
        labels = np.zeros(mask.shape, dtype=np.int32)
        if label_count > 0:
            labels[i, j] = np.arange(1, label_count + 1)
            center_x = j.astype(float)
            center_y = i.astype(float)
            angles = a
        else:
            center_x = np.array([])
            center_y = np.array([])
            angles = np.array([])
    stats = DeadWormStats(
        slice_index=0,
        object_count=int(label_count),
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
            declared_object_count=int(label_count),
            declared_object_ids=tuple(range(1, int(label_count) + 1)),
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
