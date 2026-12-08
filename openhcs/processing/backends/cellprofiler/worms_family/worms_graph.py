from __future__ import annotations

from collections.abc import Sequence
from dataclasses import dataclass

import numpy as np
from scipy.ndimage import binary_dilation, binary_erosion, binary_opening, label

from openhcs.core.axes.axis_declarations import ColourAxis
from openhcs.core.measurements.measurement_sparse_columnar_rows import MeasurementSparseColumnarRows
from openhcs.core.measurements.runtime_measurements import MeasurementRowAxisField
from openhcs.core.object_labels.object_label_storage import (
    object_label_dense_array,
    object_label_sparse_ijv_rows,
)
from openhcs.core.object_labels.runtime_object_labels import ObjectLabelValue
from openhcs.core.payload.field_spec import FieldSpec
from openhcs.core.payload.payload_axes import ColourSampleAxisSpec
from openhcs.core.payload.runtime_array_values import RuntimeArrayData
from openhcs.interop.cellprofiler.worm_measurements import WormControlPointMeasurementSchema
from openhcs.processing.backends.cellprofiler.object_analysis.object_images import ColorImageModeRenderer
from openhcs.processing.backends.cellprofiler.shared.worm_geometry import calculate_cumulative_lengths
from openhcs.processing.backends.cellprofiler.shared.worm_skeleton_tables import (
    branchpoints,
    eight_connectivity,
)
from openhcs.processing.backends.cellprofiler.worms_family.worm_graph import (
    WormGraph,
    WormSegmentTrace,
    _worm_graph_from_branching_areas,
)
from openhcs.processing.backends.cellprofiler.worms_family.worm_path_selection import WormControlPointGeometry


@dataclass(frozen=True, slots=True)
class WormGraphFromBinaryRequest:
    """Inputs for CP-style worm branch-area/segment graph construction."""

    binary_image: np.ndarray
    skeleton: np.ndarray
    max_radius: float | None
    max_skel_length: float | None

    def build(self) -> WormGraph:
        branch_areas = branchpoints(self.skeleton)
        if self.max_radius is not None:
            far = binary_erosion(
                self.binary_image, structure=_cellprofiler_strel_disk(self.max_radius)
            )
            far = binary_opening(far, structure=eight_connectivity())
            far_labels, _count = label(far)
            if far_labels.size:
                far_counts = np.bincount(
                    far_labels.ravel(), weights=branch_areas.ravel().astype(float)
                )
                far[far_counts[far_labels] < 2] = False
                branch_areas |= far
        branch_areas = binary_dilation(branch_areas, structure=eight_connectivity())
        segments = self.skeleton & ~branch_areas
        if self.max_skel_length is not None and np.any(segments):
            segments, branch_areas = _insert_long_segment_breakpoints(
                segments,
                branch_areas,
                max_skel_length=max(int(self.max_skel_length), 2),
            )
        return _worm_graph_from_branching_areas(branch_areas, segments)


def _insert_long_segment_breakpoints(
    segments: np.ndarray, branch_areas: np.ndarray, *, max_skel_length: int
) -> tuple[np.ndarray, np.ndarray]:
    trace = WormSegmentTrace.from_segments(segments)
    if trace.segment_count == 0:
        return (segments, branch_areas)
    max_order = np.zeros(trace.segment_count + 1, dtype=int)
    for label_id in range(1, trace.segment_count + 1):
        label_orders = trace.order[trace.labels == label_id]
        if len(label_orders):
            max_order[label_id] = int(np.max(label_orders))
    big_segment = max_order >= max_skel_length
    segment_count_per_label = np.maximum(
        ((max_order + max_skel_length - 1) / max_skel_length).astype(int), 1
    )
    segment_length = np.maximum(
        ((max_order + 1) / segment_count_per_label).astype(int), 1
    )
    new_breakpoints = (
        (trace.order % segment_length[trace.labels] == segment_length[trace.labels] - 1)
        & (trace.order != max_order[trace.labels])
        & big_segment[trace.labels]
    )
    if not np.any(new_breakpoints):
        return (segments, branch_areas)
    new_branch_areas = np.zeros(segments.shape, dtype=bool)
    new_branch_areas[trace.rows[new_breakpoints], trace.columns[new_breakpoints]] = True
    new_branch_areas = binary_dilation(new_branch_areas, structure=eight_connectivity())
    return (segments & ~new_branch_areas, branch_areas | new_branch_areas)


def _cellprofiler_strel_disk(radius: float) -> np.ndarray:
    """Return CellProfiler/centrosome's disk footprint semantics."""
    integer_radius = int(radius)
    rows, columns = np.mgrid[
        -integer_radius : integer_radius + 1, -integer_radius : integer_radius + 1
    ]
    return rows * rows + columns * columns <= radius * radius


def _offset_path_coords(
    coords: np.ndarray, *, row_offset: int, column_offset: int
) -> np.ndarray:
    if len(coords) == 0:
        return coords
    offset = np.array((row_offset, column_offset), dtype=coords.dtype)
    return coords + offset


def _longest_worm_graph_path_coords(
    binary_image: np.ndarray, skeleton: np.ndarray, *, max_length: float
) -> np.ndarray:
    graph = WormGraphFromBinaryRequest(
        binary_image=binary_image,
        skeleton=skeleton,
        max_radius=None,
        max_skel_length=None,
    ).build()
    longest_coords = np.zeros((0, 2), dtype=int)
    longest_length = 0.0
    for path in graph.paths_between_lengths(min_length=0.0, max_length=max_length):
        coords = path.to_pixel_coords(graph)
        path_length = float(calculate_cumulative_lengths(coords)[-1])
        if path_length >= longest_length:
            longest_coords = coords
            longest_length = path_length
    return longest_coords


def _overlapping_worm_outline(
    source_image: RuntimeArrayData,
    labels: ObjectLabelValue,
    colormap_name: str,
) -> RuntimeArrayData:
    """Render per-worm inner outlines without erasing sparse overlaps."""

    from skimage.segmentation import find_boundaries

    rows = object_label_sparse_ijv_rows(labels)
    row_array = rows.as_array()
    image_shape = tuple(np.asarray(source_image).shape[-2:])
    max_label = int(np.max(row_array[:, rows.label_column])) if row_array.size else 0
    resolved_colormap = (
        "viridis" if colormap_name.strip().casefold() == "default" else colormap_name
    )
    colors = ColorImageModeRenderer.palette(resolved_colormap, max_label)
    output = np.zeros((*image_shape, 3), dtype=np.float32)
    label_ids = row_array[:, rows.label_column].astype(int, copy=False)
    for label_id in np.unique(label_ids[label_ids > 0]):
        label_rows = row_array[label_ids == label_id]
        label_y = label_rows[:, rows.y_column].astype(int, copy=False)
        label_x = label_rows[:, rows.x_column].astype(int, copy=False)
        y_start = max(int(np.min(label_y)) - 1, 0)
        y_stop = min(int(np.max(label_y)) + 2, image_shape[0])
        x_start = max(int(np.min(label_x)) - 1, 0)
        x_stop = min(int(np.max(label_x)) + 2, image_shape[1])
        local_mask = np.zeros((y_stop - y_start, x_stop - x_start), dtype=bool)
        local_mask[label_y - y_start, label_x - x_start] = True
        local_outline = find_boundaries(local_mask, mode="inner")
        output[y_start:y_stop, x_start:x_stop][local_outline] = colors[label_id]
    return source_image.with_pixels(output,
        metadata=source_image.metadata.with_axis(ColourSampleAxisSpec(), -1),)


def _nonoverlapping_worm_outline(
    source_image: RuntimeArrayData,
    labels: ObjectLabelValue,
) -> RuntimeArrayData:
    """Render the binary inner outline of exclusive worm labels."""

    from skimage.segmentation import find_boundaries

    outline = find_boundaries(
        object_label_dense_array(labels, dtype=np.int32),
        mode="inner",
    )
    return source_image.with_pixels(outline,
        metadata=source_image.metadata.without_axis(ColourAxis),)


def _coerce_mean_angles(
    mean_angles: tuple[float, ...], num_control_points: int
) -> np.ndarray:
    if not mean_angles:
        return np.zeros(max(num_control_points - 1, 0), dtype=float)
    return np.asarray(mean_angles, dtype=float)


def _coerce_inverse_covariance(
    inv_angles_covariance_matrix: tuple[tuple[float, ...], ...],
    num_control_points: int,
) -> np.ndarray:
    if not inv_angles_covariance_matrix:
        return np.eye(max(num_control_points - 1, 0), dtype=float)
    return np.asarray(inv_angles_covariance_matrix, dtype=float)


def _coerce_worm_radii(
    radii_from_training: tuple[float, ...], num_control_points: int
) -> np.ndarray:
    if not radii_from_training:
        return np.ones(num_control_points, dtype=float)
    radii = np.asarray(radii_from_training, dtype=float)
    if len(radii) == num_control_points:
        return radii
    if len(radii) == 0:
        return np.ones(num_control_points, dtype=float)
    if len(radii) < num_control_points:
        return np.pad(radii, (0, num_control_points - len(radii)), mode="edge")
    return radii[:num_control_points]


def _worm_descriptor_rows(
    worm_geometries: Sequence[WormControlPointGeometry],
    *,
    num_control_points: int,
) -> MeasurementSparseColumnarRows:
    """Return CellProfiler-compatible per-object worm descriptor rows."""
    schema = WormControlPointMeasurementSchema(num_control_points=num_control_points)
    control_point_fields = tuple(
        schema.row_fields(np.zeros((num_control_points, 2), dtype=float))
    )
    return MeasurementSparseColumnarRows.from_rows(
        tuple(
            _worm_descriptor_row(
                geometry,
                object_number=object_number,
            )
            for object_number, geometry in enumerate(worm_geometries, start=1)
        ),
        fields=(
            FieldSpec(MeasurementRowAxisField.OBJECT_NUMBER.value, int),
            FieldSpec("worm_length", float),
            *(
                FieldSpec(f"worm_angle_{index}", float)
                for index in range(1, max(num_control_points - 2, 0) + 1)
            ),
            *(FieldSpec(field_name, float) for field_name in control_point_fields),
        ),
    )


def _worm_descriptor_row(
    geometry: WormControlPointGeometry,
    *,
    object_number: int,
) -> dict[str, float | int]:
    row: dict[str, float | int] = {
        "object_number": object_number,
        "worm_length": geometry.path_length,
    }
    for index, angle in enumerate(geometry.angles, start=1):
        row[f"worm_angle_{index}"] = float(angle)
    row.update(
        WormControlPointMeasurementSchema(
            num_control_points=len(geometry.control_coords)
        ).row_fields(geometry.control_coords)
    )
    return row
