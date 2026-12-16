from __future__ import annotations

from typing import ClassVar

import numpy as np
from arraybridge.types import MemoryType
from arraypipe.util.numba_runtime import NUMBA_FLOAT_DTYPES
from metaclass_registry import AutoRegisterMeta
import skimage.measure
from skimage.measure._regionprops_utils import EULER_COEFS3D_26
from skimage.morphology import convex_hull_image

from openhcs.processing.backends.analysis.region_properties import DenseLabelRegionProperties
from openhcs.processing.backends.cellprofiler.measurements.shape_module import ShapeMeasurementFeatureSchema
from openhcs.processing.backends.cellprofiler.measurements.zernike import shape_zernike_moments
from openhcs.processing.backends.cellprofiler.morphology_family.morphology_types import MorphologyBackendStrategy
from openhcs.processing.backends.cellprofiler.shared._backend import (
    DEFAULT_CELLPROFILER_BACKEND_SELECTION,
    BackendProviderInput,
    CellProfilerBackendStrategyMixin,
    NumbaNumpyDefaultBackend,
)
from openhcs.processing.backends.cellprofiler.shared.label_hull_geometry import feret_diameters_from_labels
from openhcs.processing.backends.cellprofiler.shared.numpy124_sorting import _numpy124_aquicksort_indices

import scipy.ndimage
from arraypipe.util.numba_runtime import njit
from openhcs.processing.backends.analysis.region_properties import LabelRegionPropertiesBackendStrategy
from openhcs.processing.backends.cellprofiler.shared.distance_propagation_numba import _edt_1d_numba
from openhcs.processing.backends.cellprofiler.shared.numpy124_sorting import _numpy124_ordered_label_maximum_indices

@njit(cache=True)
def _label_bounds_counts_3d_numba(
    labels: np.ndarray, label_ids: np.ndarray
) -> tuple[np.ndarray, np.ndarray]:
    """First cohort pass captures bounds for stable local moment coordinates."""
    nz, ny, nx = labels.shape
    counts = np.zeros(label_ids.size, dtype=np.int64)
    bounds = np.zeros((label_ids.size, 6), dtype=np.int64)
    bounds[:, 0] = nz
    bounds[:, 1] = ny
    bounds[:, 2] = nx
    for z in range(nz):
        for y in range(ny):
            for x in range(nx):
                label = labels[z, y, x]
                if label <= 0:
                    continue
                index = np.searchsorted(label_ids, label)
                counts[index] += 1
                bounds[index, 0] = min(bounds[index, 0], z)
                bounds[index, 1] = min(bounds[index, 1], y)
                bounds[index, 2] = min(bounds[index, 2], x)
                bounds[index, 3] = max(bounds[index, 3], z + 1)
                bounds[index, 4] = max(bounds[index, 4], y + 1)
                bounds[index, 5] = max(bounds[index, 5], x + 1)
    return counts, bounds

@njit(cache=True)
def _label_local_moments_surface_euler_3d_numba(
    labels: np.ndarray,
    label_ids: np.ndarray,
    bounds: np.ndarray,
    euler_coefficients: np.ndarray,
) -> tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
    """Second cohort pass collects local moments and correlated cube counts."""
    count = label_ids.size
    sums = np.zeros((count, 3), dtype=np.int64)
    products = np.zeros((count, 6), dtype=np.int64)
    surface_cases = np.zeros((count, 256), dtype=np.int64)
    euler_scaled = np.zeros(count, dtype=np.int64)
    corners = np.zeros(8, dtype=np.int32)
    nz, ny, nx = labels.shape
    for z in range(-1, nz):
        for y in range(-1, ny):
            for x in range(-1, nx):
                for corner in range(8):
                    zz = z + (corner >> 2)
                    yy = y + ((corner >> 1) & 1)
                    xx = x + (corner & 1)
                    if 0 <= zz < nz and 0 <= yy < ny and 0 <= xx < nx:
                        corners[corner] = labels[zz, yy, xx]
                    else:
                        corners[corner] = 0
                if corners[0] > 0:
                    index = np.searchsorted(label_ids, corners[0])
                    local_z = z - bounds[index, 0]
                    local_y = y - bounds[index, 1]
                    local_x = x - bounds[index, 2]
                    sums[index, 0] += local_z
                    sums[index, 1] += local_y
                    sums[index, 2] += local_x
                    products[index, 0] += local_z * local_z
                    products[index, 1] += local_y * local_y
                    products[index, 2] += local_x * local_x
                    products[index, 3] += local_z * local_y
                    products[index, 4] += local_z * local_x
                    products[index, 5] += local_y * local_x
                if (
                    corners[0]
                    == corners[1]
                    == corners[2]
                    == corners[3]
                    == corners[4]
                    == corners[5]
                    == corners[6]
                    == corners[7]
                ):
                    continue
                for corner in range(8):
                    label = corners[corner]
                    if label <= 0:
                        continue
                    seen = False
                    for previous in range(corner):
                        if corners[previous] == label:
                            seen = True
                    if seen:
                        continue
                    case = 0
                    for other in range(8):
                        if corners[other] == label:
                            case |= 1 << other
                    index = np.searchsorted(label_ids, label)
                    euler_scaled[index] += euler_coefficients[case]
                    # Euler includes an exterior zero border; marching cubes
                    # retains the original clipped domain, including open edges.
                    if 0 <= z < nz - 1 and 0 <= y < ny - 1 and 0 <= x < nx - 1:
                        surface_cases[index, case] += 1
    return sums, products, surface_cases, euler_scaled

def _form_factor_values_from_labels(
    labels: np.ndarray, label_ids: np.ndarray
) -> np.ndarray:
    label_array = np.asarray(labels, dtype=np.int32)
    label_id_array = np.asarray(label_ids, dtype=np.int32)
    if label_id_array.size == 0:
        return np.zeros(0, dtype=np.float64)
    if label_array.ndim != 2:
        raise ValueError(
            f"Form-factor values require 2-D labels, got {label_array.ndim}D."
        )
    properties = LabelRegionPropertiesBackendStrategy.for_memory_type().measure_2d(
        label_array, include_advanced=False
    )
    max_label = int(max(label_id_array.max(initial=0), properties.label.max(initial=0)))
    areas_by_label = np.zeros(max_label + 1, dtype=np.float64)
    perimeters_by_label = np.zeros(max_label + 1, dtype=np.float64)
    if properties.label.size:
        areas_by_label[properties.label.astype(np.int32, copy=False)] = properties.area
        perimeters_by_label[properties.label.astype(np.int32, copy=False)] = (
            properties.perimeter
        )
    valid = (label_id_array > 0) & (label_id_array <= max_label)
    areas = np.zeros(label_id_array.size, dtype=np.float64)
    perimeters = np.zeros(label_id_array.size, dtype=np.float64)
    areas[valid] = areas_by_label[label_id_array[valid]]
    perimeters[valid] = perimeters_by_label[label_id_array[valid]]
    with np.errstate(divide="ignore", invalid="ignore"):
        return 4.0 * np.pi * areas / perimeters**2

@njit(cache=True)
def _radius_features_from_labels_numba(
    labels: np.ndarray, label_ids: np.ndarray
) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    object_count = label_ids.size
    max_label = 0
    for i in range(object_count):
        label_id = int(label_ids[i])
        if label_id > max_label:
            max_label = label_id
    height, width = labels.shape
    min_y = np.full(max_label + 1, height, dtype=np.int64)
    min_x = np.full(max_label + 1, width, dtype=np.int64)
    max_y = np.zeros(max_label + 1, dtype=np.int64)
    max_x = np.zeros(max_label + 1, dtype=np.int64)
    counts = np.zeros(max_label + 1, dtype=np.int64)
    for y in range(height):
        for x in range(width):
            label = int(labels[y, x])
            if label <= 0 or label > max_label:
                continue
            counts[label] += 1
            if y < min_y[label]:
                min_y[label] = y
            if x < min_x[label]:
                min_x[label] = x
            if y + 1 > max_y[label]:
                max_y[label] = y + 1
            if x + 1 > max_x[label]:
                max_x[label] = x + 1
    max_radius = np.zeros(object_count, dtype=np.float64)
    mean_radius = np.zeros(object_count, dtype=np.float64)
    median_radius = np.zeros(object_count, dtype=np.float64)
    inf = 1e20
    for object_index in range(object_count):
        label = int(label_ids[object_index])
        if label <= 0 or label > max_label or counts[label] <= 0:
            continue
        crop_height = max_y[label] - min_y[label] + 2
        crop_width = max_x[label] - min_x[label] + 2
        row_distances = np.empty((crop_height, crop_width), dtype=np.float64)
        distances_sq = np.empty((crop_height, crop_width), dtype=np.float64)
        for yy in range(crop_height):
            source = np.empty(crop_width, dtype=np.float64)
            source_y = min_y[label] + yy - 1
            for xx in range(crop_width):
                source_x = min_x[label] + xx - 1
                if (
                    source_y >= 0
                    and source_y < height
                    and (source_x >= 0)
                    and (source_x < width)
                    and (labels[source_y, source_x] == label)
                ):
                    source[xx] = inf
                else:
                    source[xx] = 0.0
            row_output = np.empty(crop_width, dtype=np.float64)
            row_arg = np.empty(crop_width, dtype=np.int64)
            _edt_1d_numba(source, row_output, row_arg)
            for xx in range(crop_width):
                row_distances[yy, xx] = row_output[xx]
        for xx in range(crop_width):
            source = np.empty(crop_height, dtype=np.float64)
            for yy in range(crop_height):
                source[yy] = row_distances[yy, xx]
            column_output = np.empty(crop_height, dtype=np.float64)
            column_arg = np.empty(crop_height, dtype=np.int64)
            _edt_1d_numba(source, column_output, column_arg)
            for yy in range(crop_height):
                distances_sq[yy, xx] = column_output[yy]
        object_pixel_count = counts[label]
        values = np.empty(object_pixel_count, dtype=np.float64)
        value_index = 0
        total = 0.0
        maximum = 0.0
        for yy in range(1, crop_height - 1):
            source_y = min_y[label] + yy - 1
            for xx in range(1, crop_width - 1):
                source_x = min_x[label] + xx - 1
                if labels[source_y, source_x] != label:
                    continue
                value = np.sqrt(distances_sq[yy, xx])
                values[value_index] = value
                value_index += 1
                total += value
                if value > maximum:
                    maximum = value
        values.sort()
        middle = object_pixel_count // 2
        max_radius[object_index] = maximum
        mean_radius[object_index] = total / object_pixel_count
        if object_pixel_count % 2 == 1:
            median_radius[object_index] = values[middle]
        else:
            median_radius[object_index] = 0.5 * (values[middle - 1] + values[middle])
    return (max_radius, mean_radius, median_radius)

@njit(cache=True)
def _distance_to_label_edge_numba(labels: np.ndarray) -> np.ndarray:
    height, width = labels.shape
    max_label = 0
    for y in range(height):
        for x in range(width):
            label = int(labels[y, x])
            if label > max_label:
                max_label = label
    output = np.zeros((height, width), dtype=np.float64)
    if max_label <= 0:
        return output
    min_y = np.full(max_label + 1, height, dtype=np.int64)
    min_x = np.full(max_label + 1, width, dtype=np.int64)
    max_y = np.zeros(max_label + 1, dtype=np.int64)
    max_x = np.zeros(max_label + 1, dtype=np.int64)
    counts = np.zeros(max_label + 1, dtype=np.int64)
    for y in range(height):
        for x in range(width):
            label = int(labels[y, x])
            if label <= 0:
                continue
            counts[label] += 1
            if y < min_y[label]:
                min_y[label] = y
            if x < min_x[label]:
                min_x[label] = x
            if y + 1 > max_y[label]:
                max_y[label] = y + 1
            if x + 1 > max_x[label]:
                max_x[label] = x + 1
    inf = 1e20
    for label in range(1, max_label + 1):
        if counts[label] <= 0:
            continue
        crop_y0 = min_y[label] - 1
        if crop_y0 < 0:
            crop_y0 = 0
        crop_x0 = min_x[label] - 1
        if crop_x0 < 0:
            crop_x0 = 0
        crop_y1 = max_y[label] + 1
        if crop_y1 > height:
            crop_y1 = height
        crop_x1 = max_x[label] + 1
        if crop_x1 > width:
            crop_x1 = width
        crop_height = crop_y1 - crop_y0
        crop_width = crop_x1 - crop_x0
        has_background = False
        for yy in range(crop_height):
            source_y = crop_y0 + yy
            for xx in range(crop_width):
                source_x = crop_x0 + xx
                if labels[source_y, source_x] != label:
                    has_background = True
                    break
            if has_background:
                break
        if not has_background:
            for yy in range(crop_height):
                source_y = crop_y0 + yy
                y_distance = yy + 1
                for xx in range(crop_width):
                    source_x = crop_x0 + xx
                    output[source_y, source_x] = np.sqrt(
                        y_distance * y_distance + xx * xx
                    )
            continue
        row_distances = np.empty((crop_height, crop_width), dtype=np.float64)
        distances_sq = np.empty((crop_height, crop_width), dtype=np.float64)
        for yy in range(crop_height):
            source = np.empty(crop_width, dtype=np.float64)
            source_y = crop_y0 + yy
            for xx in range(crop_width):
                source_x = crop_x0 + xx
                if labels[source_y, source_x] == label:
                    source[xx] = inf
                else:
                    source[xx] = 0.0
            row_output = np.empty(crop_width, dtype=np.float64)
            row_arg = np.empty(crop_width, dtype=np.int64)
            _edt_1d_numba(source, row_output, row_arg)
            for xx in range(crop_width):
                row_distances[yy, xx] = row_output[xx]
        for xx in range(crop_width):
            source = np.empty(crop_height, dtype=np.float64)
            for yy in range(crop_height):
                source[yy] = row_distances[yy, xx]
            column_output = np.empty(crop_height, dtype=np.float64)
            column_arg = np.empty(crop_height, dtype=np.int64)
            _edt_1d_numba(source, column_output, column_arg)
            for yy in range(crop_height):
                distances_sq[yy, xx] = column_output[yy]
        for yy in range(crop_height):
            source_y = crop_y0 + yy
            for xx in range(crop_width):
                source_x = crop_x0 + xx
                if labels[source_y, source_x] == label:
                    output[source_y, source_x] = np.sqrt(distances_sq[yy, xx])
    return output

def _maximum_position_of_labels_scipy_select(
    image: np.ndarray,
    labels: np.ndarray,
    label_ids: np.ndarray,
    *,
    mask: np.ndarray | None = None,
) -> tuple[np.ndarray, ...]:
    """Return maximum positions using CellProfiler 4.2 labeled tie semantics."""
    image_array = np.asarray(image)
    label_array = np.asarray(labels, dtype=np.int32)
    label_id_array = np.asarray(label_ids, dtype=np.int32)
    if image_array.shape != label_array.shape:
        raise ValueError(
            f"Maximum-position image and labels must have matching shapes; got {image_array.shape!r} and {label_array.shape!r}."
        )
    if label_id_array.size == 0:
        return tuple(np.zeros(0, dtype=np.float64) for _axis in range(image_array.ndim))
    if mask is None:
        source_positions = np.arange(image_array.size, dtype=np.int64)
    else:
        mask_array = np.asarray(mask, dtype=bool)
        if mask_array.shape != image_array.shape:
            raise ValueError(
                "Maximum-position mask must match the image domain; got "
                f"{mask_array.shape!r} and {image_array.shape!r}."
            )
        source_positions = np.flatnonzero(mask_array.ravel())
    max_label = int(np.max(label_array)) if label_array.size else 0
    working_values = image_array.ravel()[source_positions]
    working_labels = label_array.ravel()[source_positions]
    order = _numpy124_ordered_label_maximum_indices(
        working_values, working_labels, label_id_array.ravel(), max_label
    )
    sorted_labels = working_labels[order]
    sorted_positions = source_positions[order]
    max_positions = np.zeros(max_label + 2, dtype=np.int64)
    valid_sorted = (sorted_labels >= 0) & (sorted_labels <= max_label)
    valid_sorted_labels = sorted_labels[valid_sorted]
    valid_sorted_positions = sorted_positions[valid_sorted]
    max_positions[valid_sorted_labels] = valid_sorted_positions
    safe_label_ids = np.zeros(label_id_array.shape, dtype=np.int64)
    present = (label_id_array >= 0) & (label_id_array <= max_label)
    safe_label_ids[present] = label_id_array[present]
    selected_positions = max_positions[safe_label_ids]
    return tuple(
        np.asarray(coordinates, dtype=np.float64)
        for coordinates in np.unravel_index(selected_positions, image_array.shape)
    )

def _color_labels_numpy(labels: np.ndarray) -> np.ndarray:
    """Return CP-compatible non-touching label color classes."""
    label_array = np.asarray(labels, dtype=np.int32)
    if label_array.size == 0:
        return np.zeros(label_array.shape, dtype=int)
    if not _has_touching_foreground_labels_numba(np.ascontiguousarray(label_array)):
        return (label_array != 0).astype(int)
    neighbor_counts, neighbor_starts, neighbor_labels = _find_label_neighbors_numpy(
        label_array
    )
    colors_by_label = np.zeros(neighbor_counts.size + 1, dtype=int)
    if neighbor_counts.size == 0:
        return colors_by_label[label_array]
    isolated_labels = neighbor_counts == 0
    if np.all(isolated_labels):
        return (label_array != 0).astype(int)
    colors_by_label[1:][isolated_labels] = 1
    connected_counts = neighbor_counts[~isolated_labels]
    connected_starts = neighbor_starts[~isolated_labels]
    connected_labels = np.flatnonzero(~isolated_labels) + 1
    sort_order = np.lexsort((-connected_counts,))
    connected_counts = connected_counts[sort_order]
    connected_starts = connected_starts[sort_order]
    connected_labels = connected_labels[sort_order]
    for index in range(connected_counts.size):
        start = int(connected_starts[index])
        end = start + int(connected_counts[index])
        neighbor_colors = np.unique(colors_by_label[neighbor_labels[start:end]])
        if neighbor_colors.size == 1 and neighbor_colors[0] == 0:
            colors_by_label[connected_labels[index]] = 1
            continue
        if neighbor_colors[0] == 0:
            neighbor_colors = neighbor_colors[1:]
        expected_colors = np.arange(1, neighbor_colors.size + 1)
        missing_color_positions = expected_colors[neighbor_colors != expected_colors]
        if missing_color_positions.size:
            colors_by_label[connected_labels[index]] = int(missing_color_positions[0])
        else:
            colors_by_label[connected_labels[index]] = int(neighbor_colors.size + 1)
    return colors_by_label[label_array]

@njit(cache=True)
def _has_touching_foreground_labels_numba(labels: np.ndarray) -> bool:
    height, width = labels.shape
    for y in range(height):
        for x in range(width):
            label = labels[y, x]
            if label <= 0:
                continue
            if x + 1 < width:
                neighbor = labels[y, x + 1]
                if neighbor > 0 and neighbor != label:
                    return True
            if y + 1 < height:
                neighbor = labels[y + 1, x]
                if neighbor > 0 and neighbor != label:
                    return True
                if x + 1 < width:
                    neighbor = labels[y + 1, x + 1]
                    if neighbor > 0 and neighbor != label:
                        return True
                if x > 0:
                    neighbor = labels[y + 1, x - 1]
                    if neighbor > 0 and neighbor != label:
                        return True
    return False

def _find_label_neighbors_numpy(
    labels: np.ndarray,
) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    """Return per-label 8-connected neighboring label lists."""
    label_array = np.asarray(labels, dtype=np.int32)
    if label_array.size == 0:
        return (np.zeros(0, dtype=int), np.zeros(0, dtype=int), np.zeros(0, dtype=int))
    max_label = int(np.max(label_array))
    padded = np.zeros(np.asarray(label_array.shape) + 2, dtype=np.int32)
    padded[1:-1, 1:-1] = label_array
    adjacent_y, adjacent_x = np.argwhere(_adjacent_label_mask_numpy(padded)).transpose()
    if adjacent_y.size == 0:
        return (
            np.zeros(max_label, dtype=int),
            np.zeros(max_label, dtype=int),
            np.zeros(0, dtype=int),
        )
    repeated_labels = np.hstack([padded[adjacent_y, adjacent_x]] * 8)
    neighbor_values = np.zeros(adjacent_y.size * 8, dtype=int)
    offset = 0
    for dy, dx in (
        (-1, -1),
        (-1, 0),
        (-1, 1),
        (0, -1),
        (0, 1),
        (1, -1),
        (1, 0),
        (1, 1),
    ):
        neighbor_values[offset : offset + adjacent_y.size] = padded[
            adjacent_y + dy, adjacent_x + dx
        ]
        offset += adjacent_y.size
    sort_order = np.lexsort((neighbor_values, repeated_labels))
    repeated_labels = repeated_labels[sort_order]
    neighbor_values = neighbor_values[sort_order]
    first_occurrence = np.ones(repeated_labels.size, dtype=bool)
    first_occurrence[1:] = (repeated_labels[1:] != repeated_labels[:-1]) | (
        neighbor_values[1:] != neighbor_values[:-1]
    )
    repeated_labels = repeated_labels[first_occurrence]
    neighbor_values = neighbor_values[first_occurrence]
    keep = (repeated_labels != neighbor_values) & (neighbor_values != 0)
    repeated_labels = repeated_labels[keep]
    neighbor_values = neighbor_values[keep]
    neighbor_counts = np.bincount(repeated_labels, minlength=max_label + 1)[1:].astype(
        int
    )
    neighbor_starts = np.cumsum(neighbor_counts)
    if neighbor_starts.size:
        neighbor_starts[1:] = neighbor_starts[:-1]
        neighbor_starts[0] = 0
    return (neighbor_counts, neighbor_starts, neighbor_values)

def _adjacent_label_mask_numpy(labels: np.ndarray) -> np.ndarray:
    """Return foreground labels touching a different 8-connected label."""

    label_array = labels.astype(np.int32, copy=False)
    high = int(label_array.max()) + 1 if label_array.size else 1
    image_with_high_background = label_array.copy()
    image_with_high_background[label_array == 0] = high
    footprint = np.ones((3, 3), dtype=bool)
    minimum_label = scipy.ndimage.minimum_filter(
        image_with_high_background, footprint=footprint, mode="constant", cval=high
    )
    maximum_label = scipy.ndimage.maximum_filter(
        label_array, footprint=footprint, mode="constant", cval=0
    )
    return (minimum_label != maximum_label) & (label_array > 0)


ShapeFeatureArrays = tuple[dict[str, np.ndarray], np.ndarray]


class ShapeMeasurementBackendStrategy(
    NumbaNumpyDefaultBackend,
    CellProfilerBackendStrategyMixin,
    metaclass=AutoRegisterMeta,
):
    """Numba-accelerated NumPy shape-measurement operations keyed by memory type/provider."""

    _unit_surface_triangles: ClassVar[np.ndarray | None] = None
    _cube_euler_coefficients: ClassVar[np.ndarray | None] = None

    def prepare_3d_shape_measurements(self) -> None:
        """Derive binary Lewiner geometry and warm both supported input layouts."""
        cls = type(self)
        if cls._unit_surface_triangles is None:
            triangles = []
            euler_coefficients = np.empty(256, dtype=np.int64)
            for case in range(256):
                cube = np.asarray([case >> corner & 1 for corner in range(8)], dtype=np.float32).reshape((2, 2, 2))
                if case in (0, 255):
                    triangles.append(np.empty((0, 3, 3), dtype=np.float32))
                else:
                    vertices, faces, _normals, _values = skimage.measure.marching_cubes(cube, method='lewiner', level=0)
                    triangles.append(vertices[faces])
                euler_case = sum((int(value) << corner for corner, value in enumerate(cube[::-1, ::-1, ::-1].transpose((0, 2, 1)).ravel())))
                euler_coefficients[case] = EULER_COEFS3D_26[euler_case]
            geometry = np.zeros((len(triangles), max(map(len, triangles)), 3, 3), dtype=np.float32)
            for case, values in enumerate(triangles):
                geometry[case, :len(values)] = values
            geometry.setflags(write=False)
            euler_coefficients.setflags(write=False)
            cls._cube_euler_coefficients = euler_coefficients
            cls._unit_surface_triangles = geometry

        labels = np.zeros((3, 3, 3), dtype=np.int32)
        labels[1, 1, 1] = 1
        for writable in (True, False):
            labels.setflags(write=writable)
            self.feature_arrays_3d(
                labels, calculate_advanced=False, spacing=(1.0, 1.0, 1.0)
            )

    def prepare_backend(self) -> None:
        labels = np.array([[0, 1, 1], [0, 1, 0], [2, 2, 0]], dtype=np.int32)
        image = np.arange(9, dtype=np.float64).reshape((3, 3))
        label_ids = np.array([1, 2], dtype=np.int32)
        self.form_factor_values(labels, label_ids)
        self.radius_features_from_labels(labels, label_ids)
        self.feret_diameters(labels, label_ids)
        self.distance_to_edge(labels)
        for dtype in NUMBA_FLOAT_DTYPES:
            ordering_image = image.astype(dtype)
            _numpy124_aquicksort_indices(ordering_image.ravel())
            self.maximum_position_of_labels(ordering_image, labels, label_ids)
            immutable_ids = label_ids.view()
            immutable_ids.setflags(write=False)
            self.maximum_position_of_labels(ordering_image, labels, immutable_ids)
        self.color_labels(labels)
        self.prepare_3d_shape_measurements()

    def form_factor_values(
        self, labels: np.ndarray, label_ids: np.ndarray
    ) -> np.ndarray:
        """Return CP-compatible AreaShape_FormFactor values."""
        return _form_factor_values_from_labels(
            np.asarray(labels, dtype=np.int32), np.asarray(label_ids, dtype=np.int32)
        )

    def radius_features_from_labels(
        self, labels: np.ndarray, label_ids: np.ndarray
    ) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
        """Return maximum, mean, and median object radii from dense labels."""
        return _radius_features_from_labels_numba(
            np.asarray(labels, dtype=np.int32), np.asarray(label_ids, dtype=np.int32)
        )

    def feret_diameters(
        self, labels: np.ndarray, label_ids: np.ndarray
    ) -> tuple[np.ndarray, np.ndarray]:
        """Return minimum and maximum Feret diameters."""
        return feret_diameters_from_labels(labels, label_ids)

    def distance_to_edge(self, labels: np.ndarray) -> np.ndarray:
        """Return per-pixel distance-to-edge for labeled objects."""
        label_array = np.asarray(labels, dtype=np.int32)
        if label_array.ndim != 2:
            if label_array.ndim < 2:
                raise ValueError("Distance-to-edge requires at least two dimensions.")
            distances = np.empty(label_array.shape, dtype=np.float64)
            plane_count = int(np.prod(label_array.shape[:-2], dtype=np.int64))
            source_planes = label_array.reshape((plane_count, *label_array.shape[-2:]))
            target_planes = distances.reshape((plane_count, *label_array.shape[-2:]))
            for plane_index in range(plane_count):
                target_planes[plane_index] = self.distance_to_edge(
                    source_planes[plane_index]
                )
            return distances
        return _distance_to_label_edge_numba(np.ascontiguousarray(label_array))

    def maximum_position_of_labels(
        self,
        image: np.ndarray,
        labels: np.ndarray,
        label_ids: np.ndarray,
        *,
        mask: np.ndarray | None = None,
    ) -> tuple[np.ndarray, ...]:
        """Return maximum-value positions for each label."""
        return _maximum_position_of_labels_scipy_select(
            np.asarray(image),
            np.asarray(labels, dtype=np.int32),
            np.asarray(label_ids, dtype=np.int32),
            mask=mask,
        )

    def color_labels(self, labels: np.ndarray) -> np.ndarray:
        """Return non-touching label color classes."""
        return _color_labels_numpy(np.asarray(labels, dtype=np.int32))

    @staticmethod
    def _local_moments_fit_int64(counts: np.ndarray, bounds: np.ndarray) -> bool:
        """Check one conservative bound before accumulating local moments."""
        capacity = np.iinfo(np.int64).max
        for count, region in zip(counts, bounds):
            extent = max(
                int(region[axis + 3]) - int(region[axis]) - 1 for axis in range(3)
            )
            if int(count) * extent * extent > capacity:
                return False
        return True

    def feature_arrays_3d(
        self,
        labels: np.ndarray,
        *,
        calculate_advanced: bool,
        spacing: tuple[float, ...],
    ) -> ShapeFeatureArrays:
        """Measure the full label cohort without per-object binary meshes."""
        geometry = ShapeMeasurementBackendStrategy._unit_surface_triangles
        if geometry is None:
            # Direct public calls retain reference behavior before library READY.
            return self._feature_arrays_3d_reference(
                labels, calculate_advanced=calculate_advanced, spacing=spacing
            )
        label_array = np.ascontiguousarray(labels, dtype=np.int32)
        label_ids = np.unique(label_array)
        label_ids = label_ids[label_ids > 0]
        counts, bounds = _label_bounds_counts_3d_numba(label_array, label_ids)
        if not self._local_moments_fit_int64(counts, bounds):
            return self._feature_arrays_3d_reference(
                label_array, calculate_advanced=calculate_advanced, spacing=spacing
            )
        coefficients = ShapeMeasurementBackendStrategy._cube_euler_coefficients
        assert coefficients is not None
        sums, products, surface_cases, euler_scaled = (
            _label_local_moments_surface_euler_3d_numba(
                label_array, label_ids, bounds, coefficients
            )
        )
        area = counts.astype(np.float64)
        centroid = sums / area[:, None] + bounds[:, :3]
        inertia = np.zeros((label_ids.size, 3, 3), dtype=np.float64)
        for index, count in enumerate(counts):
            # Integer central numerators avoid subtracting large float moments.
            # Python integers also avoid overflow in the derived count products.
            n = int(count)
            local_sums = tuple(int(value) for value in sums[index])
            central = tuple(
                (n * int(products[index, product]) - local_sums[a] * local_sums[b])
                / (n * n)
                for product, (a, b) in enumerate(
                    ((0, 0), (1, 1), (2, 2), (0, 1), (0, 2), (1, 2))
                )
            )
            inertia[index, 0, 0] = central[1] + central[2]
            inertia[index, 1, 1] = central[0] + central[2]
            inertia[index, 2, 2] = central[0] + central[1]
            inertia[index, 0, 1] = inertia[index, 1, 0] = -central[3]
            inertia[index, 0, 2] = inertia[index, 2, 0] = -central[4]
            inertia[index, 1, 2] = inertia[index, 2, 1] = -central[5]
        eigenvalues = np.maximum(np.linalg.eigvalsh(inertia)[:, ::-1], 0.0)
        if spacing == (1.0, 1.0, 1.0):
            vertices = geometry
        else:
            vertices = geometry * np.asarray(spacing, dtype=np.float64)
        edge_a = vertices[:, :, 0] - vertices[:, :, 1]
        edge_b = vertices[:, :, 0] - vertices[:, :, 2]
        case_areas = (
            np.sqrt((np.cross(edge_a, edge_b) ** 2).sum(axis=2)).sum(axis=1) / 2.0
        )
        surface_areas = surface_cases @ case_areas
        features, measured_labels = self._feature_arrays_from_3d_statistics(
            label_ids.astype(np.int64),
            area,
            centroid,
            bounds,
            eigenvalues,
            euler_scaled // 8,
            surface_areas,
        )
        if calculate_advanced:
            convex_volumes = np.empty(label_ids.size, dtype=np.int64)
            for index, label_id in enumerate(label_ids):
                lower, upper = bounds[index, :3], bounds[index, 3:]
                binary = (
                    label_array[tuple(slice(a, b) for a, b in zip(lower, upper))]
                    == label_id
                )
                convex_volumes[index] = np.count_nonzero(convex_hull_image(binary))
            features[
                _shape_feature(ShapeMeasurementFeatureSchema.MeasurementFeature.SOLIDITY)
            ] = area / convex_volumes
        return features, measured_labels

    def _feature_arrays_3d_reference(
        self,
        labels: np.ndarray,
        *,
        calculate_advanced: bool,
        spacing: tuple[float, ...],
    ) -> ShapeFeatureArrays:
        """Reference numerical owner for unprepared calls and oversized moments."""

        regions = skimage.measure.regionprops(labels, cache=True)
        count = len(regions)
        measured_labels = np.empty(count, dtype=np.int64)
        area = np.empty(count, dtype=np.float64)
        centroid = np.empty((count, 3), dtype=np.float64)
        bounds = np.empty((count, 6), dtype=np.int64)
        eigenvalues = np.empty((count, 3), dtype=np.float64)
        euler_number = np.empty(count, dtype=np.int64)
        surface_areas = np.empty(count, dtype=np.float64)
        solidity = np.empty(count, dtype=np.float64) if calculate_advanced else None
        for index, region in enumerate(regions):
            measured_labels[index] = region.label
            area[index] = region.area
            centroid[index] = region.centroid
            bounds[index] = region.bbox
            eigenvalues[index] = region.inertia_tensor_eigvals
            euler_number[index] = region.euler_number
            lower = np.maximum(bounds[index, :3] - 1, 0)
            upper = np.minimum(bounds[index, 3:] + 1, labels.shape)
            binary = (
                labels[tuple(slice(a, b) for a, b in zip(lower, upper))] == region.label
            )
            surface_areas[index] = _surface_area(binary, spacing)
            if solidity is not None:
                solidity[index] = region.solidity
        features, measured_labels = self._feature_arrays_from_3d_statistics(
            measured_labels,
            area,
            centroid,
            bounds,
            eigenvalues,
            euler_number,
            surface_areas,
        )
        if solidity is not None:
            features[
                _shape_feature(ShapeMeasurementFeatureSchema.MeasurementFeature.SOLIDITY)
            ] = solidity
        return features, measured_labels

    @staticmethod
    def _feature_arrays_from_3d_statistics(
        measured_labels: np.ndarray,
        area: np.ndarray,
        centroid: np.ndarray,
        bounds: np.ndarray,
        inertia_tensor_eigenvalues: np.ndarray,
        euler_number: np.ndarray,
        surface_areas: np.ndarray,
    ) -> ShapeFeatureArrays:
        """Retain the single declared AreaShape mapping for both algorithms."""
        bounding_box_volume = np.prod(bounds[:, 3:] - bounds[:, :3], axis=1).astype(
            np.float64
        )
        extent = area / bounding_box_volume
        equivalent_diameter = (6.0 * area / np.pi) ** (1.0 / 3.0)
        major_axis_length, minor_axis_length = _cellprofiler_3d_axis_lengths(
            inertia_tensor_eigenvalues
        )
        features = {
            _shape_feature(
                ShapeMeasurementFeatureSchema.MeasurementFeature.VOLUME
            ): area,
            _shape_feature(
                ShapeMeasurementFeatureSchema.MeasurementFeature.SURFACE_AREA
            ): surface_areas,
            _shape_feature(
                ShapeMeasurementFeatureSchema.MeasurementFeature.MAJOR_AXIS_LENGTH
            ): major_axis_length,
            _shape_feature(
                ShapeMeasurementFeatureSchema.MeasurementFeature.MINOR_AXIS_LENGTH
            ): minor_axis_length,
            _shape_feature(
                ShapeMeasurementFeatureSchema.MeasurementFeature.CENTER_X
            ): centroid[:, 2],
            _shape_feature(
                ShapeMeasurementFeatureSchema.MeasurementFeature.CENTER_Y
            ): centroid[:, 1],
            _shape_feature(
                ShapeMeasurementFeatureSchema.MeasurementFeature.CENTER_Z
            ): centroid[:, 0],
            _shape_feature(
                ShapeMeasurementFeatureSchema.MeasurementFeature.BOUNDING_BOX_VOLUME
            ): bounding_box_volume,
            _shape_feature(
                ShapeMeasurementFeatureSchema.MeasurementFeature.BOUNDING_BOX_MINIMUM_X
            ): bounds[:, 2],
            _shape_feature(
                ShapeMeasurementFeatureSchema.MeasurementFeature.BOUNDING_BOX_MAXIMUM_X
            ): bounds[:, 5],
            _shape_feature(
                ShapeMeasurementFeatureSchema.MeasurementFeature.BOUNDING_BOX_MINIMUM_Y
            ): bounds[:, 1],
            _shape_feature(
                ShapeMeasurementFeatureSchema.MeasurementFeature.BOUNDING_BOX_MAXIMUM_Y
            ): bounds[:, 4],
            _shape_feature(
                ShapeMeasurementFeatureSchema.MeasurementFeature.BOUNDING_BOX_MINIMUM_Z
            ): bounds[:, 0],
            _shape_feature(
                ShapeMeasurementFeatureSchema.MeasurementFeature.BOUNDING_BOX_MAXIMUM_Z
            ): bounds[:, 3],
            _shape_feature(
                ShapeMeasurementFeatureSchema.MeasurementFeature.EXTENT
            ): extent,
            _shape_feature(
                ShapeMeasurementFeatureSchema.MeasurementFeature.EULER_NUMBER
            ): euler_number,
            _shape_feature(
                ShapeMeasurementFeatureSchema.MeasurementFeature.EQUIVALENT_DIAMETER
            ): equivalent_diameter,
        }
        return features, measured_labels


def shape_measurement_backend(
    *, backend_provider: BackendProviderInput = DEFAULT_CELLPROFILER_BACKEND_SELECTION
) -> ShapeMeasurementBackendStrategy:
    """Return the selected shape-measurement backend."""
    return ShapeMeasurementBackendStrategy.for_memory_type(
        MemoryType.NUMPY, backend_provider=backend_provider
    )


def form_factor_values(
    labels: np.ndarray,
    label_ids: np.ndarray,
    *,
    backend_provider: BackendProviderInput = DEFAULT_CELLPROFILER_BACKEND_SELECTION,
) -> np.ndarray:
    """Return CP-compatible AreaShape_FormFactor values through a backend."""
    return ShapeMeasurementBackendStrategy.for_memory_type(
        MemoryType.NUMPY, backend_provider=backend_provider
    ).form_factor_values(labels, label_ids)


def _convex_area_and_solidity_from_labels(
    labels: np.ndarray, region_props: DenseLabelRegionProperties
) -> tuple[np.ndarray, np.ndarray]:
    """Return exact skimage-compatible convex area and solidity per label."""
    morphology_backend = MorphologyBackendStrategy.for_memory_type(MemoryType.NUMPY)
    object_count = int(region_props.label.size)
    convex_area = np.zeros(object_count, dtype=float)
    solidity = np.ones(object_count, dtype=float)
    for index, label_id in enumerate(region_props.label):
        min_y = int(region_props.bbox_min_y[index])
        min_x = int(region_props.bbox_min_x[index])
        max_y = int(region_props.bbox_max_y[index])
        max_x = int(region_props.bbox_max_x[index])
        crop = labels[min_y:max_y, min_x:max_x] == int(label_id)
        hull = morphology_backend.convex_hull_image(crop)
        hull_area = float(np.count_nonzero(hull))
        convex_area[index] = hull_area
        solidity[index] = (
            float(region_props.area[index]) / hull_area if hull_area > 0.0 else np.nan
        )
    return (convex_area, solidity)


def _shape_feature(feature: ShapeMeasurementFeatureSchema.MeasurementFeature) -> str:
    return feature.value


def _indexed_shape_feature(
    feature: ShapeMeasurementFeatureSchema.MeasurementFeature, *indices: int
) -> str:
    return feature.indexed_name(*indices)


def _advanced_2d_features(
    region_props: DenseLabelRegionProperties,
) -> dict[str, np.ndarray]:
    features: dict[str, np.ndarray] = {}
    for row in range(3):
        for column in range(4):
            features[
                _indexed_shape_feature(
                    ShapeMeasurementFeatureSchema.MeasurementFeature.SPATIAL_MOMENT,
                    row,
                    column,
                )
            ] = region_props.moments[:, row, column]
            features[
                _indexed_shape_feature(
                    ShapeMeasurementFeatureSchema.MeasurementFeature.CENTRAL_MOMENT,
                    row,
                    column,
                )
            ] = region_props.moments_central[:, row, column]
    for row in range(4):
        for column in range(4):
            features[
                _indexed_shape_feature(
                    ShapeMeasurementFeatureSchema.MeasurementFeature.NORMALIZED_MOMENT,
                    row,
                    column,
                )
            ] = region_props.moments_normalized[:, row, column]
    for index in range(7):
        features[
            _indexed_shape_feature(
                ShapeMeasurementFeatureSchema.MeasurementFeature.HU_MOMENT, index
            )
        ] = region_props.moments_hu[:, index]
    for row in range(2):
        for column in range(2):
            features[
                _indexed_shape_feature(
                    ShapeMeasurementFeatureSchema.MeasurementFeature.INERTIA_TENSOR,
                    row,
                    column,
                )
            ] = region_props.inertia_tensor[:, row, column]
    for index in range(2):
        features[
            _indexed_shape_feature(
                ShapeMeasurementFeatureSchema.MeasurementFeature.INERTIA_TENSOR_EIGENVALUES,
                index,
            )
        ] = region_props.inertia_tensor_eigvals[:, index]
    return features


def _cellprofiler_3d_axis_lengths(
    inertia_tensor_eigenvalues: np.ndarray,
) -> tuple[np.ndarray, np.ndarray]:
    """Return CellProfiler-compatible 3-D AreaShape axis lengths."""
    return (
        4.0 * np.sqrt(np.maximum(inertia_tensor_eigenvalues[:, 0], 0.0)),
        4.0 * np.sqrt(np.maximum(inertia_tensor_eigenvalues[:, 2], 0.0)),
    )


def _zernike_features(
    labels: np.ndarray,
    measured_labels: np.ndarray,
    *,
    backend_provider: BackendProviderInput,
) -> dict[str, np.ndarray]:
    zernike_numbers, zernike_values = shape_zernike_moments(
        labels,
        measured_labels,
        max_order=ShapeMeasurementFeatureSchema.zernike_max_order,
        backend_provider=backend_provider,
    )
    return {
        ShapeMeasurementFeatureSchema.shape_zernike_feature_name(
            degree=int(n), repetition=int(m)
        ): values
        for (n, m), values in zip(zernike_numbers, zernike_values.transpose())
    }


def _surface_area(
    volume: np.ndarray, spacing: tuple[float, ...] | None = None
) -> float:

    if not np.any(volume):
        return 0.0
    if spacing is None:
        spacing = (1.0,) * volume.ndim
    try:
        verts, faces, _normals, _values = skimage.measure.marching_cubes(
            volume, method="lewiner", spacing=spacing, level=0
        )
    except ValueError:
        return 0.0
    edge_a = verts[faces[:, 0]] - verts[faces[:, 1]]
    edge_b = verts[faces[:, 0]] - verts[faces[:, 2]]
    return float(((np.cross(edge_a, edge_b) ** 2).sum(axis=1) ** 0.5).sum() / 2.0)
