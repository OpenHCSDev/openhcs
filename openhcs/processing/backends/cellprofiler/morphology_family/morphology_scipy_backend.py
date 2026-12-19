from __future__ import annotations


import numpy as np
from arraypipe.payload.array_shapes import apply_over_trailing_spatial_axes

from openhcs.processing.backends.cellprofiler.morphology_family.morphology_footprints import (
    FootprintOffsetTable,
)
from openhcs.processing.backends.cellprofiler.morphology_family.morphology_hole_filling import _cellprofiler_fill_labeled_holes_2d
from openhcs.processing.backends.cellprofiler.morphology_family.morphology_types import (
    CellProfilerDeclumpMethod,
    LabelBoundingBoxes,
    MorphologyBackendStrategy,
)
from scipy.ndimage import minimum
import scipy.ndimage
from scipy import ndimage as ndi
from skimage.morphology import convex_hull_image
from skimage.morphology import closing as skimage_closing
from skimage.morphology import opening as skimage_opening
from openhcs.processing.backends.cellprofiler.morphology_family.morphology_types import (
    HolePredicate,
)
from openhcs.processing.backends.cellprofiler.shared._backend import NativeNumpyBackend
from skimage.morphology.footprints import mirror_footprint
from skimage.morphology.footprints import pad_footprint
from arraypipe.payload.numba_runtime import njit
from functools import lru_cache


SCIPY_CONSTANT_BOUNDARY_MODE = "constant"

SPARSE_CUBIC_BOOLEAN_RESAMPLE_RADIUS = 2.0

def _sparse_boolean_cubic_map_coordinates_threshold(
    source: np.ndarray,
    target_shape: tuple[int, int],
    divisor: float,
    threshold: float = 0.5,
) -> np.ndarray:
    """Return the thresholded cubic-resampled boolean image."""
    source_array = np.asarray(source, dtype=bool)
    points = np.argwhere(source_array)
    if points.size == 0:
        return np.zeros(target_shape, dtype=bool)
    radius = SPARSE_CUBIC_BOOLEAN_RESAMPLE_RADIUS
    window_diameter = int(np.ceil(radius * 2.0 * float(divisor))) + 3
    dense_area = int(target_shape[0]) * int(target_shape[1])
    if int(points.shape[0]) * window_diameter * window_diameter >= dense_area:
        coordinates = _declumping_resize_coordinates(target_shape, divisor)
        return ndi.map_coordinates(source_array.astype(float), coordinates) > threshold
    coefficients = ndi.spline_filter(source_array.astype(float), order=3)
    output = np.zeros(target_shape, dtype=bool)
    for source_y, source_x in points:
        y_start = max(0, int(np.floor((float(source_y) - radius) * divisor)))
        y_stop = min(
            target_shape[0],
            int(np.ceil((float(source_y) + radius) * divisor)) + 1,
        )
        x_start = max(0, int(np.floor((float(source_x) - radius) * divisor)))
        x_stop = min(
            target_shape[1],
            int(np.ceil((float(source_x) + radius) * divisor)) + 1,
        )
        if y_start >= y_stop or x_start >= x_stop:
            continue
        coordinates = _declumping_resize_coordinates(
            (y_stop - y_start, x_stop - x_start), divisor
        )
        output[y_start:y_stop, x_start:x_stop] |= (
            ndi.map_coordinates(
                coefficients,
                (
                    coordinates[0] + float(y_start) / divisor,
                    coordinates[1] + float(x_start) / divisor,
                ),
                prefilter=False,
            )
            > threshold
        )
    return output

def _scipy_disk_footprint(radius: float) -> np.ndarray:
    radius = max(0.0, float(radius))
    extent = int(radius)
    y, x = np.ogrid[-extent : extent + 1, -extent : extent + 1]
    return x * x + y * y <= radius * radius

def _declumping_suppression_radius(
    suppress_size: float,
    *,
    min_diameter: float,
    declump_method: CellProfilerDeclumpMethod,
) -> float:
    size = max(1.0, float(suppress_size))
    return max(1.0, size - 0.5)

def _scipy_block_labels(
    image_shape: tuple[int, int], block_size: int
) -> tuple[np.ndarray, np.ndarray]:
    height, width = image_shape
    block_size = max(1, int(block_size))
    row_blocks = max(1, int(np.floor(float(height) / float(block_size))))
    column_blocks = max(1, int(np.floor(float(width) / float(block_size))))
    labels = np.empty((height, width), dtype=np.int32)
    indexes: list[int] = []
    for row in range(row_blocks):
        y_start = int(np.ceil(float(row * height) / float(row_blocks)))
        y_stop = int(np.ceil(float((row + 1) * height) / float(row_blocks)))
        for column in range(column_blocks):
            x_start = int(np.ceil(float(column * width) / float(column_blocks)))
            x_stop = int(np.ceil(float((column + 1) * width) / float(column_blocks)))
            label = row * column_blocks + column
            labels[y_start:y_stop, x_start:x_stop] = label
            indexes.append(label)
    return (labels, np.asarray(indexes, dtype=np.int32))

def _scipy_blockwise_minimum_from_labels(
    image_array: np.ndarray,
    labels: np.ndarray,
    indexes: np.ndarray,
    *,
    morphology: MorphologyBackendStrategy,
) -> np.ndarray:

    valid = labels != -1
    result = np.zeros(image_array.shape, dtype=image_array.dtype)
    if not np.any(valid):
        return result
    if image_array.ndim == 2:
        minima = morphology.fix_labeled_result(minimum(image_array, labels, indexes))
        result[valid] = minima[labels[valid]]
        return result
    if image_array.ndim != 3:
        raise NotImplementedError(
            "Blockwise minimum currently supports 2-D images or 3-D color images."
        )
    for channel in range(image_array.shape[2]):
        minima = morphology.fix_labeled_result(
            minimum(image_array[:, :, channel], labels, indexes)
        )
        result[valid, channel] = minima[labels[valid]]
    return result

def _scipy_blockwise_minimum_unmasked(
    image: np.ndarray,
    block_size: int,
    *,
    morphology: MorphologyBackendStrategy,
) -> np.ndarray:
    image_array = np.asarray(image)
    labels, indexes = morphology.block_labels(image_array.shape[:2], block_size)
    return _scipy_blockwise_minimum_from_labels(
        image_array, labels.copy(), indexes, morphology=morphology
    )

def _scipy_blockwise_minimum_masked(
    image: np.ndarray,
    mask: np.ndarray,
    block_size: int,
    *,
    morphology: MorphologyBackendStrategy,
) -> np.ndarray:
    image_array = np.asarray(image)
    labels, indexes = morphology.block_labels(image_array.shape[:2], block_size)
    labels = labels.copy()
    mask_array = np.asarray(mask, dtype=bool)
    if mask_array.shape != image_array.shape[:2]:
        raise ValueError(
            f"Blockwise minimum mask must match image spatial shape; got mask {mask_array.shape!r} for image {image_array.shape!r}."
        )
    labels[~mask_array] = -1
    return _scipy_blockwise_minimum_from_labels(
        image_array, labels, indexes, morphology=morphology
    )

def _scipy_erode_labeled_objects(
    labels: np.ndarray, footprint: np.ndarray
) -> np.ndarray:

    labels_array = np.asarray(labels)
    contours = scipy.ndimage.morphological_gradient(
        labels_array, footprint=np.asarray(footprint, dtype=bool)
    )
    return labels_array * (contours == 0)

def connected_component_structure(connectivity: int, ndim: int) -> np.ndarray:
    """Return the binary neighborhood structure for SciPy connected components."""
    if connectivity == 1:
        return ndi.generate_binary_structure(ndim, 1)
    if connectivity == 2:
        return np.ones((3,) * ndim, dtype=bool)
    raise ValueError(f"Unsupported connected-component connectivity: {connectivity}")


def _scipy_connected_components(
    mask: np.ndarray, *, connectivity: int = 2
) -> tuple[np.ndarray, int]:

    mask_array = np.asarray(mask, dtype=bool)
    structure = connected_component_structure(connectivity, mask_array.ndim)
    labels, count = ndi.label(mask_array, structure=structure)
    return (labels.astype(np.int32, copy=False), int(count))

def _scipy_fix_labeled_result(values: np.ndarray) -> np.ndarray:
    values = np.asarray(values)
    if values.ndim == 0:
        return values.reshape(1)
    return values

def _scipy_local_maxima_by_label(
    image: np.ndarray, labels: np.ndarray, footprint: np.ndarray
) -> np.ndarray:

    image_array = np.asarray(image)
    labels_array = np.asarray(labels)
    maxima = np.zeros(labels_array.shape, dtype=bool)
    if image_array.shape != labels_array.shape:
        raise ValueError(
            "image and labels must have identical shapes for labeled local maxima"
        )
    for label_id, bounds in _positive_label_bounding_boxes(labels_array):
        label_crop = labels_array[bounds] == label_id
        image_crop = image_array[bounds]
        masked_image = np.where(label_crop, image_crop, -np.inf)
        local_max = ndi.maximum_filter(
            masked_image,
            footprint=footprint,
            mode=SCIPY_CONSTANT_BOUNDARY_MODE,
            cval=-np.inf,
        )
        maxima[bounds] |= label_crop & (image_crop == local_max)
    return maxima

def _scipy_smooth_image_for_declumping(
    image: np.ndarray, mask: np.ndarray, kernel: np.ndarray
) -> np.ndarray:

    if kernel.size == 0:
        return image

    def convolve(array: np.ndarray) -> np.ndarray:
        output = scipy.ndimage.convolve1d(
            array, kernel, axis=0, mode=SCIPY_CONSTANT_BOUNDARY_MODE
        )
        return scipy.ndimage.convolve1d(
            output, kernel, axis=1, mode=SCIPY_CONSTANT_BOUNDARY_MODE
        )

    mask_array = np.asarray(mask, dtype=bool)
    edge_array = convolve(mask_array.astype(float))
    masked_image = np.asarray(image).copy()
    masked_image[~mask_array] = 0
    smoothed_image = convolve(masked_image)
    valid = mask_array & (edge_array != 0)
    masked_image[valid] = smoothed_image[valid] / edge_array[valid]
    return masked_image

def _skimage_convex_hull_image(mask: np.ndarray) -> np.ndarray:

    return np.asarray(convex_hull_image(np.asarray(mask, dtype=bool)), dtype=bool)

def _skimage_grayscale_closing(image: np.ndarray, footprint: np.ndarray) -> np.ndarray:

    image_array = np.asarray(image)
    return np.asarray(
        skimage_closing(image_array, np.asarray(footprint, dtype=bool)),
        dtype=image_array.dtype,
    )

def _skimage_grayscale_opening(image: np.ndarray, footprint: np.ndarray) -> np.ndarray:

    image_array = np.asarray(image)
    return np.asarray(
        skimage_opening(image_array, np.asarray(footprint, dtype=bool)),
        dtype=image_array.dtype,
    )

def _scipy_declumping_seed_points(
    image: np.ndarray,
    labels: np.ndarray,
    footprint: np.ndarray,
    image_resize_factor: float,
    *,
    morphology: MorphologyBackendStrategy,
) -> np.ndarray:

    image_array = np.asarray(image)
    labels_array = np.asarray(labels)
    if image_array.shape != labels_array.shape:
        raise ValueError(
            "image and labels must have identical shapes for declumping seed extraction"
        )
    if image_resize_factor < 1.0:
        shape = np.maximum(
            1, np.ceil(np.asarray(image_array.shape) * float(image_resize_factor))
        ).astype(int)
        coordinates = _declumping_resize_coordinates(
            (int(shape[0]), int(shape[1])), float(image_resize_factor)
        )
        resized_image = ndi.map_coordinates(image_array, coordinates)
        resized_labels = ndi.map_coordinates(labels_array, coordinates, order=0).astype(
            labels_array.dtype, copy=False
        )
    else:
        resized_image = image_array
        resized_labels = labels_array
    maxima = morphology.local_maxima_by_label(resized_image, resized_labels, footprint)
    maxima[resized_image <= 0] = 0
    if image_resize_factor < 1.0:
        inverse_resize_factor = float(image_array.shape[0]) / float(maxima.shape[0])
        maxima = _sparse_boolean_cubic_map_coordinates_threshold(
            maxima,
            (int(image_array.shape[0]), int(image_array.shape[1])),
            inverse_resize_factor,
        )
    return morphology.shrink_components_to_seed_points(maxima)

@lru_cache(maxsize=128)
def _declumping_resize_coordinates(
    target_shape: tuple[int, int], divisor: float
) -> tuple[np.ndarray, np.ndarray]:
    """Return cached CellProfiler-style coordinate grids for declumping resize."""
    return tuple(
        np.mgrid[0 : target_shape[0], 0 : target_shape[1]].astype(float)
        / float(divisor)
    )

def _positive_label_bounding_boxes(labels: np.ndarray) -> LabelBoundingBoxes:
    positive_coords = np.nonzero(labels > 0)
    if not positive_coords[0].size:
        return []
    label_values = labels[positive_coords]
    order = np.argsort(label_values, kind="stable")
    sorted_labels = label_values[order]
    sorted_coords = tuple((axis_coords[order] for axis_coords in positive_coords))
    change_offsets = np.flatnonzero(sorted_labels[1:] != sorted_labels[:-1]) + 1
    group_starts = np.concatenate(([0], change_offsets))
    group_ends = np.concatenate((change_offsets, [sorted_labels.size]))
    boxes: LabelBoundingBoxes = []
    for start, end in zip(group_starts, group_ends):
        bounds = tuple(
            (
                slice(
                    int(axis_coords[start:end].min()),
                    int(axis_coords[start:end].max()) + 1,
                )
                for axis_coords in sorted_coords
            )
        )
        boxes.append((int(sorted_labels[start]), bounds))
    return boxes

def _scipy_shrink_components_to_seed_points(mask: np.ndarray) -> np.ndarray:

    mask_array = np.asarray(mask, dtype=bool)
    components, component_count = ndi.label(
        mask_array, structure=np.ones((3,) * mask_array.ndim, dtype=bool)
    )
    seeds = np.zeros(mask_array.shape, dtype=bool)
    for component_id, component_slice in enumerate(
        ndi.find_objects(components, max_label=component_count), start=1
    ):
        if component_slice is None:
            continue
        component_crop = components[component_slice] == component_id
        coords = np.argwhere(component_crop)
        if coords.size == 0:
            continue
        centroid = coords.mean(axis=0)
        nearest = int(np.argmin(np.sum((coords - centroid) ** 2, axis=1)))
        seed_coord = tuple(
            (
                int(axis_slice.start or 0) + int(coord)
                for axis_slice, coord in zip(
                    component_slice, coords[nearest], strict=True
                )
            )
        )
        seeds[seed_coord] = True
    return seeds

def _scipy_relabel_sequential(labels: np.ndarray) -> tuple[np.ndarray, int]:
    labels_array = np.asarray(labels)
    positive = np.unique(labels_array[labels_array > 0])
    output = np.zeros(labels_array.shape, dtype=np.int32)
    for new_label, old_label in enumerate(positive, start=1):
        output[labels_array == old_label] = new_label
    return (output, int(positive.size))



@njit(cache=True)
def _find_root(parents, run):
    while parents[run] != run:
        parents[run] = parents[parents[run]]
        run = parents[run]
    return run

@njit(cache=True)
def _unite_runs(parents, left_run, right_run):
    root_a = _find_root(parents, left_run)
    root_b = _find_root(parents, right_run)
    if root_a < root_b:
        parents[root_b] = root_a
    elif root_b < root_a:
        parents[root_a] = root_b

@njit(cache=True)
def equal_value_components_numba(labels: np.ndarray) -> np.ndarray:
    """Label 26-connected equal values; x runs preserve scan-first numbering."""
    depth, height, width = labels.shape
    run_count = 0
    for z in range(depth):
        for y in range(height):
            previous_value = 0
            for x in range(width):
                value = labels[z, y, x]
                if value != 0 and value != previous_value:
                    run_count += 1
                previous_value = value
    run_start = np.empty(run_count, np.intp)
    run_stop = np.empty(run_count, np.intp)
    run_values = np.empty(run_count, labels.dtype)
    parents = np.arange(run_count, dtype=np.intp)
    row_runs = np.empty((depth, height, 2), np.intp)
    run_index = 0
    for z in range(depth):
        for y in range(height):
            row_runs[z, y, 0] = run_index
            x = 0
            while x < width:
                value = labels[z, y, x]
                begin_x = x
                x += 1
                while x < width and labels[z, y, x] == value:
                    x += 1
                if value == 0:
                    continue
                run_start[run_index] = begin_x
                run_stop[run_index] = x
                run_values[run_index] = value
                run_index += 1
            row_runs[z, y, 1] = run_index
            # The preceding y row and three preceding-z rows cover all 13
            # backward neighbors. Their run intervals retain value equality.
            for previous_row in range(4):
                previous_z = z
                previous_y = y - 1
                if previous_row > 0:
                    previous_z = z - 1
                    previous_y = y + previous_row - 2
                if previous_z < 0 or previous_y < 0 or previous_y >= height:
                    continue
                previous_start = row_runs[previous_z, previous_y, 0]
                previous_stop = row_runs[previous_z, previous_y, 1]
                for current_run in range(row_runs[z, y, 0], run_index):
                    # Intervals are exclusive-ended; x-adjacency allows touching ends.
                    while (
                        previous_start < previous_stop
                        and run_stop[previous_start] < run_start[current_run]
                    ):
                        previous_start += 1
                    previous_run = previous_start
                    while (
                        previous_run < previous_stop
                        and run_start[previous_run] <= run_stop[current_run]
                    ):
                        if run_values[previous_run] == run_values[current_run]:
                            _unite_runs(parents, previous_run, current_run)
                        previous_run += 1
    output = np.zeros(labels.shape, np.int32)
    root_labels = np.zeros(run_count, np.int32)
    next_label = 0
    for z in range(depth):
        for y in range(height):
            for run in range(row_runs[z, y, 0], row_runs[z, y, 1]):
                root = _find_root(parents, run)
                label_id = root_labels[root]
                if label_id == 0:
                    next_label += 1
                    label_id = next_label
                    root_labels[root] = label_id
                for x in range(run_start[run], run_stop[run]):
                    output[z, y, x] = label_id
    return output



class NumpyMorphologyBackendStrategy(NativeNumpyBackend, MorphologyBackendStrategy):
    """Independent NumPy/SciPy/skimage morphology backend."""
    @staticmethod
    def _supports_native_span_morphology(
        image_array: np.ndarray,
        footprint_array: np.ndarray,
    ) -> bool:
        if image_array.dtype not in (np.dtype(np.float32), np.dtype(np.float64)):
            return False
        if (
            image_array.ndim < 2
            or footprint_array.ndim != image_array.ndim
            or image_array.size == 0
        ):
            return False
        if (
            any(size != 1 for size in footprint_array.shape[:-2])
            or not footprint_array.any()
            or footprint_array.all()
        ):
            return False
        return bool(
            np.isfinite(image_array).all()
            and not np.any((image_array == 0) & np.signbit(image_array))
        )

    def connected_components(
        self, mask: np.ndarray, *, connectivity: int = 2
    ) -> tuple[np.ndarray, int]:
        return _scipy_connected_components(mask, connectivity=connectivity)

    def prepare_backend(self) -> None:
        labels = np.array([[[0, 1], [2, 1]]], dtype=np.intp)
        for writeable in (True, False):
            labels.flags.writeable = writeable
            self.label_equal_values(labels)

    def label_equal_values(self, values: np.ndarray) -> np.ndarray:
        array = np.asarray(values)
        if array.ndim == 0:
            raise NotImplementedError("Connected labeling requires a spatial axis.")
        if array.ndim > 3:
            return apply_over_trailing_spatial_axes(
                array, 3, self.label_equal_values, dtype=np.int32
            )
        spatial_shape = (1,) * (3 - array.ndim) + array.shape
        labels = np.ascontiguousarray(array, dtype=np.intp).reshape(spatial_shape)
        return equal_value_components_numba(labels).reshape(array.shape)

    def disk_footprint(self, radius: float) -> np.ndarray:
        return _scipy_disk_footprint(radius)

    def declumping_suppression_footprint(
        self,
        suppress_size: float,
        *,
        min_diameter: float,
        declump_method: CellProfilerDeclumpMethod,
    ) -> np.ndarray:
        radius = _declumping_suppression_radius(
            suppress_size, min_diameter=min_diameter, declump_method=declump_method
        )
        return _scipy_disk_footprint(radius)

    def grayscale_closing(self, image: np.ndarray, footprint: np.ndarray) -> np.ndarray:
        return self._grayscale_morphology(image, footprint, first_pass_is_dilation=True)

    def grayscale_opening(self, image: np.ndarray, footprint: np.ndarray) -> np.ndarray:
        return self._grayscale_morphology(image, footprint, first_pass_is_dilation=False)

    def _grayscale_morphology(
        self,
        image: np.ndarray,
        footprint: np.ndarray,
        *,
        first_pass_is_dilation: bool,
    ) -> np.ndarray:
        image_array = np.asarray(image)
        footprint_array = np.asarray(footprint, dtype=bool)
        native_operation = (
            _skimage_grayscale_closing
            if first_pass_is_dilation
            else _skimage_grayscale_opening
        )
        # Native floating-point ordering is shared by the span filters on
        # finite values. Keep the provider's original NaN and signed-zero
        # behavior, unsupported dtypes, and genuinely volumetric footprints.
        if not self._supports_native_span_morphology(image_array, footprint_array):
            return native_operation(image_array, footprint_array)


        footprint_2d = pad_footprint(
            footprint_array.reshape(footprint_array.shape[-2:]), pad_end=False
        )
        first_offsets = FootprintOffsetTable.from_footprint(footprint_2d)
        # Singleton spans eliminate no horizontal neighbor visits. Rectangular
        # footprints above stay native as well; odd rectangles already use
        # SciPy's separable filters, while even ones are excluded conservatively.
        if all(first == last for _, first, last in first_offsets.horizontal_spans()):
            return native_operation(image_array, footprint_array)
        second_offsets = FootprintOffsetTable.from_footprint(
            mirror_footprint(footprint_2d)
        )
        intermediate = first_offsets.grayscale_extremum(
            image_array, maximum=first_pass_is_dilation
        )
        return second_offsets.grayscale_extremum(
            intermediate, maximum=not first_pass_is_dilation
        )

    def erode_labeled_objects(
        self, labels: np.ndarray, footprint: np.ndarray
    ) -> np.ndarray:
        return _scipy_erode_labeled_objects(labels, footprint)

    def block_labels(
        self, image_shape: tuple[int, int], block_size: int
    ) -> tuple[np.ndarray, np.ndarray]:
        return _scipy_block_labels(image_shape, block_size)

    def blockwise_minimum(
        self, image: np.ndarray, block_size: int
    ) -> np.ndarray:
        return _scipy_blockwise_minimum_unmasked(image, block_size, morphology=self)

    def blockwise_minimum_masked(
        self, image: np.ndarray, mask: np.ndarray, block_size: int
    ) -> np.ndarray:
        return _scipy_blockwise_minimum_masked(image, mask, block_size, morphology=self)

    def fix_labeled_result(self, values: np.ndarray) -> np.ndarray:
        return _scipy_fix_labeled_result(values)

    def fill_labeled_holes(
        self,
        labels: np.ndarray,
        *,
        mask: np.ndarray | None = None,
        size_predicate: HolePredicate | None = None,
    ) -> np.ndarray:
        return self._scipy_fill_labeled_holes(
            labels,
            mask=mask,
            size_predicate=size_predicate,
        )

    def fill_labeled_holes_below_size(
        self, labels: np.ndarray, maximum_hole_size: int
    ) -> np.ndarray:
        return self._scipy_fill_labeled_holes(
            labels, size_predicate=lambda size, _is_foreground: size < maximum_hole_size
        )

    def _scipy_fill_labeled_holes(
        self,
        labels: np.ndarray,
        *,
        mask: np.ndarray | None = None,
        size_predicate: HolePredicate | None = None,
    ) -> np.ndarray:
        array = np.asarray(labels)
        if array.ndim == 2:
            return _cellprofiler_fill_labeled_holes_2d(
                array,
                mask=mask,
                size_predicate=size_predicate,
            )
        if array.ndim < 2:
            raise ValueError("Hole filling requires at least two dimensions.")
        mask_array = None if mask is None else np.asarray(mask, dtype=bool)
        if mask_array is not None and mask_array.shape != array.shape:
            raise ValueError(
                f"Hole-fill mask shape must match labels shape; got "
                f"{mask_array.shape!r} for {array.shape!r}."
            )
        output = np.empty_like(array)
        source_planes = array.reshape((-1, *array.shape[-2:]))
        output_planes = output.reshape(source_planes.shape)
        mask_planes = (
            None
            if mask_array is None
            else mask_array.reshape((-1, *mask_array.shape[-2:]))
        )
        for plane_index, plane in enumerate(source_planes):
            output_planes[plane_index] = _cellprofiler_fill_labeled_holes_2d(
                plane,
                mask=(None if mask_planes is None else mask_planes[plane_index]),
                size_predicate=size_predicate,
            )
        return output

    def local_maxima_by_label(
        self, image: np.ndarray, labels: np.ndarray, footprint: np.ndarray
    ) -> np.ndarray:
        return _scipy_local_maxima_by_label(image, labels, footprint)

    def smooth_image_for_declumping(
        self,
        image: np.ndarray,
        mask: np.ndarray,
        filter_size: float,
        *,
        declump_method: CellProfilerDeclumpMethod = CellProfilerDeclumpMethod.SHAPE,
        suppress_size: float | None = None,
        min_diameter: float | None = None,
    ) -> np.ndarray:
        return _scipy_smooth_image_for_declumping(
            image,
            mask,
            self.declumping_smoothing_kernel(
                filter_size,
                declump_method=declump_method,
                suppress_size=suppress_size,
                min_diameter=min_diameter,
            ),
        )

    def convex_hull_image(self, mask: np.ndarray) -> np.ndarray:
        return _skimage_convex_hull_image(mask)

    def declumping_seed_points(
        self,
        image: np.ndarray,
        labels: np.ndarray,
        footprint: np.ndarray,
        image_resize_factor: float,
    ) -> np.ndarray:
        return _scipy_declumping_seed_points(
            image, labels, footprint, image_resize_factor, morphology=self
        )

    def shrink_components_to_seed_points(self, mask: np.ndarray) -> np.ndarray:
        return _scipy_shrink_components_to_seed_points(mask)

    def relabel_sequential(self, labels: np.ndarray) -> tuple[np.ndarray, int]:
        return _scipy_relabel_sequential(labels)
