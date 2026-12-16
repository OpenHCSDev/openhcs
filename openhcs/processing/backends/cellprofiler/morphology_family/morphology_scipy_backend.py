from __future__ import annotations


import numpy as np
from arraypipe.payload.array_shapes import apply_over_trailing_spatial_axes

from openhcs.processing.backends.cellprofiler.morphology_family.morphology_footprints import (
    FOOTPRINT_OFFSET_2D_POLICY,
    FootprintOffsetTable,
)
from openhcs.processing.backends.cellprofiler.morphology_family.morphology_hole_filling import _cellprofiler_fill_labeled_holes_2d
from openhcs.processing.backends.cellprofiler.morphology_family.morphology_scipy_helpers import (
    _declumping_suppression_radius,
    _scipy_block_labels,
    _scipy_blockwise_minimum_masked,
    _scipy_blockwise_minimum_unmasked,
    _scipy_connected_components,
    _scipy_declumping_seed_points,
    _scipy_disk_footprint,
    _scipy_erode_labeled_objects,
    _scipy_fix_labeled_result,
    _scipy_local_maxima_by_label,
    _scipy_relabel_sequential,
    _scipy_shrink_components_to_seed_points,
    _scipy_smooth_image_for_declumping,
    _skimage_convex_hull_image,
    _skimage_grayscale_closing,
    _skimage_grayscale_opening,
)
from openhcs.processing.backends.cellprofiler.morphology_family.morphology_types import (
    CellProfilerDeclumpMethod,
    HolePredicate,
    MorphologyBackendStrategy,
)
from openhcs.processing.backends.cellprofiler.shared._backend import NativeNumpyBackend
from skimage.morphology.footprints import mirror_footprint
from skimage.morphology.footprints import pad_footprint


def _find_root(parents, run):
    while parents[run] != run:
        parents[run] = parents[parents[run]]
        run = parents[run]
    return run

def _unite_runs(parents, left_run, right_run):
    root_a = _find_root(parents, left_run)
    root_b = _find_root(parents, right_run)
    if root_a < root_b:
        parents[root_b] = root_a
    elif root_b < root_a:
        parents[root_a] = root_b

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
        first_offsets = FootprintOffsetTable.from_footprint(
            footprint_2d, dimension_policy=FOOTPRINT_OFFSET_2D_POLICY
        )
        # Singleton spans eliminate no horizontal neighbor visits. Rectangular
        # footprints above stay native as well; odd rectangles already use
        # SciPy's separable filters, while even ones are excluded conservatively.
        if all(first == last for _, first, last in first_offsets.horizontal_spans()):
            return native_operation(image_array, footprint_array)
        second_offsets = FootprintOffsetTable.from_footprint(
            mirror_footprint(footprint_2d), dimension_policy=FOOTPRINT_OFFSET_2D_POLICY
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
