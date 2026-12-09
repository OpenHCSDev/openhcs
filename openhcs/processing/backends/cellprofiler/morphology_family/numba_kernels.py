from __future__ import annotations

from functools import lru_cache

import numpy as np

from openhcs.core.payload.image_shapes import apply_over_trailing_spatial_axes
from openhcs.core.util.numba_runtime import NUMBA_FLOAT_DTYPES, njit
from openhcs.processing.backends.cellprofiler.morphology_family import morphology_label_filters_numba as morphology_label_filters_numba
from openhcs.processing.backends.cellprofiler.morphology_family.morphology_convex_hull_numba import _convex_hull_image_numba
from openhcs.processing.backends.cellprofiler.morphology_family.morphology_footprints import (
    FOOTPRINT_OFFSET_2D_OR_3D_POLICY,
    FOOTPRINT_OFFSET_2D_POLICY,
    BinaryShrinkPatternAlgebra,
    FootprintOffsetTable,
)
from openhcs.processing.backends.cellprofiler.morphology_family.morphology_hole_filling import _cellprofiler_fill_labeled_holes_2d
from openhcs.processing.backends.cellprofiler.morphology_family.morphology_scipy_backend import NumpyMorphologyBackendStrategy
from openhcs.processing.backends.cellprofiler.morphology_family.morphology_types import (
    CellProfilerDeclumpMethod,
    HolePredicate,
)
from openhcs.processing.backends.cellprofiler.shared._backend import NumbaNumpyDefaultBackend


class NumbaNumpyMorphologyBackendStrategy(NumbaNumpyDefaultBackend, NumpyMorphologyBackendStrategy):
    """Numba-accelerated NumPy morphology backend."""
    def prepare_backend(self) -> None:
        super().prepare_backend()
        mask = np.array(
            [[False, True, False], [True, True, False], [False, False, True]],
            dtype=np.bool_,
        )
        labels = np.array([[0, 1, 0], [1, 1, 0], [0, 0, 2]], dtype=np.int32)
        image = np.arange(9, dtype=np.float64).reshape((3, 3))
        footprint = np.ones((3, 3), dtype=np.bool_)
        self.connected_components(mask, connectivity=2)
        self.fill_labeled_holes(labels)
        for writable_mask in (False, True):
            hole_mask = mask.copy()
            hole_mask.flags.writeable = writable_mask
            _cellprofiler_fill_labeled_holes_2d(labels, mask=hole_mask)
        self.erode_labeled_objects(labels, footprint)
        self.erode_labeled_objects(
            np.stack((labels, labels)), np.ones((3, 3, 3), dtype=np.bool_)
        )
        self.local_maxima_by_label(image, labels, footprint)
        for dtype in NUMBA_FLOAT_DTYPES:
            for writable_image in (False, True):
                image = np.arange(9, dtype=dtype).reshape((3, 3))
                image.flags.writeable = writable_image
                # Named on this class: the OpenCV subclass replaces closing
                # with cv2 and shares this preparation.
                NumbaNumpyMorphologyBackendStrategy.grayscale_closing(
                    self, image, footprint
                )
                for full_mask in (False, True):
                    for writable_mask in (False, True):
                        smoothing_mask = (
                            np.ones(mask.shape, dtype=np.bool_)
                            if full_mask else mask.copy()
                        )
                        smoothing_mask.flags.writeable = writable_mask
                        self.smooth_image_for_declumping(image, smoothing_mask, 1.0)

    def connected_components(
        self, mask: np.ndarray, *, connectivity: int = 2
    ) -> tuple[np.ndarray, int]:
        mask_array = np.asarray(mask, dtype=bool)
        if mask_array.ndim != 2:
            return self._connected_components_planewise(
                mask_array, connectivity=connectivity
            )
        if connectivity != 2:
            return super().connected_components(mask_array, connectivity=connectivity)
        return _foreground_components_2d_numba(np.ascontiguousarray(mask_array))

    def _connected_components_planewise(
        self, mask: np.ndarray, *, connectivity: int
    ) -> tuple[np.ndarray, int]:
        if mask.ndim < 2:
            raise ValueError("Connected components requires at least two dimensions.")
        labels = np.zeros(mask.shape, dtype=np.int32)
        plane_count = int(np.prod(mask.shape[:-2], dtype=np.int64))
        source_planes = mask.reshape((plane_count, *mask.shape[-2:]))
        target_planes = labels.reshape((plane_count, *mask.shape[-2:]))
        label_offset = 0
        for plane_index in range(plane_count):
            plane_labels, plane_count_labels = self.connected_components(
                source_planes[plane_index], connectivity=connectivity
            )
            if plane_count_labels:
                target_planes[plane_index] = np.where(
                    plane_labels > 0, plane_labels + label_offset, 0
                )
                label_offset += plane_count_labels
        return (labels, label_offset)

    def convex_hull_image(self, mask: np.ndarray) -> np.ndarray:
        mask_array = np.asarray(mask, dtype=bool)
        if mask_array.ndim != 2:
            raise NotImplementedError(
                "Numba morphology backend currently supports 2-D convex hulls."
            )
        return _convex_hull_image_numba(np.ascontiguousarray(mask_array))

    def _grayscale_morphology(
        self,
        image: np.ndarray,
        footprint: np.ndarray,
        *,
        first_pass_is_dilation: bool,
    ) -> np.ndarray:
        image_array = np.asarray(image)
        footprint_array = np.asarray(footprint, dtype=bool)
        if image_array.ndim > 2:
            footprint_2d = footprint_array.reshape(footprint_array.shape[-2:])
            return apply_over_trailing_spatial_axes(
                image_array,
                2,
                lambda plane: self._grayscale_morphology(
                    plane,
                    footprint_2d,
                    first_pass_is_dilation=first_pass_is_dilation,
                ),
            )
        if image_array.ndim != 2 or footprint_array.ndim != 2:
            raise NotImplementedError(
                "Numba morphology backend currently supports 2-D grayscale morphology."
            )
        footprint_offsets = FootprintOffsetTable.from_footprint(
            footprint_array, dimension_policy=FOOTPRINT_OFFSET_2D_POLICY
        )
        return _grayscale_morphology_2d_numba(
            np.ascontiguousarray(image_array),
            footprint_offsets.y_offsets,
            footprint_offsets.x_offsets,
            first_pass_is_dilation,
        )

    def blockwise_minimum(
        self, image: np.ndarray, block_size: int
    ) -> np.ndarray:
        image_array = np.asarray(image)
        if image_array.ndim not in (2, 3):
            return super().blockwise_minimum(image_array, block_size)
        return _blockwise_minimum_numba(
            np.ascontiguousarray(image_array),
            _EMPTY_BLOCKWISE_MASK,
            False,
            max(1, int(block_size)),
        )

    def blockwise_minimum_masked(
        self, image: np.ndarray, mask: np.ndarray, block_size: int
    ) -> np.ndarray:
        image_array = np.asarray(image)
        if image_array.ndim not in (2, 3):
            return super().blockwise_minimum_masked(image_array, mask, block_size)
        mask_array = np.asarray(mask, dtype=np.bool_)
        if mask_array.shape != image_array.shape[:2]:
            raise ValueError(
                f"Blockwise minimum mask must match image spatial shape; got mask {mask_array.shape!r} for image {image_array.shape!r}."
            )
        return _blockwise_minimum_numba(
            np.ascontiguousarray(image_array),
            np.ascontiguousarray(mask_array),
            True,
            max(1, int(block_size)),
        )

    def erode_labeled_objects(
        self, labels: np.ndarray, footprint: np.ndarray
    ) -> np.ndarray:
        labels_array = np.asarray(labels)
        footprint_array = np.asarray(footprint, dtype=bool)
        if labels_array.ndim not in (2, 3) or footprint_array.ndim != labels_array.ndim:
            return super().erode_labeled_objects(labels_array, footprint_array)
        offsets = FootprintOffsetTable.from_footprint(
            footprint_array, dimension_policy=FOOTPRINT_OFFSET_2D_OR_3D_POLICY
        ).offsets
        return _erode_labeled_objects_numba(
            np.ascontiguousarray(labels_array), offsets
        ).astype(labels_array.dtype, copy=False)

    def local_maxima_by_label(
        self, image: np.ndarray, labels: np.ndarray, footprint: np.ndarray
    ) -> np.ndarray:
        image_array = np.ascontiguousarray(image)
        labels_array = np.ascontiguousarray(labels)
        footprint_offsets = FootprintOffsetTable.from_footprint(
            footprint, dimension_policy=FOOTPRINT_OFFSET_2D_POLICY
        )
        offset_distances = np.sum(
            footprint_offsets.offsets * footprint_offsets.offsets, axis=1
        )
        offset_order = np.argsort(offset_distances, kind="stable")
        return _local_maxima_by_label_numba(
            image_array,
            labels_array,
            np.ascontiguousarray(footprint_offsets.y_offsets[offset_order]),
            np.ascontiguousarray(footprint_offsets.x_offsets[offset_order]),
        )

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
        image_array = np.asarray(image)
        mask_array = np.asarray(mask, dtype=bool)
        if image_array.ndim != 2 or mask_array.ndim != 2:
            return self._smooth_image_for_declumping_planewise(
                image_array,
                mask_array,
                filter_size,
                declump_method=declump_method,
                suppress_size=suppress_size,
                min_diameter=min_diameter,
            )
        if image_array.shape != mask_array.shape:
            raise ValueError(
                f"Declumping smoothing mask must match the image shape; got mask {mask_array.shape!r} for image {image_array.shape!r}."
            )
        kernel = self.declumping_smoothing_kernel(
            filter_size,
            declump_method=declump_method,
            suppress_size=suppress_size,
            min_diameter=min_diameter,
        )
        if kernel.size == 0:
            return image_array
        if bool(np.all(mask_array)):
            return _smooth_image_for_declumping_full_mask_numba(
                np.ascontiguousarray(image_array), kernel
            )
        return _smooth_image_for_declumping_numba(
            np.ascontiguousarray(image_array), np.ascontiguousarray(mask_array), kernel
        )

    def _smooth_image_for_declumping_planewise(
        self,
        image: np.ndarray,
        mask: np.ndarray,
        filter_size: float,
        *,
        declump_method: CellProfilerDeclumpMethod,
        suppress_size: float | None,
        min_diameter: float | None,
    ) -> np.ndarray:
        if image.ndim < 2 or mask.ndim < 2:
            raise ValueError("Declumping smoothing requires at least two dimensions.")
        if image.shape != mask.shape:
            raise ValueError(
                f"Declumping smoothing mask must match the image shape; got mask {mask.shape!r} for image {image.shape!r}."
            )
        smoothed = np.empty_like(image)
        plane_count = int(np.prod(image.shape[:-2], dtype=np.int64))
        image_planes = image.reshape((plane_count, *image.shape[-2:]))
        mask_planes = mask.reshape((plane_count, *mask.shape[-2:]))
        target_planes = smoothed.reshape((plane_count, *image.shape[-2:]))
        for plane_index in range(plane_count):
            target_planes[plane_index] = self.smooth_image_for_declumping(
                image_planes[plane_index],
                mask_planes[plane_index],
                filter_size,
                declump_method=declump_method,
                suppress_size=suppress_size,
                min_diameter=min_diameter,
            )
        return smoothed

    def fill_labeled_holes(
        self,
        labels: np.ndarray,
        *,
        mask: np.ndarray | None = None,
        size_predicate: HolePredicate | None = None,
    ) -> np.ndarray:
        labels_array = np.asarray(labels)
        excluded_background = None
        if mask is not None:
            mask_array = np.asarray(mask, dtype=bool)
            if mask_array.shape != labels_array.shape:
                raise ValueError(
                    f"Hole-fill mask shape must match labels shape; got {mask_array.shape!r} for {labels_array.shape!r}."
                )
            excluded_background = (labels_array == 0) & ~mask_array
            labels_array = np.where(
                excluded_background,
                1,
                labels_array,
            )
        if labels_array.ndim != 2:
            filled = self._fill_labeled_holes_planewise(
                labels_array, size_predicate=size_predicate
            )
        else:
            filled = self._fill_labeled_holes_2d(
                labels_array, size_predicate=size_predicate
            )
        if excluded_background is not None and np.any(excluded_background):
            filled = filled.copy()
            filled[excluded_background] = 0
        return filled

    def _fill_labeled_holes_planewise(
        self, labels: np.ndarray, *, size_predicate: HolePredicate | None = None
    ) -> np.ndarray:
        if labels.ndim < 2:
            raise ValueError("Hole filling requires at least two dimensions.")
        filled = np.empty_like(labels)
        plane_count = int(np.prod(labels.shape[:-2], dtype=np.int64))
        source_planes = labels.reshape((plane_count, *labels.shape[-2:]))
        target_planes = filled.reshape((plane_count, *labels.shape[-2:]))
        for plane_index in range(plane_count):
            target_planes[plane_index] = self._fill_labeled_holes_2d(
                source_planes[plane_index], size_predicate=size_predicate
            )
        return filled

    def _fill_labeled_holes_2d(
        self, labels: np.ndarray, *, size_predicate: HolePredicate | None = None
    ) -> np.ndarray:
        return _cellprofiler_fill_labeled_holes_2d(
            labels,
            size_predicate=size_predicate,
        )

    def fill_labeled_holes_below_size(
        self, labels: np.ndarray, maximum_hole_size: int
    ) -> np.ndarray:
        labels_array = np.asarray(labels)
        if labels_array.dtype != np.bool_:
            return super().fill_labeled_holes_below_size(
                labels_array, maximum_hole_size
            )
        if labels_array.ndim != 2:
            return self._fill_labeled_holes_below_size_planewise(
                labels_array, maximum_hole_size
            )
        return self._fill_labeled_holes_below_size_2d(labels_array, maximum_hole_size)

    def _fill_labeled_holes_below_size_planewise(
        self, labels: np.ndarray, maximum_hole_size: int
    ) -> np.ndarray:
        if labels.ndim < 2:
            raise ValueError("Hole filling requires at least two dimensions.")
        filled = np.empty_like(labels)
        plane_count = int(np.prod(labels.shape[:-2], dtype=np.int64))
        source_planes = labels.reshape((plane_count, *labels.shape[-2:]))
        target_planes = filled.reshape((plane_count, *labels.shape[-2:]))
        for plane_index in range(plane_count):
            target_planes[plane_index] = self._fill_labeled_holes_below_size_2d(
                source_planes[plane_index], maximum_hole_size
            )
        return filled

    def _fill_labeled_holes_below_size_2d(
        self, labels: np.ndarray, maximum_hole_size: int
    ) -> np.ndarray:
        components, sizes, touches_border, component_count = (
            _background_components_2d_numba(np.ascontiguousarray(labels))
        )
        fill_flags = _hole_fill_flags_below_size_numba(
            sizes, touches_border, component_count, int(maximum_hole_size)
        )
        return _fill_binary_holes_from_components_numba(
            np.ascontiguousarray(labels), components, fill_flags
        )

    def shrink_components_to_seed_points(self, mask: np.ndarray) -> np.ndarray:
        mask_array = np.asarray(mask, dtype=bool)
        if mask_array.ndim != 2:
            raise NotImplementedError(
                "Numba morphology backend currently supports 2-D seed shrinking."
            )
        return _binary_shrink_2d_numba(
            np.ascontiguousarray(mask_array),
            _binary_shrink_table_stack(),
            -1,
        )

    def declumping_seed_points(
        self,
        image: np.ndarray,
        labels: np.ndarray,
        footprint: np.ndarray,
        image_resize_factor: float,
    ) -> np.ndarray:
        image_array = np.asarray(image)
        labels_array = np.asarray(labels)
        if image_array.ndim != 2 or labels_array.ndim != 2:
            return self._declumping_seed_points_planewise(
                image_array, labels_array, footprint, image_resize_factor
            )
        if image_array.shape != labels_array.shape:
            raise ValueError(
                "image and labels must have identical shapes for declumping seed extraction"
            )
        if float(image_resize_factor) != 1.0:
            return super().declumping_seed_points(
                image_array, labels_array, footprint, image_resize_factor
            )
        maxima = self.local_maxima_by_label(image_array, labels_array, footprint)
        maxima[np.asarray(image_array) <= 0] = 0
        return self.shrink_components_to_seed_points(maxima)

    def _declumping_seed_points_planewise(
        self,
        image: np.ndarray,
        labels: np.ndarray,
        footprint: np.ndarray,
        image_resize_factor: float,
    ) -> np.ndarray:
        if image.ndim < 2 or labels.ndim < 2:
            raise ValueError(
                "Declumping seed extraction requires at least two dimensions."
            )
        if image.shape != labels.shape:
            raise ValueError(
                "image and labels must have identical shapes for declumping seed extraction"
            )
        seeds = np.empty(labels.shape, dtype=bool)
        plane_count = int(np.prod(labels.shape[:-2], dtype=np.int64))
        image_planes = image.reshape((plane_count, *image.shape[-2:]))
        label_planes = labels.reshape((plane_count, *labels.shape[-2:]))
        seed_planes = seeds.reshape((plane_count, *labels.shape[-2:]))
        for plane_index in range(plane_count):
            seed_planes[plane_index] = self.declumping_seed_points(
                image_planes[plane_index],
                label_planes[plane_index],
                footprint,
                image_resize_factor,
            )
        return seeds

    def relabel_sequential(self, labels: np.ndarray) -> tuple[np.ndarray, int]:
        labels_array = np.asarray(labels)
        label_dtype = (
            labels_array.dtype
            if np.issubdtype(labels_array.dtype, np.integer)
            else np.dtype(np.int64)
        )
        if labels_array.ndim != 2:
            return super().relabel_sequential(labels_array)
        return _relabel_sequential_numba(
            np.ascontiguousarray(labels_array, dtype=label_dtype)
        )


_EMPTY_BLOCKWISE_MASK = np.empty((0, 0), dtype=np.bool_)


@njit(cache=True)
def _blockwise_minimum_numba(
    image: np.ndarray, mask: np.ndarray, has_mask: bool, block_size: int
) -> np.ndarray:
    height = image.shape[0]
    width = image.shape[1]
    row_blocks = max(1, int(np.floor(float(height) / float(block_size))))
    column_blocks = max(1, int(np.floor(float(width) / float(block_size))))
    label_count = row_blocks * column_blocks
    output = np.zeros(image.shape, dtype=image.dtype)
    if image.ndim == 2:
        minima = np.empty(label_count, dtype=image.dtype)
        has_value = np.zeros(label_count, dtype=np.bool_)
        for row in range(row_blocks):
            y_start = int(np.ceil(float(row * height) / float(row_blocks)))
            y_stop = int(np.ceil(float((row + 1) * height) / float(row_blocks)))
            for column in range(column_blocks):
                x_start = int(np.ceil(float(column * width) / float(column_blocks)))
                x_stop = int(
                    np.ceil(float((column + 1) * width) / float(column_blocks))
                )
                label = row * column_blocks + column
                for y in range(y_start, y_stop):
                    for x in range(x_start, x_stop):
                        if has_mask and (not mask[y, x]):
                            continue
                        value = image[y, x]
                        if not has_value[label] or value < minima[label]:
                            minima[label] = value
                            has_value[label] = True
                if has_value[label]:
                    value = minima[label]
                    for y in range(y_start, y_stop):
                        for x in range(x_start, x_stop):
                            if not has_mask or mask[y, x]:
                                output[y, x] = value
        return output
    channel_count = image.shape[2]
    minima = np.empty((label_count, channel_count), dtype=image.dtype)
    has_value = np.zeros(label_count, dtype=np.bool_)
    for row in range(row_blocks):
        y_start = int(np.ceil(float(row * height) / float(row_blocks)))
        y_stop = int(np.ceil(float((row + 1) * height) / float(row_blocks)))
        for column in range(column_blocks):
            x_start = int(np.ceil(float(column * width) / float(column_blocks)))
            x_stop = int(np.ceil(float((column + 1) * width) / float(column_blocks)))
            label = row * column_blocks + column
            for y in range(y_start, y_stop):
                for x in range(x_start, x_stop):
                    if has_mask and (not mask[y, x]):
                        continue
                    if not has_value[label]:
                        for channel in range(channel_count):
                            minima[label, channel] = image[y, x, channel]
                        has_value[label] = True
                    else:
                        for channel in range(channel_count):
                            value = image[y, x, channel]
                            if value < minima[label, channel]:
                                minima[label, channel] = value
            if has_value[label]:
                for y in range(y_start, y_stop):
                    for x in range(x_start, x_stop):
                        if not has_mask or mask[y, x]:
                            for channel in range(channel_count):
                                output[y, x, channel] = minima[label, channel]
    return output


@njit(cache=True)
def _erode_labeled_objects_numba(labels: np.ndarray, offsets: np.ndarray) -> np.ndarray:
    output = np.zeros(labels.shape, dtype=labels.dtype)
    if labels.ndim == 2:
        height, width = labels.shape
        for y in range(height):
            for x in range(width):
                label = labels[y, x]
                if label == 0:
                    continue
                keep = True
                for offset_index in range(offsets.shape[0]):
                    yy = y + offsets[offset_index, 0]
                    xx = x + offsets[offset_index, 1]
                    if yy < 0 or xx < 0 or yy >= height or (xx >= width):
                        continue
                    if labels[yy, xx] != label:
                        keep = False
                        break
                if keep:
                    output[y, x] = label
        return output
    z_size, y_size, x_size = labels.shape
    for z in range(z_size):
        for y in range(y_size):
            for x in range(x_size):
                label = labels[z, y, x]
                if label == 0:
                    continue
                keep = True
                for offset_index in range(offsets.shape[0]):
                    zz = z + offsets[offset_index, 0]
                    yy = y + offsets[offset_index, 1]
                    xx = x + offsets[offset_index, 2]
                    if (
                        zz < 0
                        or yy < 0
                        or xx < 0
                        or (zz >= z_size)
                        or (yy >= y_size)
                        or (xx >= x_size)
                    ):
                        continue
                    if labels[zz, yy, xx] != label:
                        keep = False
                        break
                if keep:
                    output[z, y, x] = label
    return output


@lru_cache(maxsize=1)
def _binary_shrink_table_stack() -> np.ndarray:
    binary_shrink = BinaryShrinkPatternAlgebra
    erode_table = np.array(
        [
            binary_shrink.pattern_center(index)
            and binary_shrink.component_count(index & ~16) != 1
            for index in range(512)
        ],
        dtype=np.bool_,
    )
    erode_table[binary_shrink.index_of(np.ones((3, 3), dtype=bool))] = True
    tables = (
        erode_table
        | binary_shrink.make_table(
            False,
            np.array([[0, 0, 0], [1, 1, 0], [0, 0, 0]], dtype=bool),
            np.array([[0, 0, 0], [1, 1, 1], [0, 0, 0]], dtype=bool),
        )
        & binary_shrink.make_table(
            False,
            np.array([[1, 0, 0], [0, 1, 0], [0, 0, 0]], dtype=bool),
            np.array([[1, 0, 0], [0, 1, 1], [0, 1, 1]], dtype=bool),
        ),
        erode_table
        | binary_shrink.make_table(
            False,
            np.array([[0, 1, 0], [0, 1, 0], [0, 0, 0]], dtype=bool),
            np.array([[0, 1, 0], [0, 1, 0], [0, 1, 0]], dtype=bool),
        )
        & binary_shrink.make_table(
            False,
            np.array([[0, 0, 1], [0, 1, 0], [0, 0, 0]], dtype=bool),
            np.array([[0, 0, 1], [1, 1, 0], [1, 1, 0]], dtype=bool),
        ),
        erode_table
        | binary_shrink.make_table(
            False,
            np.array([[0, 0, 0], [0, 1, 1], [0, 0, 0]], dtype=bool),
            np.array([[0, 0, 0], [1, 1, 1], [0, 0, 0]], dtype=bool),
        )
        & binary_shrink.make_table(
            False,
            np.array([[0, 0, 0], [0, 1, 0], [0, 0, 1]], dtype=bool),
            np.array([[1, 1, 0], [1, 1, 0], [0, 0, 1]], dtype=bool),
        ),
        erode_table
        | binary_shrink.make_table(
            False,
            np.array([[0, 0, 0], [0, 1, 0], [0, 1, 0]], dtype=bool),
            np.array([[0, 1, 0], [0, 1, 0], [0, 1, 0]], dtype=bool),
        )
        & binary_shrink.make_table(
            False,
            np.array([[0, 0, 0], [0, 1, 0], [1, 0, 0]], dtype=bool),
            np.array([[0, 1, 1], [0, 1, 1], [1, 0, 0]], dtype=bool),
        ),
    )
    return np.ascontiguousarray(np.stack(tables), dtype=np.bool_)


@njit(cache=True)
def _grayscale_morphology_2d_numba(
    image: np.ndarray,
    offset_rows: np.ndarray,
    offset_cols: np.ndarray,
    first_pass_is_dilation: bool,
) -> np.ndarray:
    height, width = image.shape
    intermediate = np.empty_like(image)
    output = np.empty_like(image)
    footprint_size = offset_rows.size
    for row in range(height):
        for col in range(width):
            best = image[
                _reflect_index_1d(row + int(offset_rows[0]), height),
                _reflect_index_1d(col + int(offset_cols[0]), width),
            ]
            for offset_index in range(1, footprint_size):
                value = image[
                    _reflect_index_1d(row + int(offset_rows[offset_index]), height),
                    _reflect_index_1d(col + int(offset_cols[offset_index]), width),
                ]
                if (
                    first_pass_is_dilation
                    and value > best
                    or (not first_pass_is_dilation and value < best)
                ):
                    best = value
            intermediate[row, col] = best
    for row in range(height):
        for col in range(width):
            best = intermediate[
                _reflect_index_1d(row + int(offset_rows[0]), height),
                _reflect_index_1d(col + int(offset_cols[0]), width),
            ]
            for offset_index in range(1, footprint_size):
                value = intermediate[
                    _reflect_index_1d(row + int(offset_rows[offset_index]), height),
                    _reflect_index_1d(col + int(offset_cols[offset_index]), width),
                ]
                if (
                    first_pass_is_dilation
                    and value < best
                    or (not first_pass_is_dilation and value > best)
                ):
                    best = value
            output[row, col] = best
    return output


@njit(cache=True)
def _reflect_index_1d(index: int, size: int) -> int:
    if size <= 1:
        return 0
    reflected = index
    while reflected < 0 or reflected >= size:
        if reflected < 0:
            reflected = -reflected - 1
        else:
            reflected = 2 * size - reflected - 1
    return reflected


@njit(cache=True)
def _local_maxima_by_label_numba(
    image: np.ndarray, labels: np.ndarray, offset_y: np.ndarray, offset_x: np.ndarray
) -> np.ndarray:
    height, width = image.shape
    maxima = np.zeros((height, width), dtype=np.bool_)
    for y in range(height):
        for x in range(width):
            label = labels[y, x]
            if label <= 0:
                continue
            current = image[y, x]
            max_value = -np.inf
            for offset_index in range(offset_y.size):
                neighbor_y = y + offset_y[offset_index]
                neighbor_x = x + offset_x[offset_index]
                if (
                    neighbor_y < 0
                    or neighbor_y >= height
                    or neighbor_x < 0
                    or (neighbor_x >= width)
                ):
                    continue
                if labels[neighbor_y, neighbor_x] != label:
                    continue
                value = image[neighbor_y, neighbor_x]
                if value > current:
                    max_value = value
                    break
                if value > max_value:
                    max_value = value
            maxima[y, x] = current == max_value
    return maxima


@njit(cache=True)
def _smooth_image_for_declumping_numba(
    image: np.ndarray, mask: np.ndarray, kernel: np.ndarray
) -> np.ndarray:
    height, width = image.shape
    radius = kernel.size // 2
    edge_vertical = np.empty((height, width), dtype=np.float64)
    # scipy.ndimage.convolve1d preserves the input dtype after each axis.
    # Rounding only the final quotient can change one-pixel maxima and hence
    # CellProfiler declumping topology even when the arrays are allclose.
    image_vertical = np.empty_like(image)
    edge_array = np.empty((height, width), dtype=np.float64)
    smoothed_image = np.empty_like(image)
    for y in range(height):
        for x in range(width):
            edge_sum = 0.0
            image_sum = 0.0
            for kernel_index in range(kernel.size):
                iy = y + kernel_index - radius
                if iy < 0 or iy >= height:
                    continue
                kernel_value = kernel[kernel_index]
                if mask[iy, x]:
                    edge_sum += kernel_value
                    image_sum += float(image[iy, x]) * kernel_value
            edge_vertical[y, x] = edge_sum
            image_vertical[y, x] = image_sum
    for y in range(height):
        for x in range(width):
            edge_sum = 0.0
            image_sum = 0.0
            for kernel_index in range(kernel.size):
                ix = x + kernel_index - radius
                if ix < 0 or ix >= width:
                    continue
                kernel_value = kernel[kernel_index]
                edge_sum += edge_vertical[y, ix] * kernel_value
                image_sum += image_vertical[y, ix] * kernel_value
            edge_array[y, x] = edge_sum
            smoothed_image[y, x] = image_sum
    output = np.empty_like(image)
    for y in range(height):
        for x in range(width):
            if mask[y, x]:
                edge_value = edge_array[y, x]
                if edge_value != 0.0:
                    output[y, x] = smoothed_image[y, x] / edge_value
                else:
                    output[y, x] = image[y, x]
            else:
                output[y, x] = 0
    return output


@njit(cache=True, fastmath=True)
def _smooth_image_for_declumping_full_mask_numba(
    image: np.ndarray, kernel: np.ndarray
) -> np.ndarray:
    height, width = image.shape
    radius = kernel.size // 2
    kernel_size = kernel.size
    edge_y = np.empty(height, dtype=np.float64)
    edge_x = np.empty(width, dtype=np.float64)
    image_vertical = np.empty_like(image)
    for y in range(height):
        edge_sum = 0.0
        for kernel_index in range(kernel.size):
            iy = y + kernel_index - radius
            if iy >= 0 and iy < height:
                edge_sum += kernel[kernel_index]
        edge_y[y] = edge_sum
    for x in range(width):
        edge_sum = 0.0
        for kernel_index in range(kernel.size):
            ix = x + kernel_index - radius
            if ix >= 0 and ix < width:
                edge_sum += kernel[kernel_index]
        edge_x[x] = edge_sum
    full_y_start = radius
    full_y_stop = height - radius
    full_x_start = radius
    full_x_stop = width - radius
    for y in range(height):
        if y >= full_y_start and y < full_y_stop:
            y0 = y - radius
            for x in range(width):
                image_sum = 0.0
                for kernel_index in range(kernel_size):
                    image_sum += (
                        float(image[y0 + kernel_index, x]) * kernel[kernel_index]
                    )
                image_vertical[y, x] = image_sum
        else:
            for x in range(width):
                image_sum = 0.0
                for kernel_index in range(kernel_size):
                    iy = y + kernel_index - radius
                    if iy < 0 or iy >= height:
                        continue
                    image_sum += float(image[iy, x]) * kernel[kernel_index]
                image_vertical[y, x] = image_sum
    smoothed_image = np.empty_like(image)
    for y in range(height):
        for x in range(full_x_start):
            image_sum = 0.0
            for kernel_index in range(kernel_size):
                ix = x + kernel_index - radius
                if ix < 0 or ix >= width:
                    continue
                image_sum += image_vertical[y, ix] * kernel[kernel_index]
            smoothed_image[y, x] = image_sum
        for x in range(full_x_start, full_x_stop):
            x0 = x - radius
            image_sum = 0.0
            for kernel_index in range(kernel_size):
                image_sum += image_vertical[y, x0 + kernel_index] * kernel[kernel_index]
            smoothed_image[y, x] = image_sum
        for x in range(full_x_stop, width):
            image_sum = 0.0
            for kernel_index in range(kernel_size):
                ix = x + kernel_index - radius
                if ix < 0 or ix >= width:
                    continue
                image_sum += image_vertical[y, ix] * kernel[kernel_index]
            smoothed_image[y, x] = image_sum
    output = np.empty_like(image)
    for y in range(height):
        for x in range(width):
            edge_value = edge_y[y] * edge_x[x]
            if edge_value != 0.0:
                output[y, x] = smoothed_image[y, x] / edge_value
            else:
                output[y, x] = image[y, x]
    return output


@njit(cache=True)
def _foreground_components_2d_numba(mask: np.ndarray) -> tuple[np.ndarray, int]:
    height, width = mask.shape
    capacity = height * width
    labels = np.zeros((height, width), dtype=np.int32)
    queue_y = np.empty(capacity, dtype=np.int64)
    queue_x = np.empty(capacity, dtype=np.int64)
    component_count = 0
    for start_y in range(height):
        for start_x in range(width):
            if not mask[start_y, start_x] or labels[start_y, start_x] != 0:
                continue
            component_count += 1
            head = 0
            tail = 1
            queue_y[0] = start_y
            queue_x[0] = start_x
            labels[start_y, start_x] = component_count
            while head < tail:
                y = queue_y[head]
                x = queue_x[head]
                head += 1
                for dy in range(-1, 2):
                    ny = y + dy
                    if ny < 0 or ny >= height:
                        continue
                    for dx in range(-1, 2):
                        if dy == 0 and dx == 0:
                            continue
                        nx = x + dx
                        if nx < 0 or nx >= width:
                            continue
                        if not mask[ny, nx] or labels[ny, nx] != 0:
                            continue
                        labels[ny, nx] = component_count
                        queue_y[tail] = ny
                        queue_x[tail] = nx
                        tail += 1
    return (labels, component_count)


@njit(cache=True)
def _background_components_2d_numba(
    labels: np.ndarray,
) -> tuple[np.ndarray, np.ndarray, np.ndarray, int]:
    height, width = labels.shape
    capacity = height * width
    components = np.zeros((height, width), dtype=np.int32)
    sizes = np.zeros(capacity + 1, dtype=np.int64)
    touches_border = np.zeros(capacity + 1, dtype=np.bool_)
    queue_y = np.empty(capacity, dtype=np.int64)
    queue_x = np.empty(capacity, dtype=np.int64)
    component_count = 0
    for start_y in range(height):
        for start_x in range(width):
            if labels[start_y, start_x] != 0 or components[start_y, start_x] != 0:
                continue
            component_count += 1
            head = 0
            tail = 1
            queue_y[0] = start_y
            queue_x[0] = start_x
            components[start_y, start_x] = component_count
            while head < tail:
                y = queue_y[head]
                x = queue_x[head]
                head += 1
                sizes[component_count] += 1
                if y == 0 or y == height - 1 or x == 0 or (x == width - 1):
                    touches_border[component_count] = True
                if y > 0 and labels[y - 1, x] == 0 and (components[y - 1, x] == 0):
                    components[y - 1, x] = component_count
                    queue_y[tail] = y - 1
                    queue_x[tail] = x
                    tail += 1
                if (
                    y + 1 < height
                    and labels[y + 1, x] == 0
                    and (components[y + 1, x] == 0)
                ):
                    components[y + 1, x] = component_count
                    queue_y[tail] = y + 1
                    queue_x[tail] = x
                    tail += 1
                if x > 0 and labels[y, x - 1] == 0 and (components[y, x - 1] == 0):
                    components[y, x - 1] = component_count
                    queue_y[tail] = y
                    queue_x[tail] = x - 1
                    tail += 1
                if (
                    x + 1 < width
                    and labels[y, x + 1] == 0
                    and (components[y, x + 1] == 0)
                ):
                    components[y, x + 1] = component_count
                    queue_y[tail] = y
                    queue_x[tail] = x + 1
                    tail += 1
    return (components, sizes, touches_border, component_count)


@njit(cache=True)
def _hole_fill_flags_below_size_numba(
    sizes: np.ndarray,
    touches_border: np.ndarray,
    component_count: int,
    maximum_hole_size: int,
) -> np.ndarray:
    fill_flags = np.zeros(component_count + 1, dtype=np.bool_)
    for component_id in range(1, component_count + 1):
        fill_flags[component_id] = (
            not touches_border[component_id] and sizes[component_id] < maximum_hole_size
        )
    return fill_flags


@njit(cache=True)
def _fill_binary_holes_from_components_numba(
    labels: np.ndarray, components: np.ndarray, fill_flags: np.ndarray
) -> np.ndarray:
    height, width = labels.shape
    has_fillable_component = False
    for component in range(fill_flags.size):
        if fill_flags[component]:
            has_fillable_component = True
            break
    if not has_fillable_component:
        return labels
    output = labels.copy()
    for y in range(height):
        for x in range(width):
            component = components[y, x]
            if component > 0 and fill_flags[component]:
                output[y, x] = True
    return output


@njit(cache=True)
def _binary_shrink_2d_numba(
    image: np.ndarray,
    tables: np.ndarray,
    maximum_iterations: int,
) -> np.ndarray:
    height, width = image.shape
    current = np.zeros((height + 2, width + 2), dtype=image.dtype)
    capacity = height * width
    coords_y = np.empty(capacity, dtype=np.int64)
    coords_x = np.empty(capacity, dtype=np.int64)
    removed_y = np.empty(capacity, dtype=np.int64)
    removed_x = np.empty(capacity, dtype=np.int64)
    count = 0
    for y in range(height):
        for x in range(width):
            if image[y, x] == 0:
                continue
            padded_y = y + 1
            padded_x = x + 1
            current[padded_y, padded_x] = image[y, x]
            coords_y[count] = padded_y
            coords_x[count] = padded_x
            count += 1
    iterations = count if maximum_iterations < 0 else min(count, maximum_iterations)
    # A deletion only changes the eight neighboring patterns. Keep their bits
    # within this invocation instead of rebuilding every surviving neighborhood
    # in each of the four ordered subpasses.
    patterns = np.zeros(current.shape, dtype=np.uint16)
    if iterations:
        for coord_index in range(count):
            y = coords_y[coord_index]
            x = coords_x[coord_index]
            center_value = current[y, x]
            pattern_index = 0
            bit = 1
            for dy in range(-1, 2):
                for dx in range(-1, 2):
                    if current[y + dy, x + dx] == center_value:
                        pattern_index += bit
                    bit <<= 1
            patterns[y, x] = pattern_index
    for _iteration in range(iterations):
        pixel_count = count
        for table_index in range(4):
            table = tables[table_index]
            new_count = 0
            removed_count = 0
            for coord_index in range(count):
                y = coords_y[coord_index]
                x = coords_x[coord_index]
                if table[patterns[y, x]]:
                    coords_y[new_count] = y
                    coords_x[new_count] = x
                    new_count += 1
                else:
                    removed_y[removed_count] = y
                    removed_x[removed_count] = x
                    removed_count += 1
            for removed_index in range(removed_count):
                y = removed_y[removed_index]
                x = removed_x[removed_index]
                center_value = current[y, x]
                current[y, x] = 0
                for dy in range(-1, 2):
                    for dx in range(-1, 2):
                        if current[y + dy, x + dx] == center_value:
                            bit = 1 << ((1 - dy) * 3 + (1 - dx))
                            patterns[y + dy, x + dx] &= 511 ^ bit
            count = new_count
        if count == pixel_count:
            break
    output = np.zeros((height, width), dtype=image.dtype)
    for coord_index in range(count):
        y = coords_y[coord_index]
        x = coords_x[coord_index]
        output[y - 1, x - 1] = current[y, x]
    return output


@njit(cache=True)
def _relabel_sequential_flat_numba(labels: np.ndarray) -> tuple[np.ndarray, int]:
    max_label = 0
    for index in range(labels.size):
        label = labels[index]
        if label > max_label:
            max_label = label
    if max_label <= 0:
        return (np.zeros(labels.shape, dtype=np.int32), 0)
    present = np.zeros(max_label + 1, dtype=np.bool_)
    for index in range(labels.size):
        label = labels[index]
        if label > 0:
            present[label] = True
    mapping = np.zeros(max_label + 1, dtype=np.int32)
    count = 0
    for label in range(1, max_label + 1):
        if present[label]:
            count += 1
            mapping[label] = count
    output = np.zeros(labels.shape, dtype=np.int32)
    for index in range(labels.size):
        label = labels[index]
        if label > 0:
            output[index] = mapping[label]
    return (output, count)


@njit(cache=True)
def _relabel_sequential_numba(labels: np.ndarray) -> tuple[np.ndarray, int]:
    height, width = labels.shape
    flat_output, count = _relabel_sequential_flat_numba(labels.reshape(height * width))
    return (flat_output.reshape((height, width)), count)
