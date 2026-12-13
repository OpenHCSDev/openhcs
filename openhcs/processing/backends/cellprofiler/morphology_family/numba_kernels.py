from __future__ import annotations


import numpy as np
from arraypipe.payload.array_shapes import apply_over_trailing_spatial_axes
from arraypipe.util.numba_runtime import NUMBA_FLOAT_DTYPES

from openhcs.processing.backends.cellprofiler.morphology_family import morphology_label_filters_numba as morphology_label_filters_numba
from openhcs.processing.backends.cellprofiler.morphology_family.morphology_convex_hull_numba import _convex_hull_image_numba
from openhcs.processing.backends.cellprofiler.morphology_family.morphology_footprints import (
    FOOTPRINT_OFFSET_2D_OR_3D_POLICY,
    FOOTPRINT_OFFSET_2D_POLICY,
    FootprintOffsetTable,
)
from openhcs.processing.backends.cellprofiler.morphology_family.morphology_hole_filling import _cellprofiler_fill_labeled_holes_2d
from openhcs.processing.backends.cellprofiler.morphology_family.morphology_scipy_backend import NumpyMorphologyBackendStrategy
from openhcs.processing.backends.cellprofiler.morphology_family.morphology_types import (
    CellProfilerDeclumpMethod,
    HolePredicate,
)
from openhcs.processing.backends.cellprofiler.morphology_family.numba_binary_morphology_kernels import (
    _background_components_2d_numba,
    _binary_shrink_2d_numba,
    _binary_shrink_table_stack,
    _fill_binary_holes_from_components_numba,
    _foreground_components_2d_numba,
    _hole_fill_flags_below_size_numba,
)
from openhcs.processing.backends.cellprofiler.morphology_family.numba_kernel_primitives import (
    _blockwise_minimum_numba,
    _erode_labeled_objects_numba,
    _grayscale_morphology_2d_numba,
    _local_maxima_by_label_numba,
    _relabel_sequential_numba,
    _smooth_image_for_declumping_full_mask_numba,
    _smooth_image_for_declumping_numba,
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
