from __future__ import annotations

from abc import ABC, abstractmethod
from collections.abc import Callable
from dataclasses import dataclass
from enum import Enum
from functools import lru_cache
from typing import ClassVar

import numpy as np
from metaclass_registry import AutoRegisterMeta

from openhcs.constants.constants import MemoryType
from openhcs.core.payload.image_shapes import apply_over_trailing_spatial_axes
from openhcs.processing.backends.cellprofiler.morphology_family.morphology_connected_components_numba import equal_value_components_numba
from openhcs.processing.backends.cellprofiler.shared._backend import (
    DEFAULT_CELLPROFILER_BACKEND_SELECTION,
    BackendProviderInput,
    CellProfilerBackendProvider,
    CellProfilerBackendStrategyMixin,
    NativeNumpyBackend,
    NumbaNumpyDefaultBackend,
)
from openhcs.utils.numba_runtime import NUMBA_FLOAT_DTYPES, njit

HolePredicate = Callable[[int, bool], bool]


ConnectivityStructureBuilder = Callable[[int], np.ndarray]


LabelBoundingBox = tuple[int, tuple[slice, ...]]


LabelBoundingBoxes = list[LabelBoundingBox]


SCIPY_CONSTANT_BOUNDARY_MODE = "constant"


SPARSE_CUBIC_BOOLEAN_RESAMPLE_RADIUS = 2.0


class ConnectedComponentConnectivity(ABC, metaclass=AutoRegisterMeta):
    """Registered structuring-element policy for connected components."""

    __registry_key__ = "connectivity"
    __skip_if_no_key__ = True
    connectivity: ClassVar[int | None] = None
    structure_builder: ClassVar[ConnectivityStructureBuilder | None] = None

    @classmethod
    def for_connectivity(cls, connectivity: int) -> ConnectedComponentConnectivity:
        strategy_type = cls.__registry__.get(connectivity)
        if strategy_type is None:
            raise ValueError(
                f"Unsupported connected-component connectivity: {connectivity}"
            )
        return strategy_type()

    def __init_subclass__(cls, **kwargs: object) -> None:
        super().__init_subclass__(**kwargs)
        if cls.connectivity is not None and cls.structure_builder is None:
            raise TypeError(
                f"{cls.__name__} must declare structure_builder for connectivity"
            )

    def structure(self, ndim: int) -> np.ndarray:
        structure_builder = type(self).structure_builder
        if structure_builder is None:
            raise TypeError(f"{type(self).__name__} cannot build connectivity")
        return structure_builder(ndim)


class CellProfilerDeclumpMethod(Enum):
    """Typed declumping modes that affect morphology backend geometry."""

    INTENSITY = "intensity"
    SHAPE = "shape"


@dataclass(frozen=True)
class SparseBooleanCubicMapCoordinatesThreshold:
    """Sparse evaluator for thresholded cubic boolean coordinate resampling."""

    source: np.ndarray
    target_shape: tuple[int, int]
    divisor: float
    threshold: float = 0.5

    def execute(self) -> np.ndarray:
        """Return the thresholded cubic-resampled boolean image."""
        from scipy import ndimage as ndi

        source_array = np.asarray(self.source, dtype=bool)
        points = np.argwhere(source_array)
        if points.size == 0:
            return np.zeros(self.target_shape, dtype=bool)
        radius = SPARSE_CUBIC_BOOLEAN_RESAMPLE_RADIUS
        window_diameter = int(np.ceil(radius * 2.0 * float(self.divisor))) + 3
        dense_area = int(self.target_shape[0]) * int(self.target_shape[1])
        sparse_area = int(points.shape[0]) * window_diameter * window_diameter
        if sparse_area >= dense_area:
            coordinates = _declumping_resize_coordinates(
                self.target_shape, self.divisor
            )
            return (
                ndi.map_coordinates(source_array.astype(float), coordinates)
                > self.threshold
            )
        coefficients = ndi.spline_filter(source_array.astype(float), order=3)
        output = np.zeros(self.target_shape, dtype=bool)
        for source_y, source_x in points:
            self._evaluate_source_window(
                output, coefficients, int(source_y), int(source_x), radius
            )
        return output

    def _evaluate_source_window(
        self,
        output: np.ndarray,
        coefficients: np.ndarray,
        source_y: int,
        source_x: int,
        radius: float,
    ) -> None:
        """Evaluate one sparse source point's affected target window."""
        from scipy import ndimage as ndi

        y_start = max(0, int(np.floor((float(source_y) - radius) * self.divisor)))
        y_stop = min(
            self.target_shape[0],
            int(np.ceil((float(source_y) + radius) * self.divisor)) + 1,
        )
        x_start = max(0, int(np.floor((float(source_x) - radius) * self.divisor)))
        x_stop = min(
            self.target_shape[1],
            int(np.ceil((float(source_x) + radius) * self.divisor)) + 1,
        )
        if y_start >= y_stop or x_start >= x_stop:
            return
        coordinates = _declumping_resize_coordinates(
            (y_stop - y_start, x_stop - x_start), self.divisor
        )
        y_coordinates = coordinates[0] + float(y_start) / self.divisor
        x_coordinates = coordinates[1] + float(x_start) / self.divisor
        output[y_start:y_stop, x_start:x_stop] |= (
            ndi.map_coordinates(
                coefficients, (y_coordinates, x_coordinates), prefilter=False
            )
            > self.threshold
        )


class MorphologyBackendStrategy(
    CellProfilerBackendStrategyMixin,
    metaclass=AutoRegisterMeta,
):
    """Nominal morphology operations keyed by OpenHCS memory type."""


    @classmethod
    def for_memory_type(
        cls,
        memory_type: MemoryType = MemoryType.NUMPY,
        *,
        backend_provider: BackendProviderInput = DEFAULT_CELLPROFILER_BACKEND_SELECTION,
        prefer_centrosome: bool = False,
    ) -> MorphologyBackendStrategy:
        if prefer_centrosome:
            if backend_provider not in (
                DEFAULT_CELLPROFILER_BACKEND_SELECTION,
                CellProfilerBackendProvider.CENTROSOME,
            ):
                raise ValueError(
                    f"prefer_centrosome=True conflicts with explicit backend_provider={backend_provider!r}"
                )
            backend_provider = CellProfilerBackendProvider.CENTROSOME
        return super().for_memory_type(memory_type, backend_provider=backend_provider)

    @classmethod
    def for_callable(
        cls,
        func: object,
        *,
        backend_provider: BackendProviderInput = DEFAULT_CELLPROFILER_BACKEND_SELECTION,
        prefer_centrosome: bool = False,
    ) -> MorphologyBackendStrategy:
        if prefer_centrosome:
            if backend_provider not in (
                DEFAULT_CELLPROFILER_BACKEND_SELECTION,
                CellProfilerBackendProvider.CENTROSOME,
            ):
                raise ValueError(
                    f"prefer_centrosome=True conflicts with explicit backend_provider={backend_provider!r}"
                )
            backend_provider = CellProfilerBackendProvider.CENTROSOME
        return super().for_callable(func, backend_provider=backend_provider)

    @abstractmethod
    def connected_components(
        self, mask: np.ndarray, *, connectivity: int = 2
    ) -> tuple[np.ndarray, int]:
        """Label foreground components in a binary 2-D mask."""

    @abstractmethod
    def label_equal_values(self, values: np.ndarray) -> np.ndarray:
        """Label equal nonzero values with full trailing spatial connectivity."""

    @abstractmethod
    def disk_footprint(self, radius: float) -> np.ndarray:
        """Return a 2-D disk footprint."""

    @abstractmethod
    def declumping_suppression_footprint(
        self,
        suppress_size: float,
        *,
        min_diameter: float,
        declump_method: CellProfilerDeclumpMethod,
    ) -> np.ndarray:
        """Return the local-maxima suppression footprint for declumping."""

    @abstractmethod
    def grayscale_opening(self, image: np.ndarray, footprint: np.ndarray) -> np.ndarray:
        """Return grayscale morphological opening for a 2-D image."""

    @abstractmethod
    def grayscale_closing(self, image: np.ndarray, footprint: np.ndarray) -> np.ndarray:
        """Return grayscale morphological closing for a 2-D image."""

    @abstractmethod
    def erode_labeled_objects(
        self, labels: np.ndarray, footprint: np.ndarray
    ) -> np.ndarray:
        """Erode labeled objects while preserving label identities."""

    @abstractmethod
    def block_labels(
        self, image_shape: tuple[int, int], block_size: int
    ) -> tuple[np.ndarray, np.ndarray]:
        """Partition a 2-D plane into square block labels."""

    @abstractmethod
    def blockwise_minimum(
        self, image: np.ndarray, block_size: int
    ) -> np.ndarray:
        """Broadcast the unmasked minimum of each CellProfiler block to its pixels."""

    @abstractmethod
    def blockwise_minimum_masked(
        self, image: np.ndarray, mask: np.ndarray, block_size: int
    ) -> np.ndarray:
        """Broadcast the masked minimum of each CellProfiler block to its pixels."""

    @abstractmethod
    def fix_labeled_result(self, values: np.ndarray) -> np.ndarray:
        """Normalize scipy.ndimage labeled reductions to an ndarray."""

    @abstractmethod
    def fill_labeled_holes(
        self,
        labels: np.ndarray,
        *,
        mask: np.ndarray | None = None,
        size_predicate: HolePredicate | None = None,
    ) -> np.ndarray:
        """Fill enclosed background components."""

    @abstractmethod
    def fill_labeled_holes_below_size(
        self, labels: np.ndarray, maximum_hole_size: int
    ) -> np.ndarray:
        """Fill enclosed background components smaller than a size limit."""

    @abstractmethod
    def local_maxima_by_label(
        self, image: np.ndarray, labels: np.ndarray, footprint: np.ndarray
    ) -> np.ndarray:
        """Find local maxima independently within each positive label."""

    @abstractmethod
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
        """Smooth an image using CP's mask-corrected declumping convention."""

    def declumping_smoothing_kernel(
        self,
        filter_size: float,
        *,
        declump_method: CellProfilerDeclumpMethod = CellProfilerDeclumpMethod.SHAPE,
        suppress_size: float | None = None,
        min_diameter: float | None = None,
    ) -> np.ndarray:
        """Return the CP Gaussian kernel used for declumping smoothing."""
        if filter_size == 0:
            return np.empty((0,), dtype=np.float64)
        sigma_divisor = _declumping_smoothing_sigma_divisor(
            declump_method=declump_method,
            suppress_size=suppress_size,
            min_diameter=min_diameter,
        )
        sigma = float(filter_size) / sigma_divisor
        half_width = max(int(float(filter_size) / 2.0), 1)
        offsets = np.arange(-half_width, half_width + 1, dtype=np.float64)
        kernel = (
            1.0 / np.sqrt(2.0 * np.pi) / sigma * np.exp(-0.5 * offsets**2 / sigma**2)
        )
        return np.ascontiguousarray(kernel, dtype=np.float64)

    @abstractmethod
    def convex_hull_image(self, mask: np.ndarray) -> np.ndarray:
        """Return the binary convex hull of a 2-D mask."""

    @abstractmethod
    def declumping_seed_points(
        self,
        image: np.ndarray,
        labels: np.ndarray,
        footprint: np.ndarray,
        image_resize_factor: float,
    ) -> np.ndarray:
        """Find CellProfiler-compatible declumping seed points."""

    @abstractmethod
    def shrink_components_to_seed_points(self, mask: np.ndarray) -> np.ndarray:
        """Represent each connected component by one seed point."""

    @abstractmethod
    def relabel_sequential(self, labels: np.ndarray) -> tuple[np.ndarray, int]:
        """Compact positive labels to 1..N."""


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

        from skimage.morphology.footprints import mirror_footprint, pad_footprint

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


_EMPTY_BLOCKWISE_MASK = np.empty((0, 0), dtype=np.bool_)


def _scipy_blockwise_minimum_from_labels(
    image_array: np.ndarray,
    labels: np.ndarray,
    indexes: np.ndarray,
    *,
    morphology: MorphologyBackendStrategy,
) -> np.ndarray:
    from scipy.ndimage import minimum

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
    import scipy.ndimage

    labels_array = np.asarray(labels)
    contours = scipy.ndimage.morphological_gradient(
        labels_array, footprint=np.asarray(footprint, dtype=bool)
    )
    return labels_array * (contours == 0)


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


def _scipy_connected_components(
    mask: np.ndarray, *, connectivity: int = 2
) -> tuple[np.ndarray, int]:
    from scipy import ndimage as ndi

    mask_array = np.asarray(mask, dtype=bool)
    structure = ConnectedComponentConnectivity.for_connectivity(connectivity).structure(
        mask_array.ndim
    )
    labels, count = ndi.label(mask_array, structure=structure)
    return (labels.astype(np.int32, copy=False), int(count))


@njit(cache=True, inline="always")
def _labeled_hole_node_at_numba(source, background, offset, y, x):
    background_node = background[y, x]
    return (
        source[y, x]
        if background_node == 0 else background_node + offset + 1
    )


@njit(cache=True)
def _labeled_hole_graph_numba(source, background, offset, node_count):
    height, width = source.shape
    boundary_nodes = set()
    areas = np.zeros(node_count, dtype=np.int64)
    edges = set()
    for y in range(height):
        for x in range(width):
            node = _labeled_hole_node_at_numba(source, background, offset, y, x)
            areas[node] += 1
            if node != 0 and (y == 0 or y + 1 == height or x == 0 or x + 1 == width):
                boundary_nodes.add(node)
            if y + 1 < height:
                other = _labeled_hole_node_at_numba(source, background, offset, y + 1, x)
                if node != other:
                    edges.add(min(node, other) * node_count + max(node, other))
            if x + 1 < width:
                other = _labeled_hole_node_at_numba(source, background, offset, y, x + 1)
                if node != other:
                    edges.add(min(node, other) * node_count + max(node, other))
    encoded = np.empty(len(edges), dtype=np.int64)
    index = 0
    for edge in edges:
        encoded[index] = edge
        index += 1
    boundary = np.empty(len(boundary_nodes), dtype=np.int64)
    index = 0
    for node in boundary_nodes:
        boundary[index] = node
        index += 1
    return encoded, boundary, areas


@njit(cache=True)
def _write_labeled_holes_numba(source, background, offset, lookup, mask, has_mask):
    output = np.empty_like(source)
    for y in range(source.shape[0]):
        for x in range(source.shape[1]):
            node = _labeled_hole_node_at_numba(source, background, offset, y, x)
            output[y, x] = node if has_mask and not mask[y, x] else lookup[node]
    return output


def _cellprofiler_fill_labeled_holes_2d(
    labels: np.ndarray,
    *,
    mask: np.ndarray | None = None,
    size_predicate: HolePredicate | None = None,
) -> np.ndarray:
    """Fill nested foreground/background regions using CellProfiler's graph.

    A labeled hole is not limited to pixels whose value is zero. A foreground
    object fully enclosed by another foreground object is also a hole and must
    inherit the enclosing label. CellProfiler determines this by walking the
    four-connected adjacency graph of foreground labels and background
    components from the image boundary.
    """

    from scipy import ndimage as ndi

    source = np.asarray(labels)
    if source.ndim != 2:
        raise ValueError(
            f"CellProfiler labeled-hole filling requires a 2-D plane, got "
            f"shape {source.shape!r}."
        )
    mask_array = None if mask is None else np.asarray(mask, dtype=bool)
    if mask_array is not None and mask_array.shape != source.shape:
        raise ValueError(
            f"Hole-fill mask shape must match labels shape; got "
            f"{mask_array.shape!r} for {source.shape!r}."
        )

    background = source == 0
    if mask_array is not None:
        background &= mask_array
    background_labels, background_count = ndi.label(
        background,
        structure=ndi.generate_binary_structure(2, 1),
    )
    # The predicate may mutate the caller's labels. Capture pixels at the
    # original working-plane admission epoch, before graph/predicate work.
    captured_source = source.copy(order="C").astype(np.int64, copy=False)
    if captured_source.size == 0:
        captured_source[0, 0]  # Preserve the original empty-plane IndexError.
    foreground_label_count = int(captured_source.max(initial=0))
    node_count = foreground_label_count + int(background_count) + 2
    minimum_node = int(captured_source.min(initial=0))
    if minimum_node < -node_count:
        raise IndexError(
            f"index {minimum_node} is out of bounds for axis 0 with size {node_count}"
        )
    # Source extrema and scipy's component count admit every dynamic node
    # index once; the matching plane shapes and raster loops bound pixel reads.
    edges, boundary_nodes, areas = _labeled_hole_graph_numba(
        captured_source, background_labels, foreground_label_count, node_count
    )
    boundary_nodes = np.sort(boundary_nodes)
    is_not_hole = np.zeros(node_count, dtype=bool)
    is_not_hole[boundary_nodes] = True
    to_visit = [int(node) for node in boundary_nodes]
    undirected_edges = np.sort(edges)
    adjacency: list[list[int]] = [[] for _ in range(node_count)]
    for encoded_edge in undirected_edges:
        left, right = divmod(int(encoded_edge), node_count)
        adjacency[left].append(right)
        adjacency[right].append(left)

    if size_predicate is not None:
        if minimum_node < 0:
            raise ValueError("'list' argument must have no negative elements")
        for node, area in enumerate(areas):
            if node <= 0 or area <= 0 or is_not_hole[node]:
                continue
            if not size_predicate(
                int(area),
                node <= foreground_label_count,
            ):
                is_not_hole[node] = True
                to_visit.append(node)

    adjacent_non_hole = np.zeros(node_count, dtype=np.int64)
    while to_visit:
        current = to_visit.pop()
        for neighbor in adjacency[current]:
            if is_not_hole[neighbor]:
                continue
            if current <= foreground_label_count:
                if adjacent_non_hole[neighbor] == 0:
                    adjacent_non_hole[neighbor] = current
                    continue
                if adjacent_non_hole[neighbor] == current:
                    continue
            elif neighbor > foreground_label_count:
                continue
            is_not_hole[neighbor] = True
            to_visit.append(neighbor)

    to_visit = [
        node
        for node in range(node_count)
        if not is_not_hole[node] and adjacent_non_hole[node] != 0
    ]
    while to_visit:
        current = to_visit.pop()
        for neighbor in adjacency[current]:
            if not is_not_hole[neighbor] and adjacent_non_hole[neighbor] == 0:
                adjacent_non_hole[neighbor] = adjacent_non_hole[current]
                to_visit.append(neighbor)

    lookup = np.arange(node_count, dtype=np.int64)
    lookup[foreground_label_count + 1 :] = 0
    lookup[~is_not_hole] = adjacent_non_hole[~is_not_hole]
    if mask_array is not None and mask_array.shape != captured_source.shape:
        # Boolean indexing historically rejects a predicate-mutated mask shape.
        np.empty(captured_source.shape)[mask_array]
    output_mask = (
        np.empty((0, 0), dtype=np.bool_)
        if mask_array is None else np.ascontiguousarray(mask_array)
    )
    output = _write_labeled_holes_numba(
        captured_source, background_labels, foreground_label_count, lookup,
        output_mask, mask_array is not None,
    )
    return output.astype(source.dtype, copy=False)


def _scipy_fix_labeled_result(values: np.ndarray) -> np.ndarray:
    values = np.asarray(values)
    if values.ndim == 0:
        return values.reshape(1)
    return values


def _scipy_local_maxima_by_label(
    image: np.ndarray, labels: np.ndarray, footprint: np.ndarray
) -> np.ndarray:
    from scipy import ndimage as ndi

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
    import scipy.ndimage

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


def _declumping_smoothing_sigma_divisor(
    *,
    declump_method: CellProfilerDeclumpMethod,
    suppress_size: float | None,
    min_diameter: float | None,
) -> float:
    return 2.35


def _skimage_convex_hull_image(mask: np.ndarray) -> np.ndarray:
    from skimage.morphology import convex_hull_image

    return np.asarray(convex_hull_image(np.asarray(mask, dtype=bool)), dtype=bool)


def _skimage_grayscale_closing(image: np.ndarray, footprint: np.ndarray) -> np.ndarray:
    from skimage.morphology import closing as skimage_closing

    image_array = np.asarray(image)
    return np.asarray(
        skimage_closing(image_array, np.asarray(footprint, dtype=bool)),
        dtype=image_array.dtype,
    )


def _skimage_grayscale_opening(image: np.ndarray, footprint: np.ndarray) -> np.ndarray:
    from skimage.morphology import opening as skimage_opening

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
    from scipy import ndimage as ndi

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
        coordinates = _declumping_resize_coordinates(
            (int(image_array.shape[0]), int(image_array.shape[1])),
            inverse_resize_factor,
        )
        maxima = SparseBooleanCubicMapCoordinatesThreshold(
            maxima,
            (int(image_array.shape[0]), int(image_array.shape[1])),
            inverse_resize_factor,
        ).execute()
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
    from scipy import ndimage as ndi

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


class BinaryShrinkPatternAlgebra:
    """Owns the 3x3 bit-pattern algebra used by binary shrink lookup tables."""

    @staticmethod
    def pattern_center(index: int) -> bool:
        return bool(index & 16)

    @classmethod
    def component_count(cls, index: int) -> int:
        pattern = cls.pattern_of(index)
        visited = np.zeros((3, 3), dtype=bool)
        components = 0
        for row in range(3):
            for col in range(3):
                if not pattern[row, col] or visited[row, col]:
                    continue
                components += 1
                stack: list[tuple[int, int]] = [(row, col)]
                visited[row, col] = True
                while stack:
                    current_row, current_col = stack.pop()
                    for delta_row, delta_col in ((-1, 0), (1, 0), (0, -1), (0, 1)):
                        next_row = current_row + delta_row
                        next_col = current_col + delta_col
                        if not (0 <= next_row < 3 and 0 <= next_col < 3):
                            continue
                        if (
                            visited[next_row, next_col]
                            or not pattern[next_row, next_col]
                        ):
                            continue
                        visited[next_row, next_col] = True
                        stack.append((next_row, next_col))
        return components

    @staticmethod
    def pattern_of(index: int) -> np.ndarray:
        pattern = np.zeros((3, 3), dtype=bool)
        bit = 1
        for row in range(3):
            for col in range(3):
                pattern[row, col] = bool(index & bit)
                bit <<= 1
        return pattern

    @staticmethod
    def index_of(pattern: np.ndarray) -> int:
        index = 0
        bit = 1
        for row in range(3):
            for col in range(3):
                if pattern[row, col]:
                    index += bit
                bit <<= 1
        return index

    @staticmethod
    def make_table(value: bool, pattern: np.ndarray, care: np.ndarray) -> np.ndarray:
        table = np.empty(512, dtype=np.bool_)
        for index in range(512):
            matches = True
            bit = 1
            for row in range(3):
                for col in range(3):
                    if care[row, col] and bool(index & bit) != bool(pattern[row, col]):
                        matches = False
                        break
                    bit <<= 1
                if not matches:
                    break
            table[index] = value if matches else not value
        return table


def _scipy_relabel_sequential(labels: np.ndarray) -> tuple[np.ndarray, int]:
    labels_array = np.asarray(labels)
    positive = np.unique(labels_array[labels_array > 0])
    output = np.zeros(labels_array.shape, dtype=np.int32)
    for new_label, old_label in enumerate(positive, start=1):
        output[labels_array == old_label] = new_label
    return (output, int(positive.size))


@dataclass(frozen=True)
class FootprintOffsetDimensionPolicy:
    """Allowed footprint dimensionality and failure message for offset tables."""

    supported_dimensions: tuple[int, ...]
    message: str

    def validate(self, footprint: np.ndarray) -> None:
        if footprint.ndim not in self.supported_dimensions:
            raise NotImplementedError(self.message)


FOOTPRINT_OFFSET_2D_POLICY = FootprintOffsetDimensionPolicy(
    supported_dimensions=(2,),
    message="CellProfiler-compatible morphology currently supports 2-D footprints.",
)


FOOTPRINT_OFFSET_2D_OR_3D_POLICY = FootprintOffsetDimensionPolicy(
    supported_dimensions=(2, 3),
    message="CellProfiler-compatible morphology currently supports 2-D and 3-D footprints.",
)


@dataclass(frozen=True)
class FootprintOffsetTable:
    """Centered footprint geometry for native and Numba morphology kernels."""

    offsets: np.ndarray

    @classmethod
    def from_footprint(
        cls, footprint: np.ndarray, *, dimension_policy: FootprintOffsetDimensionPolicy
    ) -> FootprintOffsetTable:
        footprint_array = np.asarray(footprint, dtype=bool)
        dimension_policy.validate(footprint_array)
        center = np.asarray(footprint_array.shape, dtype=np.int64) // 2
        coords = np.argwhere(footprint_array).astype(np.int64)
        return cls(np.ascontiguousarray(coords - center))

    @property
    def y_offsets(self) -> np.ndarray:
        return self.offsets[:, 0]

    @property
    def x_offsets(self) -> np.ndarray:
        return self.offsets[:, 1]

    def horizontal_spans(self) -> tuple[tuple[int, int, int], ...]:
        """Group adjacent offsets into exact inclusive horizontal intervals."""
        spans: list[tuple[int, int, int]] = []
        for y, x in self.offsets:
            y, x = int(y), int(x)
            if spans and spans[-1][0] == y and spans[-1][2] + 1 == x:
                row, first, _ = spans[-1]
                spans[-1] = (row, first, x)
            else:
                spans.append((y, x, x))
        return tuple(spans)

    def grayscale_extremum(
        self, image: np.ndarray, *, maximum: bool
    ) -> np.ndarray:
        """Reduce the exact union of spans, sharing each horizontal window."""
        from scipy.ndimage import maximum_filter1d, minimum_filter1d

        spans = self.horizontal_spans()
        left = max(0, -min(first for _, first, _ in spans))
        right = max(0, max(last for _, _, last in spans))
        padding = [(0, 0)] * image.ndim
        padding[-1] = (left, right)
        # All selected windows lie within this native half-sample reflected
        # extension, including interval centers outside the original image.
        padded = np.pad(image, padding, mode="symmetric")
        filter_operation = maximum_filter1d if maximum else minimum_filter1d
        lengths = sorted({last - first + 1 for _, first, last in spans})
        horizontal = np.empty_like(padded)
        height, width = image.shape[-2:]
        combine = np.maximum if maximum else np.minimum
        output = None
        for length in lengths:
            filter_operation(
                padded, size=length, axis=-1, mode="reflect", output=horizontal
            )
            for row_offset, first, last in spans:
                if last - first + 1 != length:
                    continue
                rows = (np.arange(height) + row_offset) % (2 * height)
                rows = np.where(rows < height, rows, 2 * height - rows - 1)
                center = left + first + length // 2
                values = np.take(
                    horizontal[..., center : center + width], rows, axis=-2
                )
                if output is None:
                    output = values
                else:
                    combine(output, values, out=output)
        return output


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
def _convex_hull_image_numba(mask: np.ndarray) -> np.ndarray:
    height, width = mask.shape
    output = np.zeros((height, width), dtype=np.bool_)
    point_count = 0
    for y in range(height):
        for x in range(width):
            if mask[y, x]:
                point_count += 1
    if point_count == 0:
        return output
    row_count2 = height * 2 + 1
    min_col_by_row = np.empty(row_count2, dtype=np.int64)
    max_col_by_row = np.empty(row_count2, dtype=np.int64)
    point_capacity = max(2, row_count2 * 2)
    point_y = np.empty(point_capacity, dtype=np.int64)
    point_x = np.empty(point_capacity, dtype=np.int64)
    hull_y = np.empty(point_capacity * 2, dtype=np.int64)
    hull_x = np.empty(point_capacity * 2, dtype=np.int64)
    point_count = _collect_convex_hull_diamond_extreme_points_numba(
        mask, min_col_by_row, max_col_by_row, point_y, point_x
    )
    if point_count == 0:
        return output
    hull_count = _monotone_chain_hull_numba(
        point_y, point_x, point_count, hull_y, hull_x
    )
    _paint_convex_hull_mask_numba(output, hull_y, hull_x, hull_count)
    return output


@njit(cache=True)
def _collect_convex_hull_diamond_extreme_points_numba(
    mask: np.ndarray,
    min_col_by_row: np.ndarray,
    max_col_by_row: np.ndarray,
    point_y: np.ndarray,
    point_x: np.ndarray,
) -> int:
    height, width = mask.shape
    row_count2 = height * 2 + 1
    for row_index in range(row_count2):
        min_col_by_row[row_index] = 9223372036854775807
        max_col_by_row[row_index] = -9223372036854775807
    for y in range(height):
        for x in range(width):
            if mask[y, x]:
                _add_convex_hull_diamond_vertex_numba(
                    min_col_by_row, max_col_by_row, 2 * y - 1, 2 * x
                )
                _add_convex_hull_diamond_vertex_numba(
                    min_col_by_row, max_col_by_row, 2 * y + 1, 2 * x
                )
                _add_convex_hull_diamond_vertex_numba(
                    min_col_by_row, max_col_by_row, 2 * y, 2 * x - 1
                )
                _add_convex_hull_diamond_vertex_numba(
                    min_col_by_row, max_col_by_row, 2 * y, 2 * x + 1
                )
    point_count = 0
    for row_index in range(row_count2):
        max_col = max_col_by_row[row_index]
        if max_col < -9223372036854775800:
            continue
        row2 = row_index - 1
        min_col = min_col_by_row[row_index]
        point_y[point_count] = row2
        point_x[point_count] = min_col
        point_count += 1
        if max_col != min_col:
            point_y[point_count] = row2
            point_x[point_count] = max_col
            point_count += 1
    return point_count


@njit(cache=True)
def _add_convex_hull_diamond_vertex_numba(
    min_col_by_row: np.ndarray, max_col_by_row: np.ndarray, row2: int, col2: int
) -> None:
    row_index = row2 + 1
    if col2 < min_col_by_row[row_index]:
        min_col_by_row[row_index] = col2
    if col2 > max_col_by_row[row_index]:
        max_col_by_row[row_index] = col2


@njit(cache=True)
def _cross_convex_hull_points_numba(
    ay: int, ax: int, by: int, bx: int, cy: int, cx: int
) -> int:
    return (by - ay) * (cx - ax) - (bx - ax) * (cy - ay)


@njit(cache=True)
def _monotone_chain_hull_numba(
    point_y: np.ndarray,
    point_x: np.ndarray,
    point_count: int,
    hull_y: np.ndarray,
    hull_x: np.ndarray,
) -> int:
    if point_count <= 1:
        if point_count == 1:
            hull_y[0] = point_y[0]
            hull_x[0] = point_x[0]
        return point_count
    hull_count = 0
    for index in range(point_count):
        py = point_y[index]
        px = point_x[index]
        while (
            hull_count >= 2
            and _cross_convex_hull_points_numba(
                hull_y[hull_count - 2],
                hull_x[hull_count - 2],
                hull_y[hull_count - 1],
                hull_x[hull_count - 1],
                py,
                px,
            )
            <= 0
        ):
            hull_count -= 1
        hull_y[hull_count] = py
        hull_x[hull_count] = px
        hull_count += 1
    lower_count = hull_count
    for index in range(point_count - 2, -1, -1):
        py = point_y[index]
        px = point_x[index]
        while (
            hull_count > lower_count
            and _cross_convex_hull_points_numba(
                hull_y[hull_count - 2],
                hull_x[hull_count - 2],
                hull_y[hull_count - 1],
                hull_x[hull_count - 1],
                py,
                px,
            )
            <= 0
        ):
            hull_count -= 1
        hull_y[hull_count] = py
        hull_x[hull_count] = px
        hull_count += 1
    if hull_count > 1:
        hull_count -= 1
    return hull_count


@njit(cache=True)
def _paint_convex_hull_mask_numba(
    output: np.ndarray, hull_y: np.ndarray, hull_x: np.ndarray, hull_count: int
) -> None:
    if hull_count <= 0:
        return
    if hull_count == 1:
        if hull_y[0] % 2 != 0 or hull_x[0] % 2 != 0:
            return
        y = hull_y[0] // 2
        x = hull_x[0] // 2
        if y >= 0 and y < output.shape[0] and (x >= 0) and (x < output.shape[1]):
            output[y, x] = True
        return
    min_row2 = hull_y[0]
    max_row2 = hull_y[0]
    min_col2 = hull_x[0]
    max_col2 = hull_x[0]
    for index in range(1, hull_count):
        row2 = hull_y[index]
        col2 = hull_x[index]
        if row2 < min_row2:
            min_row2 = row2
        if row2 > max_row2:
            max_row2 = row2
        if col2 < min_col2:
            min_col2 = col2
        if col2 > max_col2:
            max_col2 = col2
    if hull_count == 2:
        _paint_convex_hull_line_mask_numba(
            output,
            hull_y[0],
            hull_x[0],
            hull_y[1],
            hull_x[1],
            min_row2,
            max_row2,
            min_col2,
            max_col2,
        )
        return
    area2 = 0
    for index in range(hull_count):
        next_index = 0 if index == hull_count - 1 else index + 1
        area2 += hull_y[index] * hull_x[next_index]
        area2 -= hull_y[next_index] * hull_x[index]
    positive_orientation = area2 >= 0
    image_height, image_width = output.shape
    min_y = max(0, _ceil_div2_numba(min_row2))
    max_y = min(image_height - 1, _floor_div2_numba(max_row2))
    min_x = max(0, _ceil_div2_numba(min_col2))
    max_x = min(image_width - 1, _floor_div2_numba(max_col2))
    for y in range(min_y, max_y + 1):
        query_row2 = y * 2
        for x in range(min_x, max_x + 1):
            query_col2 = x * 2
            inside = True
            for index in range(hull_count):
                next_index = 0 if index == hull_count - 1 else index + 1
                cross = _cross_convex_hull_points_numba(
                    hull_y[index],
                    hull_x[index],
                    hull_y[next_index],
                    hull_x[next_index],
                    query_row2,
                    query_col2,
                )
                if positive_orientation:
                    if cross < 0:
                        inside = False
                        break
                elif cross > 0:
                    inside = False
                    break
            if inside:
                output[y, x] = True


@njit(cache=True)
def _ceil_div2_numba(value: int) -> int:
    if value >= 0:
        return (value + 1) // 2
    return value // 2


@njit(cache=True)
def _floor_div2_numba(value: int) -> int:
    if value >= 0:
        return value // 2
    return -((-value + 1) // 2)


@njit(cache=True)
def _paint_convex_hull_line_mask_numba(
    output: np.ndarray,
    y0: int,
    x0: int,
    y1: int,
    x1: int,
    min_row2: int,
    max_row2: int,
    min_col2: int,
    max_col2: int,
) -> None:
    dy = y1 - y0
    dx = x1 - x0
    length2 = dy * dy + dx * dx
    if length2 == 0:
        if y0 % 2 == 0 and x0 % 2 == 0:
            y = y0 // 2
            x = x0 // 2
            if y >= 0 and y < output.shape[0] and (x >= 0) and (x < output.shape[1]):
                output[y, x] = True
        return
    image_height, image_width = output.shape
    min_y = max(0, _ceil_div2_numba(min_row2))
    max_y = min(image_height - 1, _floor_div2_numba(max_row2))
    min_x = max(0, _ceil_div2_numba(min_col2))
    max_x = min(image_width - 1, _floor_div2_numba(max_col2))
    for y in range(min_y, max_y + 1):
        query_row2 = y * 2
        for x in range(min_x, max_x + 1):
            query_col2 = x * 2
            dot = (query_row2 - y0) * dy + (query_col2 - x0) * dx
            if dot < 0 or dot > length2:
                continue
            cross = dy * (query_col2 - x0) - dx * (query_row2 - y0)
            if cross == 0:
                output[y, x] = True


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
def _max_label_2d_numba(labels: np.ndarray) -> int:
    height, width = labels.shape
    max_label = 0
    for y in range(height):
        for x in range(width):
            label = int(labels[y, x])
            if label > max_label:
                max_label = label
    return max_label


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


@njit(cache=True)
def _labels_are_points_numba(labels: np.ndarray) -> bool:
    height, width = labels.shape
    max_label = _max_label_2d_numba(labels)
    if max_label <= 0:
        return True
    counts = np.zeros(max_label + 1, dtype=np.int64)
    for y in range(height):
        for x in range(width):
            label = int(labels[y, x])
            if label <= 0:
                continue
            counts[label] += 1
            if counts[label] > 1:
                return False
    return True


@njit(cache=True)
def _expand_point_labels_defined_pixels_numba(
    labels: np.ndarray, radius: int
) -> np.ndarray:
    height, width = labels.shape
    output = labels.copy()
    radius_squared = radius * radius
    initial_distance = radius_squared + 1
    best_distance = np.full(labels.shape, initial_distance, dtype=np.int32)
    best_y = np.full(labels.shape, 2147483647, dtype=np.int32)
    best_x = np.full(labels.shape, 2147483647, dtype=np.int32)
    for y in range(height):
        for x in range(width):
            label = int(labels[y, x])
            if label <= 0:
                continue
            for dy in range(-radius, radius + 1):
                yy = y + dy
                if yy < 0 or yy >= height:
                    continue
                for dx in range(-radius, radius + 1):
                    xx = x + dx
                    if xx < 0 or xx >= width:
                        continue
                    distance = dy * dy + dx * dx
                    if distance > radius_squared:
                        continue
                    if distance < best_distance[yy, xx] or (
                        distance == best_distance[yy, xx]
                        and (
                            x < best_x[yy, xx]
                            or (x == best_x[yy, xx] and y < best_y[yy, xx])
                        )
                    ):
                        best_distance[yy, xx] = distance
                        best_y[yy, xx] = y
                        best_x[yy, xx] = x
                        output[yy, xx] = label
    return output


@njit(cache=True)
def _shrink_to_point_numba(labels: np.ndarray) -> np.ndarray:
    height, width = labels.shape
    max_label = _max_label_2d_numba(labels)
    y_sums = np.zeros(max_label + 1, dtype=np.float64)
    x_sums = np.zeros(max_label + 1, dtype=np.float64)
    counts = np.zeros(max_label + 1, dtype=np.int64)
    for y in range(height):
        for x in range(width):
            label = int(labels[y, x])
            if label <= 0:
                continue
            y_sums[label] += float(y)
            x_sums[label] += float(x)
            counts[label] += 1
    result = np.zeros(labels.shape, dtype=np.int32)
    for label in range(1, max_label + 1):
        count = counts[label]
        if count <= 0:
            continue
        cy = int(y_sums[label] / float(count))
        cx = int(x_sums[label] / float(count))
        if cy < 0:
            cy = 0
        elif cy >= height:
            cy = height - 1
        if cx < 0:
            cx = 0
        elif cx >= width:
            cx = width - 1
        result[cy, cx] = label
    return result


def filter_labels_by_area_numba(
    labels: np.ndarray, areas: np.ndarray, min_area: float, max_area: float
) -> np.ndarray:
    if labels.ndim == 2:
        return _filter_labels_by_area_2d_numba(labels, areas, min_area, max_area)
    if labels.ndim == 3:
        return _filter_labels_by_area_3d_numba(labels, areas, min_area, max_area)
    raise ValueError(
        f"IdentifyPrimaryObjects area filtering expects 2-D planes or stacked planes, got shape {labels.shape!r}."
    )


@njit(cache=True)
def _filter_labels_by_area_2d_numba(
    labels: np.ndarray, areas: np.ndarray, min_area: float, max_area: float
) -> np.ndarray:
    output = labels.copy()
    height, width = labels.shape
    for row in range(height):
        for col in range(width):
            label = int(labels[row, col])
            if label <= 0:
                continue
            area = float(areas[label])
            if area < min_area or area > max_area:
                output[row, col] = 0
    return output


@njit(cache=True)
def _filter_labels_by_area_3d_numba(
    labels: np.ndarray, areas: np.ndarray, min_area: float, max_area: float
) -> np.ndarray:
    output = labels.copy()
    plane_count, height, width = labels.shape
    for plane_index in range(plane_count):
        for row in range(height):
            for col in range(width):
                label = int(labels[plane_index, row, col])
                if label <= 0:
                    continue
                area = float(areas[label])
                if area < min_area or area > max_area:
                    output[plane_index, row, col] = 0
    return output


def filter_labels_by_diameter_range_numba(
    labels: np.ndarray, areas: np.ndarray, min_area: float, max_area: float
) -> tuple[np.ndarray, np.ndarray]:
    if labels.ndim == 2:
        return _filter_labels_by_diameter_range_2d_numba(
            labels, areas, min_area, max_area
        )
    if labels.ndim == 3:
        return _filter_labels_by_diameter_range_3d_numba(
            labels, areas, min_area, max_area
        )
    raise ValueError(
        f"IdentifyPrimaryObjects size filtering expects 2-D planes or stacked planes, got shape {labels.shape!r}."
    )


@njit(cache=True)
def _filter_labels_by_diameter_range_2d_numba(
    labels: np.ndarray, areas: np.ndarray, min_area: float, max_area: float
) -> tuple[np.ndarray, np.ndarray]:
    small_removed = labels.copy()
    final = labels.copy()
    height, width = labels.shape
    for row in range(height):
        for col in range(width):
            label = int(labels[row, col])
            if label <= 0:
                continue
            area = float(areas[label])
            if area < min_area:
                small_removed[row, col] = 0
                final[row, col] = 0
            elif area > max_area:
                final[row, col] = 0
    return (small_removed, final)


@njit(cache=True)
def _filter_labels_by_diameter_range_3d_numba(
    labels: np.ndarray, areas: np.ndarray, min_area: float, max_area: float
) -> tuple[np.ndarray, np.ndarray]:
    small_removed = labels.copy()
    final = labels.copy()
    plane_count, height, width = labels.shape
    for plane_index in range(plane_count):
        for row in range(height):
            for col in range(width):
                label = int(labels[plane_index, row, col])
                if label <= 0:
                    continue
                area = float(areas[label])
                if area < min_area:
                    small_removed[plane_index, row, col] = 0
                    final[plane_index, row, col] = 0
                elif area > max_area:
                    final[plane_index, row, col] = 0
    return (small_removed, final)


@njit(cache=True)
def filter_physical_border_objects_numba(
    labels: np.ndarray, top: bool, bottom: bool, left: bool, right: bool
) -> tuple[np.ndarray, bool]:
    height, width = labels.shape
    max_label = _max_label_2d_numba(labels)
    if max_label <= 0:
        return (labels, False)
    remove = np.zeros(max_label + 1, dtype=np.bool_)
    if top and height > 0:
        for x in range(width):
            label = int(labels[0, x])
            if label > 0:
                remove[label] = True
    if bottom and height > 0:
        for x in range(width):
            label = int(labels[height - 1, x])
            if label > 0:
                remove[label] = True
    if left and width > 0:
        for y in range(height):
            label = int(labels[y, 0])
            if label > 0:
                remove[label] = True
    if right and width > 0:
        for y in range(height):
            label = int(labels[y, width - 1])
            if label > 0:
                remove[label] = True
    any_removed = False
    for label in range(1, max_label + 1):
        if remove[label]:
            any_removed = True
            break
    if not any_removed:
        return (labels, False)
    output = labels.copy()
    for y in range(height):
        for x in range(width):
            label = int(labels[y, x])
            if label > 0 and remove[label]:
                output[y, x] = 0
    return (output, True)
