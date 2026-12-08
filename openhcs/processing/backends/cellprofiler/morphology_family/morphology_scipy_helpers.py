from __future__ import annotations

from dataclasses import dataclass
from functools import lru_cache

import numpy as np

from openhcs.processing.backends.cellprofiler.morphology_family.morphology_types import (
    CellProfilerDeclumpMethod,
    ConnectedComponentConnectivity,
    LabelBoundingBoxes,
    MorphologyBackendStrategy,
)

SCIPY_CONSTANT_BOUNDARY_MODE = "constant"


SPARSE_CUBIC_BOOLEAN_RESAMPLE_RADIUS = 2.0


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


def _scipy_relabel_sequential(labels: np.ndarray) -> tuple[np.ndarray, int]:
    labels_array = np.asarray(labels)
    positive = np.unique(labels_array[labels_array > 0])
    output = np.zeros(labels_array.shape, dtype=np.int32)
    for new_label, old_label in enumerate(positive, start=1):
        output[labels_array == old_label] = new_label
    return (output, int(positive.size))
