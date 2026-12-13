from __future__ import annotations

import numpy as np
from arraypipe.util.numba_runtime import NUMBA_FLOAT_DTYPES, njit

from openhcs.processing.backends.cellprofiler.measurements.shape_backend import (
    ShapeFeatureArrays,
    ShapeMeasurementBackendStrategy,
    _shape_feature,
)
from openhcs.processing.backends.cellprofiler.measurements.shape_module import (
    ShapeMeasurementFeatureSchema,
)
from openhcs.processing.backends.cellprofiler.measurements.shape_numba_kernels import (
    _distance_to_edge_planewise,
    _distance_to_label_edge_numba,
    _form_factor_values_from_labels,
    _label_bounds_counts_3d_numba,
    _label_local_moments_surface_euler_3d_numba,
    _maximum_position_of_labels_scipy_select,
    _radius_features_from_labels_numba,
)
from openhcs.processing.backends.cellprofiler.shared._backend import NumbaNumpyDefaultBackend
from openhcs.processing.backends.cellprofiler.shared.label_hull_geometry import feret_diameters_from_labels
from openhcs.processing.backends.cellprofiler.shared.numpy124_sorting import _numpy124_aquicksort_indices


class NumbaNumpyShapeMeasurementBackendStrategy(NumbaNumpyDefaultBackend, ShapeMeasurementBackendStrategy):
    """Default NumPy shape backend built from Numba leaves."""
    def prepare_3d_shape_measurements(self) -> None:
        """Derive binary Lewiner geometry and warm both supported input layouts."""
        ShapeMeasurementBackendStrategy.for_shape_measurement_backend_strategy_prepare_3d_shape_measurements()

        labels = np.zeros((3, 3, 3), dtype=np.int32)
        labels[1, 1, 1] = 1
        for writable in (True, False):
            labels.setflags(write=writable)
            self.feature_arrays_3d(
                labels, calculate_advanced=False, spacing=(1.0, 1.0, 1.0)
            )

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
            return super().feature_arrays_3d(
                labels, calculate_advanced=calculate_advanced, spacing=spacing
            )
        label_array = np.ascontiguousarray(labels, dtype=np.int32)
        label_ids = np.unique(label_array)
        label_ids = label_ids[label_ids > 0]
        counts, bounds = _label_bounds_counts_3d_numba(label_array, label_ids)
        if not self._local_moments_fit_int64(counts, bounds):
            return super().feature_arrays_3d(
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
            from skimage.morphology import convex_hull_image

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
        return _form_factor_values_from_labels(
            np.asarray(labels, dtype=np.int32), np.asarray(label_ids, dtype=np.int32)
        )

    def radius_features_from_labels(
        self, labels: np.ndarray, label_ids: np.ndarray
    ) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
        return _radius_features_from_labels_numba(
            np.asarray(labels, dtype=np.int32), np.asarray(label_ids, dtype=np.int32)
        )

    def distance_to_edge(self, labels: np.ndarray) -> np.ndarray:
        label_array = np.asarray(labels, dtype=np.int32)
        if label_array.ndim != 2:
            return _distance_to_edge_planewise(self, label_array)
        return _distance_to_label_edge_numba(np.ascontiguousarray(label_array))

    def maximum_position_of_labels(
        self,
        image: np.ndarray,
        labels: np.ndarray,
        label_ids: np.ndarray,
        *,
        mask: np.ndarray | None = None,
    ) -> tuple[np.ndarray, ...]:
        return _maximum_position_of_labels_scipy_select(
            np.asarray(image),
            np.asarray(labels, dtype=np.int32),
            np.asarray(label_ids, dtype=np.int32),
            mask=mask,
        )

    def color_labels(self, labels: np.ndarray) -> np.ndarray:
        return _color_labels_numpy(np.asarray(labels, dtype=np.int32))

    def feret_diameters(
        self, labels: np.ndarray, label_ids: np.ndarray
    ) -> tuple[np.ndarray, np.ndarray]:
        return feret_diameters_from_labels(labels, label_ids)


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
    import scipy.ndimage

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
