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
from openhcs.processing.backends.cellprofiler.measurements.shape_numba_kernels import (
    _color_labels_numpy,
    _distance_to_label_edge_numba,
    _form_factor_values_from_labels,
    _label_bounds_counts_3d_numba,
    _label_local_moments_surface_euler_3d_numba,
    _maximum_position_of_labels_scipy_select,
    _radius_features_from_labels_numba,
)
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
