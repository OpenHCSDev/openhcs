from __future__ import annotations

from abc import abstractmethod
from typing import ClassVar

import numpy as np
from arraybridge.types import MemoryType
from metaclass_registry import AutoRegisterMeta

from openhcs.processing.backends.analysis.region_properties import DenseLabelRegionProperties
from openhcs.processing.backends.cellprofiler.measurements.shape_module import ShapeMeasurementFeatureSchema
from openhcs.processing.backends.cellprofiler.measurements.zernike import shape_zernike_moments
from openhcs.processing.backends.cellprofiler.morphology_family.morphology_types import MorphologyBackendStrategy
from openhcs.processing.backends.cellprofiler.shared._backend import (
    DEFAULT_CELLPROFILER_BACKEND_SELECTION,
    BackendProviderInput,
    CellProfilerBackendStrategyMixin,
)

ShapeFeatureArrays = tuple[dict[str, np.ndarray], np.ndarray]


class ShapeMeasurementBackendStrategy(
    CellProfilerBackendStrategyMixin,
    metaclass=AutoRegisterMeta,
):
    """Shape-measurement operations keyed by OpenHCS memory type/provider."""

    __registry_config__ = CellProfilerBackendStrategyMixin.package_registry_config(
        "openhcs.processing.backends.cellprofiler.measurements"
    )


    @abstractmethod
    def form_factor_values(
        self, labels: np.ndarray, label_ids: np.ndarray
    ) -> np.ndarray:
        """Return CP-compatible AreaShape_FormFactor values."""

    @abstractmethod
    def radius_features_from_labels(
        self, labels: np.ndarray, label_ids: np.ndarray
    ) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
        """Return maximum, mean, and median object radii from dense labels."""

    @abstractmethod
    def feret_diameters(
        self, labels: np.ndarray, label_ids: np.ndarray
    ) -> tuple[np.ndarray, np.ndarray]:
        """Return minimum and maximum Feret diameters."""

    _unit_surface_triangles: ClassVar[np.ndarray | None] = None
    _cube_euler_coefficients: ClassVar[np.ndarray | None] = None

    def feature_arrays_3d(
        self,
        labels: np.ndarray,
        *,
        calculate_advanced: bool,
        spacing: tuple[float, ...],
    ) -> ShapeFeatureArrays:
        """Reference numerical owner for unprepared calls and oversized moments."""
        import skimage.measure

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
        return self._feature_arrays_from_3d_statistics(
            measured_labels,
            area,
            centroid,
            bounds,
            eigenvalues,
            euler_number,
            surface_areas,
            solidity,
        )

    @staticmethod
    def _feature_arrays_from_3d_statistics(
        measured_labels: np.ndarray,
        area: np.ndarray,
        centroid: np.ndarray,
        bounds: np.ndarray,
        inertia_tensor_eigenvalues: np.ndarray,
        euler_number: np.ndarray,
        surface_areas: np.ndarray,
        solidity: np.ndarray | None,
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
        if solidity is not None:
            solidity_values = solidity
            features[
                _shape_feature(ShapeMeasurementFeatureSchema.MeasurementFeature.SOLIDITY)
            ] = solidity_values
        return features, measured_labels

    @abstractmethod
    def distance_to_edge(self, labels: np.ndarray) -> np.ndarray:
        """Return per-pixel distance-to-edge for labeled objects."""

    @abstractmethod
    def maximum_position_of_labels(
        self,
        image: np.ndarray,
        labels: np.ndarray,
        label_ids: np.ndarray,
        *,
        mask: np.ndarray | None = None,
    ) -> tuple[np.ndarray, ...]:
        """Return maximum-value positions for each label."""

    @abstractmethod
    def color_labels(self, labels: np.ndarray) -> np.ndarray:
        """Return non-touching label color classes."""

    @classmethod
    def for_shape_measurement_backend_strategy_prepare_3d_shape_measurements(cls) -> None:
        """Handle ShapeMeasurementBackendStrategy presence for NumbaNumpyShapeMeasurementBackendStrategy.prepare_3d_shape_measurements."""
        if cls._unit_surface_triangles is None:
            import skimage.measure
            from skimage.measure._regionprops_utils import EULER_COEFS3D_26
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
    import skimage.measure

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
