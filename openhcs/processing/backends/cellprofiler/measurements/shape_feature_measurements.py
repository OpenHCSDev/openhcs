from __future__ import annotations

import logging
import time
from abc import ABC
from dataclasses import dataclass, field
from typing import Annotated, ClassVar, TypeAlias

import numpy as np
from arraypipe.measurements.object_label_measurement_values import ObjectFeatureValueTable
from arraypipe.payload.runtime_profile import RuntimeProfiler
from arraypipe.source.source_voxel_spacing import SourceVoxelSpacing
from metaclass_registry import AutoRegisterMeta

from openhcs.processing.backends.analysis.region_properties import LabelRegionPropertiesBackendStrategy
from openhcs.processing.backends.cellprofiler.measurements.shape import MeasureObjectSizeShapeModule
from openhcs.processing.backends.cellprofiler.measurements.shape_backend import (
    ShapeFeatureArrays,
    ShapeMeasurementBackendStrategy,
    _advanced_2d_features,
    _convex_area_and_solidity_from_labels,
    _shape_feature,
    _zernike_features,
)
from openhcs.processing.backends.cellprofiler.measurements.shape_module import ZeroFilledShapeFeature
from openhcs.processing.backends.cellprofiler.shared._backend import (
    BackendProviderInput,
    CellProfilerBackendProvider,
)
from openhcs.processing.backends.cellprofiler.shared.perf_fixtures import capture_array_fixture

logger = logging.getLogger(__name__)


runtime_profiler = RuntimeProfiler(logger)


ShapeFeatureRows = tuple[dict[str, np.ndarray], np.ndarray, tuple[int, ...]]


RegionpropsBackendProviderInput: TypeAlias = Annotated[
    CellProfilerBackendProvider,
    "Region-properties implementation used to calculate object geometry.",
]


class ShapeObjectFeatureValueTable(ObjectFeatureValueTable):
    """Object shape feature rows with CellProfiler-compatible missing values."""

    table_label = "shape"

    def validate_feature_values(self, feature_name: str, values: np.ndarray) -> None:
        """Admit only declared AreaShape features, one value per measured object."""
        if (
            feature_name
            not in MeasureObjectSizeShapeModule.measurement_all_field_names()
        ):
            raise ValueError(
                f"{type(self).__name__} feature {feature_name!r} is not a declared "
                "AreaShape feature."
            )
        super().validate_feature_values(feature_name, values)

    def missing_value(self, feature_name: str, object_id: int) -> float:
        """Radius and Feret features are zero for empty labels below the largest
        measured label, as CellProfiler sizes those vectors by label count."""
        if object_id <= max(self.measured_object_ids, default=0) and any(
            feature.value == feature_name
            and ZeroFilledShapeFeature.matches_feature(feature)
            for feature in MeasureObjectSizeShapeModule.MeasurementFeature
        ):
            return 0.0
        return super().missing_value(feature_name, object_id)


@dataclass(frozen=True)
class ObjectSizeShapeFeatureArrayOwner(ABC, metaclass=AutoRegisterMeta):
    """Shared AreaShape feature-array invocation policy for backend owners."""

    __registry_key__ = "owner_key"
    __skip_if_no_key__ = True
    owner_key: ClassVar[str | None] = None
    calculate_advanced: bool
    calculate_zernikes: bool
    shape_backend_provider: BackendProviderInput
    zernike_backend_provider: BackendProviderInput
    regionprops_backend_provider: RegionpropsBackendProviderInput
    feature_source_voxel_spacing: SourceVoxelSpacing = field(
        default_factory=SourceVoxelSpacing,
        kw_only=True,
    )

    def feature_arrays_for_labels(
        self,
        labels: np.ndarray,
        *,
        object_domain: tuple[int, ...] | None = None,
    ) -> ShapeFeatureRows:
        measurement = ObjectSizeShapeFeatureMeasurement(
            labels=np.asarray(labels, dtype=np.int32),
            object_domain=object_domain,
            calculate_advanced=self.calculate_advanced,
            calculate_zernikes=self.calculate_zernikes,
            shape_backend_provider=self.shape_backend_provider,
            zernike_backend_provider=self.zernike_backend_provider,
            regionprops_backend_provider=self.regionprops_backend_provider,
            feature_source_voxel_spacing=self.feature_source_voxel_spacing,
        )
        feature_values, measured_object_ids = measurement.feature_arrays()
        return (
            feature_values,
            measured_object_ids,
            tuple(int(value) for value in measurement.object_indices()),
        )


@dataclass(frozen=True)
class ObjectSizeShapeFeatureMeasurement(ObjectSizeShapeFeatureArrayOwner):
    """Backend-owned CellProfiler AreaShape feature-array measurement."""

    owner_key = "feature_measurement"
    labels: np.ndarray
    object_domain: tuple[int, ...] | None = None

    def __post_init__(self) -> None:
        object.__setattr__(self, "labels", np.asarray(self.labels, dtype=np.int32))

    def object_indices(self) -> np.ndarray:
        """Return the declared CellProfiler object-index axis."""
        if self.object_domain is not None:
            return np.asarray(self.object_domain, dtype=np.int32)
        return np.arange(
            1,
            int(self.labels.max(initial=0)) + 1,
            dtype=np.int32,
        )

    def feature_arrays(self) -> ShapeFeatureArrays:
        """Return feature arrays and measured label ids for 2-D or 3-D labels."""
        if self.labels.ndim == 2:
            return self._feature_arrays_2d()
        if self.labels.ndim == 3:
            return self._feature_arrays_3d()
        raise ValueError(f"Object labels must be 2D or 3D, got {self.labels.ndim}D.")

    def _feature_arrays_2d(self) -> ShapeFeatureArrays:
        labels = self.labels
        total_started_at = time.perf_counter()
        phase_started_at = time.perf_counter()
        shape_backend = ShapeMeasurementBackendStrategy.for_memory_type(
            backend_provider=self.shape_backend_provider
        )
        runtime_profiler.log(
            "moss_backend_resolution",
            time.perf_counter() - phase_started_at,
            function="measure_object_size_shape",
        )
        phase_started_at = time.perf_counter()
        region_props = LabelRegionPropertiesBackendStrategy.for_memory_type(
            backend_provider=self.regionprops_backend_provider
        ).measure_2d(
            labels,
            include_advanced=self.calculate_advanced,
        )
        runtime_profiler.log(
            "moss_region_properties",
            time.perf_counter() - phase_started_at,
            function="measure_object_size_shape",
            objects=int(region_props.label.size),
        )
        phase_started_at = time.perf_counter()
        convex_area, solidity = _convex_area_and_solidity_from_labels(
            labels, region_props
        )
        runtime_profiler.log(
            "moss_convex_area_solidity",
            time.perf_counter() - phase_started_at,
            function="measure_object_size_shape",
            objects=int(region_props.label.size),
        )
        measured_labels = np.asarray(region_props.label)
        object_indices = self.object_indices()
        nobjects = len(object_indices)
        if nobjects == 0:
            return ({}, measured_labels)
        perimeter = np.asarray(region_props.perimeter, dtype=float)
        area = np.asarray(region_props.area, dtype=float)
        phase_started_at = time.perf_counter()
        max_radius, mean_radius, median_radius = (
            shape_backend.radius_features_from_labels(labels, measured_labels)
        )
        runtime_profiler.log(
            "moss_radius_features",
            time.perf_counter() - phase_started_at,
            function="measure_object_size_shape",
            objects=nobjects,
        )
        with np.errstate(divide="ignore", invalid="ignore"):
            form_factor = 4.0 * np.pi * area / perimeter**2
        with np.errstate(divide="ignore", invalid="ignore"):
            compactness = 1.0 / form_factor
        phase_started_at = time.perf_counter()
        min_feret_diameter, max_feret_diameter = shape_backend.feret_diameters(
            labels, measured_labels
        )
        runtime_profiler.log(
            "moss_feret_diameters",
            time.perf_counter() - phase_started_at,
            function="measure_object_size_shape",
            objects=int(measured_labels.size),
        )
        center_x = np.asarray(region_props.centroid_x, dtype=float)
        center_y = np.asarray(region_props.centroid_y, dtype=float)
        features = {
            _shape_feature(MeasureObjectSizeShapeModule.MeasurementFeature.AREA): area,
            _shape_feature(
                MeasureObjectSizeShapeModule.MeasurementFeature.PERIMETER
            ): perimeter,
            _shape_feature(
                MeasureObjectSizeShapeModule.MeasurementFeature.MAJOR_AXIS_LENGTH
            ): region_props.major_axis_length,
            _shape_feature(
                MeasureObjectSizeShapeModule.MeasurementFeature.MINOR_AXIS_LENGTH
            ): region_props.minor_axis_length,
            _shape_feature(
                MeasureObjectSizeShapeModule.MeasurementFeature.ECCENTRICITY
            ): region_props.eccentricity,
            _shape_feature(
                MeasureObjectSizeShapeModule.MeasurementFeature.ORIENTATION
            ): np.asarray(region_props.orientation, dtype=float)
            * (180 / np.pi),
            _shape_feature(
                MeasureObjectSizeShapeModule.MeasurementFeature.CENTER_X
            ): center_x,
            _shape_feature(
                MeasureObjectSizeShapeModule.MeasurementFeature.CENTER_Y
            ): center_y,
            _shape_feature(
                MeasureObjectSizeShapeModule.MeasurementFeature.BOUNDING_BOX_AREA
            ): region_props.bbox_area,
            _shape_feature(
                MeasureObjectSizeShapeModule.MeasurementFeature.BOUNDING_BOX_MINIMUM_X
            ): region_props.bbox_min_x,
            _shape_feature(
                MeasureObjectSizeShapeModule.MeasurementFeature.BOUNDING_BOX_MAXIMUM_X
            ): region_props.bbox_max_x,
            _shape_feature(
                MeasureObjectSizeShapeModule.MeasurementFeature.BOUNDING_BOX_MINIMUM_Y
            ): region_props.bbox_min_y,
            _shape_feature(
                MeasureObjectSizeShapeModule.MeasurementFeature.BOUNDING_BOX_MAXIMUM_Y
            ): region_props.bbox_max_y,
            _shape_feature(
                MeasureObjectSizeShapeModule.MeasurementFeature.FORM_FACTOR
            ): form_factor,
            _shape_feature(
                MeasureObjectSizeShapeModule.MeasurementFeature.EXTENT
            ): region_props.extent,
            _shape_feature(
                MeasureObjectSizeShapeModule.MeasurementFeature.SOLIDITY
            ): solidity,
            _shape_feature(
                MeasureObjectSizeShapeModule.MeasurementFeature.COMPACTNESS
            ): compactness,
            _shape_feature(
                MeasureObjectSizeShapeModule.MeasurementFeature.EULER_NUMBER
            ): region_props.euler_number,
            _shape_feature(
                MeasureObjectSizeShapeModule.MeasurementFeature.MAXIMUM_RADIUS
            ): max_radius,
            _shape_feature(
                MeasureObjectSizeShapeModule.MeasurementFeature.MEAN_RADIUS
            ): mean_radius,
            _shape_feature(
                MeasureObjectSizeShapeModule.MeasurementFeature.MEDIAN_RADIUS
            ): median_radius,
            _shape_feature(
                MeasureObjectSizeShapeModule.MeasurementFeature.CONVEX_AREA
            ): convex_area,
            _shape_feature(
                MeasureObjectSizeShapeModule.MeasurementFeature.MIN_FERET_DIAMETER
            ): min_feret_diameter,
            _shape_feature(
                MeasureObjectSizeShapeModule.MeasurementFeature.MAX_FERET_DIAMETER
            ): max_feret_diameter,
            _shape_feature(
                MeasureObjectSizeShapeModule.MeasurementFeature.EQUIVALENT_DIAMETER
            ): region_props.equivalent_diameter,
        }
        if self.calculate_advanced:
            phase_started_at = time.perf_counter()
            features.update(_advanced_2d_features(region_props))
            runtime_profiler.log(
                "moss_advanced_features",
                time.perf_counter() - phase_started_at,
                function="measure_object_size_shape",
            )
        if self.calculate_zernikes:
            phase_started_at = time.perf_counter()
            features.update(
                _zernike_features(
                    labels,
                    measured_labels,
                    backend_provider=self.zernike_backend_provider,
                )
            )
            runtime_profiler.log(
                "moss_zernike_features",
                time.perf_counter() - phase_started_at,
                function="measure_object_size_shape",
                objects=nobjects,
            )
        runtime_profiler.log(
            "moss_features_2d_total",
            time.perf_counter() - total_started_at,
            function="measure_object_size_shape",
            objects=nobjects,
        )
        return (features, measured_labels)

    def _feature_arrays_3d(self) -> ShapeFeatureArrays:
        labels = self.labels
        total_started_at = time.perf_counter()
        capture_array_fixture(
            "measure_object_size_shape_3d_input",
            labels=labels,
            calculate_advanced=np.asarray(self.calculate_advanced),
            calculate_zernikes=np.asarray(self.calculate_zernikes),
        )
        shape_backend = ShapeMeasurementBackendStrategy.for_memory_type(
            backend_provider=self.shape_backend_provider
        )
        features, measured_labels = shape_backend.feature_arrays_3d(
            labels,
            calculate_advanced=self.calculate_advanced,
            spacing=self.feature_source_voxel_spacing.spacing_for_ndim(labels.ndim),
        )
        runtime_profiler.log(
            "moss_features_3d_total",
            time.perf_counter() - total_started_at,
            function="measure_object_size_shape",
            objects=int(measured_labels.size),
        )
        return features, measured_labels


@dataclass(frozen=True)
class ShapeCoordinateFeatureFields:
    """AreaShape feature fields whose values live in object-label XY coordinates."""

    @staticmethod
    def x_fields() -> tuple[str, ...]:
        return (
            _shape_feature(MeasureObjectSizeShapeModule.MeasurementFeature.CENTER_X),
            _shape_feature(
                MeasureObjectSizeShapeModule.MeasurementFeature.BOUNDING_BOX_MINIMUM_X
            ),
            _shape_feature(
                MeasureObjectSizeShapeModule.MeasurementFeature.BOUNDING_BOX_MAXIMUM_X
            ),
        )

    @staticmethod
    def y_fields() -> tuple[str, ...]:
        return (
            _shape_feature(MeasureObjectSizeShapeModule.MeasurementFeature.CENTER_Y),
            _shape_feature(
                MeasureObjectSizeShapeModule.MeasurementFeature.BOUNDING_BOX_MINIMUM_Y
            ),
            _shape_feature(
                MeasureObjectSizeShapeModule.MeasurementFeature.BOUNDING_BOX_MAXIMUM_Y
            ),
        )

    @classmethod
    def apply_local_patch_offset(
        cls,
        feature_values: dict[str, np.ndarray],
        *,
        local_offset_yx: tuple[int, int],
    ) -> None:
        """Restore coordinates removed by sparse per-object patch extraction."""
        offset_y, offset_x = (int(value) for value in local_offset_yx)
        if offset_x:
            for field in cls.x_fields():
                if field in feature_values:
                    feature_values[field] = (
                        np.asarray(feature_values[field], dtype=float) + offset_x
                    )
        if offset_y:
            for field in cls.y_fields():
                if field in feature_values:
                    feature_values[field] = (
                        np.asarray(feature_values[field], dtype=float) + offset_y
                    )
