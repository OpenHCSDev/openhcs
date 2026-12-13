from __future__ import annotations

from dataclasses import dataclass
from enum import Enum
from typing import ClassVar

import numpy as np
from arraypipe.util.process_environment import parse_bool_string

from openhcs.processing.backends.cellprofiler.morphology_family.morph_stats import PlaneObjectCountStats
from openhcs.processing.backends.cellprofiler.shared.field_mixins import (
    MinDistanceIntensityFieldsMixin,
)
from openhcs.processing.backends.cellprofiler.shared.structuring_elements import (
    StructuringElement,
    adapt_structuring_element_rank,
    build_structuring_element,
)


def parse_watershed_border_exclusion(value: str) -> bool:
    """Parse legacy and current Watershed border-exclusion settings."""

    result = parse_bool_string(value)
    if result is not None:
        return result
    pixel_count = int(value)
    if pixel_count == 0:
        return False
    raise ValueError(
        f"OpenHCS Watershed only supports CellProfiler border exclusion as a boolean edge clear, got pixel border width {pixel_count!r}."
    )


class WatershedMethod(str, Enum):
    """CellProfiler watershed surface source."""

    DISTANCE = "distance"
    INTENSITY = "intensity"
    MARKERS = "markers"


def watershed_regionprops_stats(labels: np.ndarray) -> tuple[int, float]:
    """Return object count and mean area over skimage-supported spatial labels."""
    labels_array = np.asarray(labels)
    spatial_rank = min(labels_array.ndim, 3)
    if labels_array.ndim == spatial_rank:
        object_count = int(np.max(labels_array, initial=0))
        if object_count == 0:
            return (0, 0.0)
        return (
            object_count,
            float(np.count_nonzero(labels_array) / object_count),
        )
    else:
        leading_shape = labels_array.shape[: labels_array.ndim - spatial_rank]
        area_batches: list[np.ndarray] = []
        for leading_index in np.ndindex(leading_shape):
            batch_areas = watershed_label_areas(labels_array[leading_index])
            if batch_areas.size:
                area_batches.append(batch_areas)
        areas = np.concatenate(area_batches) if area_batches else np.asarray(())
    return (int(areas.size), float(np.mean(areas) if areas.size else 0.0))


def watershed_label_areas(labels: np.ndarray) -> np.ndarray:
    """Return positive-label voxel counts for one spatial label domain."""
    positive_labels = np.asarray(labels).reshape(-1)
    positive_labels = positive_labels[positive_labels > 0]
    if positive_labels.size == 0:
        return np.asarray((), dtype=np.int64)
    counts = np.bincount(positive_labels.astype(np.int64, copy=False))
    return counts[counts > 0]


class WatershedDeclumpMethod(str, Enum):
    """CellProfiler watershed declumping priority family."""

    SHAPE = "shape"
    INTENSITY = "intensity"
    NONE = "none"

    @property
    def uses_intensity(self) -> bool:
        return self is WatershedDeclumpMethod.INTENSITY

    @property
    def uses_shape(self) -> bool:
        return self is WatershedDeclumpMethod.SHAPE

    @property
    def skips_declumping(self) -> bool:
        return self is WatershedDeclumpMethod.NONE


class WatershedSeedMethod(str, Enum):
    """CellProfiler watershed seed detector family."""

    LOCAL = "local"
    REGIONAL = "regional"
    CONNECTED_COMPONENTS = "connected_components"


@dataclass(frozen=True, slots=True)
class WatershedStats(PlaneObjectCountStats):
    """Watershed object-count measurement row."""

    mean_area: float


@dataclass(frozen=True, slots=True)
class WatershedComputationImages:
    input_image: np.ndarray
    mask: np.ndarray | None
    markers: np.ndarray | None
    distance: np.ndarray | None

    def for_computation_priority_image(self) -> np.ndarray:
        """Handle computation presence for ShapeWatershedDeclumpStrategy.priority_image."""
        if self.distance is None:
            raise ValueError('Shape declumping requires a distance image.')
        watershed_input = -self.distance
        return watershed_input - watershed_input.min()

    def for_computation_seed_image(self) -> np.ndarray:
        """Handle computation presence for DistanceWatershedMethodStrategy.seed_image."""
        if self.distance is None:
            raise ValueError('Distance watershed seed method requires a distance image.')
        return self.distance


@dataclass(frozen=True, slots=True)
class WatershedParameters(MinDistanceIntensityFieldsMixin):
    """Normalized Watershed settings consumed by runtime strategies."""

    BASIC_SEED_METHOD: ClassVar[WatershedSeedMethod] = WatershedSeedMethod.LOCAL
    BASIC_MAX_SEEDS: ClassVar[int] = -1
    BASIC_MIN_DISTANCE: ClassVar[int] = 1
    BASIC_MIN_INTENSITY: ClassVar[float] = 0.0
    BASIC_CONNECTIVITY: ClassVar[int] = 1
    BASIC_COMPACTNESS: ClassVar[float] = 0.0
    BASIC_WATERSHED_LINE: ClassVar[bool] = False
    BASIC_GAUSSIAN_SIGMA: ClassVar[float] = 0.0
    method: WatershedMethod
    declump_method: WatershedDeclumpMethod
    seed_method: WatershedSeedMethod
    use_advanced_settings: bool
    max_seeds: int
    downsample: int
    footprint: int
    connectivity: int
    compactness: float
    exclude_border: bool
    watershed_line: bool
    gaussian_sigma: float
    structuring_element: np.ndarray

    @classmethod
    def basic_default_values(cls) -> dict[str, object]:
        """Return source-verified CellProfiler basic-mode defaults."""
        return {
            "seed_method": cls.BASIC_SEED_METHOD,
            "max_seeds": cls.BASIC_MAX_SEEDS,
            "min_distance": cls.BASIC_MIN_DISTANCE,
            "min_intensity": cls.BASIC_MIN_INTENSITY,
            "connectivity": cls.BASIC_CONNECTIVITY,
            "compactness": cls.BASIC_COMPACTNESS,
            "watershed_line": cls.BASIC_WATERSHED_LINE,
            "gaussian_sigma": cls.BASIC_GAUSSIAN_SIGMA,
        }

    @classmethod
    def from_settings(
        cls,
        *,
        image_ndim: int,
        watershed_method: WatershedMethod,
        declump_method: WatershedDeclumpMethod,
        seed_method: WatershedSeedMethod,
        use_advanced_settings: bool,
        max_seeds: int,
        downsample: int,
        min_distance: int,
        min_intensity: float,
        footprint: int,
        connectivity: int,
        compactness: float,
        exclude_border: bool,
        watershed_line: bool,
        gaussian_sigma: float,
        structuring_element: StructuringElement,
        structuring_element_size: int,
    ) -> WatershedParameters:
        """Return the single normalized parameter contract for watershed execution."""
        structuring_element_array = adapt_structuring_element_rank(
            build_structuring_element(
                structuring_element,
                structuring_element_size,
            ),
            image_ndim,
        )
        if structuring_element_array.ndim != image_ndim:
            raise ValueError(
                f"Watershed structuring element dimensionality must match the image; got structuring element ndim={structuring_element_array.ndim} for image ndim={image_ndim}."
            )
        if not use_advanced_settings:
            return cls(
                method=watershed_method,
                declump_method=declump_method,
                seed_method=cls.BASIC_SEED_METHOD,
                use_advanced_settings=False,
                max_seeds=cls.BASIC_MAX_SEEDS,
                downsample=downsample,
                min_distance=cls.BASIC_MIN_DISTANCE,
                min_intensity=cls.BASIC_MIN_INTENSITY,
                footprint=footprint,
                connectivity=cls.BASIC_CONNECTIVITY,
                compactness=cls.BASIC_COMPACTNESS,
                exclude_border=exclude_border,
                watershed_line=cls.BASIC_WATERSHED_LINE,
                gaussian_sigma=cls.BASIC_GAUSSIAN_SIGMA,
                structuring_element=structuring_element_array,
            )
        return cls(
            method=watershed_method,
            declump_method=declump_method,
            seed_method=seed_method,
            use_advanced_settings=True,
            max_seeds=max_seeds,
            downsample=downsample,
            min_distance=min_distance,
            min_intensity=min_intensity,
            footprint=footprint,
            connectivity=connectivity,
            compactness=compactness,
            exclude_border=exclude_border,
            watershed_line=watershed_line,
            gaussian_sigma=gaussian_sigma,
            structuring_element=structuring_element_array,
        )
