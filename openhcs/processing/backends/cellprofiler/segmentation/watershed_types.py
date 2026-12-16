from __future__ import annotations

from dataclasses import dataclass, replace
from enum import Enum

import numpy as np
from arraypipe.util.process_environment import parse_bool_string

from openhcs.processing.backends.cellprofiler.morphology_family.morph_stats import PlaneObjectCountStats
from openhcs.processing.backends.cellprofiler.shared.structuring_elements import (
    StructuringElement,
    StructuringElementInput,
    StructuringElementSize,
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
class WatershedInvocationRequest:
    """Single typed owner for the public Watershed behavior surface and runtime parameters."""

    image: np.ndarray
    watershed_method: WatershedMethod = WatershedMethod.DISTANCE
    declump_method: WatershedDeclumpMethod = WatershedDeclumpMethod.SHAPE
    seed_method: WatershedSeedMethod = WatershedSeedMethod.LOCAL
    use_advanced_settings: bool = True
    max_seeds: int = -1
    downsample: int = 1
    min_distance: int = 1
    min_intensity: float = 0.0
    footprint: int = 8
    connectivity: int = 1
    compactness: float = 0.0
    exclude_border: bool = False
    watershed_line: bool = False
    gaussian_sigma: float = 0.0
    structuring_element: StructuringElementInput = StructuringElement.DISK
    structuring_element_size: StructuringElementSize = 1

    def structuring_element_for(self, image_ndim: int) -> np.ndarray:
        """Build and validate the rank-matched structuring element array."""
        array = adapt_structuring_element_rank(
            build_structuring_element(
                self.structuring_element,
                self.structuring_element_size,
            ),
            image_ndim,
        )
        if array.ndim != image_ndim:
            raise ValueError(
                f"Watershed structuring element dimensionality must match the image; got structuring element ndim={array.ndim} for image ndim={image_ndim}."
            )
        return array

    def normalized_for(self, image_ndim: int) -> WatershedInvocationRequest:
        """Validate rank compatibility and apply basic-mode defaults when disabled."""
        self.structuring_element_for(image_ndim)
        if self.use_advanced_settings:
            return self
        return replace(
            self,
            seed_method=WatershedSeedMethod.LOCAL,
            max_seeds=-1,
            min_distance=1,
            min_intensity=0.0,
            connectivity=1,
            compactness=0.0,
            watershed_line=False,
            gaussian_sigma=0.0,
        )
