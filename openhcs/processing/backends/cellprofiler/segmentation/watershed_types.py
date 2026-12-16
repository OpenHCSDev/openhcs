from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass, replace
from enum import Enum
from typing import TypeVar

import numpy as np
from arraypipe.util.import_utils import optional_import_placeholder
from arraypipe.util.process_environment import parse_bool_string
from scipy.ndimage import label as ndi_label
from skimage.feature import peak_local_max
from skimage.morphology import binary_dilation

from openhcs.processing.backends.cellprofiler.morphology_family.morph_stats import PlaneObjectCountStats
from openhcs.processing.backends.cellprofiler.shared.structuring_elements import (
    StructuringElement,
    StructuringElementInput,
    StructuringElementSize,
    adapt_structuring_element_rank,
    build_structuring_element,
)

mahotas = optional_import_placeholder("mahotas")


_WatershedInputsT = TypeVar("_WatershedInputsT")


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


def _raise_unsupported_cp4_intensity(*_args: object, **_kwargs: object) -> tuple[np.ndarray, np.ndarray]:
    raise ValueError(f"Unsupported CP4 initial WatershedMethod: {WatershedMethod.INTENSITY!r}")


class WatershedMethod(str, Enum):
    """CellProfiler watershed surface source."""

    _seed_image_fn: Callable[[object, WatershedComputationImages], np.ndarray | None]
    _cp4_initial_fn: Callable[..., tuple[np.ndarray, np.ndarray]]

    DISTANCE = (
        "distance",
        lambda _inputs, computation: computation.for_computation_seed_image(),
        lambda inputs, params, *, distance_labels, marker_labels: distance_labels(inputs, params),
    )
    INTENSITY = (
        "intensity",
        lambda inputs, _computation: inputs.required_intensity_image(),
        _raise_unsupported_cp4_intensity,
    )
    MARKERS = (
        "markers",
        lambda _inputs, _computation: None,
        lambda inputs, params, *, distance_labels, marker_labels: marker_labels(inputs, params),
    )

    def __new__(
        cls,
        value: str,
        seed_image_fn: Callable[[object, WatershedComputationImages], np.ndarray | None],
        cp4_initial_fn: Callable[..., tuple[np.ndarray, np.ndarray]],
    ) -> WatershedMethod:
        member = str.__new__(cls, value)
        member._value_ = value
        member._seed_image_fn = seed_image_fn
        member._cp4_initial_fn = cp4_initial_fn
        return member

    @property
    def uses_markers(self) -> bool:
        return self is WatershedMethod.MARKERS

    @property
    def uses_intensity(self) -> bool:
        return self is WatershedMethod.INTENSITY

    def seed_image(
        self, inputs: object, computation: WatershedComputationImages
    ) -> np.ndarray | None:
        """Return the image used to derive watershed seeds."""
        return self._seed_image_fn(inputs, computation)

    def markers(
        self,
        inputs: object,
        computation: WatershedComputationImages,
        seed_method: WatershedSeedMethod,
        parameters: WatershedInvocationRequest,
    ) -> np.ndarray:
        """Return marker labels for this watershed seed source."""
        if self is WatershedMethod.MARKERS:
            return inputs.for_inputs_markers(parameters)
        seed_image = self.seed_image(inputs, computation)
        if seed_image is None:
            raise ValueError(f"{self.name} did not provide a seed image.")
        return seed_method.markers(seed_image, inputs, parameters)

    def cp4_initial_labels(
        self,
        inputs: _WatershedInputsT,
        parameters: WatershedInvocationRequest,
        *,
        distance_labels: Callable[
            [_WatershedInputsT, WatershedInvocationRequest], tuple[np.ndarray, np.ndarray]
        ],
        marker_labels: Callable[
            [_WatershedInputsT, WatershedInvocationRequest], tuple[np.ndarray, np.ndarray]
        ],
    ) -> tuple[np.ndarray, np.ndarray]:
        """Build CP4 initial watershed labels before advanced refinement."""
        return self._cp4_initial_fn(
            inputs,
            parameters,
            distance_labels=distance_labels,
            marker_labels=marker_labels,
        )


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


def _raise_no_declump_priority(*_args: object) -> np.ndarray:
    raise ValueError("No-declump watershed should label the binary input directly.")


class WatershedDeclumpMethod(str, Enum):
    """CellProfiler watershed declumping priority family."""

    _priority_fn: Callable[[object, WatershedComputationImages], np.ndarray]

    SHAPE = ("shape", lambda _inputs, computation: computation.for_computation_priority_image())
    INTENSITY = ("intensity", lambda inputs, _computation: 1.0 - inputs.required_intensity_image())
    NONE = ("none", _raise_no_declump_priority)

    def __new__(
        cls,
        value: str,
        priority_fn: Callable[[object, WatershedComputationImages], np.ndarray],
    ) -> WatershedDeclumpMethod:
        member = str.__new__(cls, value)
        member._value_ = value
        member._priority_fn = priority_fn
        return member

    @property
    def uses_intensity(self) -> bool:
        return self is WatershedDeclumpMethod.INTENSITY

    @property
    def uses_shape(self) -> bool:
        return self is WatershedDeclumpMethod.SHAPE

    @property
    def skips_declumping(self) -> bool:
        return self is WatershedDeclumpMethod.NONE

    def priority_image(
        self, inputs: object, computation: WatershedComputationImages
    ) -> np.ndarray:
        """Return the skimage watershed input image."""
        return self._priority_fn(inputs, computation)


def _dilated_seed_markers(
    seeds: np.ndarray,
    seed_ndim: int,
    parameters: WatershedInvocationRequest,
) -> np.ndarray:
    dilated = binary_dilation(seeds, parameters.structuring_element_for(seed_ndim))
    markers, _count = ndi_label(dilated)
    return markers.astype(np.int32, copy=False)


def _local_seed_markers(
    seed_image: np.ndarray,
    inputs: object,
    parameters: WatershedInvocationRequest,
) -> np.ndarray:
    coords = peak_local_max(
        seed_image,
        min_distance=parameters.min_distance,
        footprint=np.ones((parameters.footprint,) * inputs.image.ndim),
        threshold_rel=parameters.min_intensity,
        num_peaks=parameters.max_seeds if parameters.max_seeds != -1 else np.inf,
        exclude_border=False,
    )
    seeds = np.zeros(seed_image.shape, dtype=bool)
    seeds[tuple(coords.T)] = True
    return _dilated_seed_markers(seeds, seed_image.ndim, parameters)


def _regional_seed_markers(
    seed_image: np.ndarray,
    _inputs: object,
    parameters: WatershedInvocationRequest,
) -> np.ndarray:
    maxima_footprint = np.ones((parameters.footprint,) * seed_image.ndim)
    seeds = mahotas.regmax(seed_image, maxima_footprint)
    return _dilated_seed_markers(seeds, seed_image.ndim, parameters)


def _connected_component_markers(
    _seed_image: np.ndarray,
    inputs: object,
    _parameters: WatershedInvocationRequest,
) -> np.ndarray:
    markers, _count = ndi_label(inputs.mask)
    return markers.astype(np.int32, copy=False)


class WatershedSeedMethod(str, Enum):
    """CellProfiler watershed seed detector family."""

    _markers_fn: Callable[[np.ndarray, object, WatershedInvocationRequest], np.ndarray]

    LOCAL = ("local", _local_seed_markers)
    REGIONAL = ("regional", _regional_seed_markers)
    CONNECTED_COMPONENTS = ("connected_components", _connected_component_markers)

    def __new__(
        cls,
        value: str,
        markers_fn: Callable[[np.ndarray, object, WatershedInvocationRequest], np.ndarray],
    ) -> WatershedSeedMethod:
        member = str.__new__(cls, value)
        member._value_ = value
        member._markers_fn = markers_fn
        return member

    def markers(
        self,
        seed_image: np.ndarray,
        inputs: object,
        parameters: WatershedInvocationRequest,
    ) -> np.ndarray:
        """Return marker labels for the supplied seed image."""
        return self._markers_fn(seed_image, inputs, parameters)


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
