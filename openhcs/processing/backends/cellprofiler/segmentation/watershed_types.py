from __future__ import annotations

from dataclasses import dataclass
from enum import Enum
from typing import ClassVar

import numpy as np

from openhcs.core.object_labels.runtime_object_labels import object_label_dense_array
from openhcs.core.payload.image_shapes import trailing_spatial_factors
from openhcs.processing.backends.cellprofiler.shared.structuring_elements import (
    StructuringElement,
    adapt_structuring_element_rank,
    build_structuring_element,
)
from openhcs.utils.environment import parse_bool_string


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


def watershed_xy_downsample_factors(ndim: int, factor: int) -> tuple[int, ...]:
    """Return rank-matched factors that downsample only the XY image domain."""
    return tuple(
        (int(value) for value in trailing_spatial_factors(ndim, (factor, factor)))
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


@dataclass(frozen=True, slots=True)
class WatershedInputTopology:
    """Nominal owner for method-dependent Watershed input roles."""

    watershed_method: WatershedMethod
    declump_method: WatershedDeclumpMethod

    @classmethod
    def from_values(
        cls,
        watershed_method: WatershedMethod = WatershedMethod.DISTANCE,
        declump_method: WatershedDeclumpMethod = WatershedDeclumpMethod.SHAPE,
    ) -> WatershedInputTopology:
        return cls(
            watershed_method=watershed_method,
            declump_method=declump_method,
        )

    def includes_artifact_binding(
        self,
        binding: object,
        *,
        markers_binding: object,
        intensity_image_binding: object,
    ) -> bool:
        needs_markers = self.watershed_method is WatershedMethod.MARKERS
        needs_intensity = (
            self.watershed_method is WatershedMethod.INTENSITY
            or self.declump_method.uses_intensity
        )
        return (needs_markers or binding is not markers_binding) and (
            needs_intensity or binding is not intensity_image_binding
        )

    def special_inputs(
        self,
        values: tuple[object, ...],
    ) -> WatershedSpecialInputs:
        """Assign ordered auxiliary images to this topology's exact roles."""

        needs_markers = self.watershed_method is WatershedMethod.MARKERS
        needs_intensity = (
            self.watershed_method is WatershedMethod.INTENSITY
            or self.declump_method.uses_intensity
        )
        required_count = int(needs_markers) + int(needs_intensity)
        if len(values) not in (required_count, required_count + 1):
            raise ValueError(
                f"Watershed {self.watershed_method.value}/{self.declump_method.value} "
                f"topology requires {required_count} special image input(s) and "
                f"accepts one trailing mask; got {len(values)}."
            )
        position = 0
        markers = None
        if needs_markers:
            markers = values[position]
            position += 1
        intensity_image = None
        if needs_intensity:
            intensity_image = values[position]
            position += 1
        mask = values[position] if position < len(values) else None
        return WatershedSpecialInputs(
            intensity_image=intensity_image,
            markers=markers,
            mask=mask,
        )


class WatershedSeedMethod(str, Enum):
    """CellProfiler watershed seed detector family."""

    LOCAL = "local"
    REGIONAL = "regional"
    CONNECTED_COMPONENTS = "connected_components"


@dataclass(frozen=True, slots=True)
class WatershedSpecialInputs:
    """Method-resolved auxiliary images for one Watershed invocation."""

    intensity_image: object | None
    markers: object | None
    mask: object | None

    def for_resolved_inputs_execute(self):
        """Handle resolved_inputs presence for WatershedInvocationRequest.execute."""
        return None if self.intensity_image is None else watershed_image_array(self.intensity_image, parameter_name='intensity_image')

    def mask_array(self):
        """Handle resolved_inputs presence for WatershedInvocationRequest.execute."""
        return None if self.mask is None else watershed_image_array(self.mask, parameter_name='mask')

    def markers_array(self):
        """Handle resolved_inputs presence for WatershedInvocationRequest.execute."""
        return None if self.markers is None else watershed_image_array(self.markers, parameter_name='markers').astype(np.int32, copy=False)

    def watershed_inputs(self, image_array: np.ndarray) -> WatershedInputs:
        """Validate and bundle auxiliary arrays against ``image_array`` once."""
        intensity_image_array = self.for_resolved_inputs_execute()
        if (
            intensity_image_array is not None
            and intensity_image_array.shape != image_array.shape
        ):
            raise ValueError(
                "Watershed reference image shape must match the input image shape; "
                f"got intensity_image={intensity_image_array.shape!r}, "
                f"image={image_array.shape!r}."
            )
        binary = image_array.astype(bool, copy=False)
        raw_mask = self.mask_array()
        mask_array = (
            binary.astype(bool)
            if raw_mask is None
            else np.asarray(raw_mask, dtype=bool)
        )
        if mask_array.shape != image_array.shape:
            raise ValueError(
                f"Watershed mask shape must match the input image shape; got mask={mask_array.shape!r}, image={image_array.shape!r}."
            )
        return WatershedInputs(
            image=image_array,
            intensity_image=intensity_image_array,
            binary=binary,
            mask=mask_array,
            markers=self.markers_array(),
        )


@dataclass(frozen=True, slots=True)
class WatershedStats:
    """Watershed object-count measurement row."""

    slice_index: int
    object_count: int
    mean_area: float


def watershed_image_array(value: object, *, parameter_name: str) -> np.ndarray:
    """Return concrete NumPy image data for Watershed computation."""
    array = np.asarray(value)
    if array.ndim == 0:
        raise TypeError(
            f"Watershed {parameter_name} requires array-like image data, got {type(value).__name__}."
        )
    return array


@dataclass(frozen=True, slots=True)
class WatershedInputs:
    image: np.ndarray
    intensity_image: np.ndarray | None
    binary: np.ndarray
    mask: np.ndarray
    markers: np.ndarray | None

    def required_intensity_image(
        self,
        message: str = "Watershed intensity mode requires a declared reference image.",
    ) -> np.ndarray:
        if self.intensity_image is None:
            raise ValueError(message)
        return self.intensity_image

    def required_markers(self, message: str) -> np.ndarray:
        if self.markers is None:
            raise ValueError(message)
        return np.asarray(self.markers)

    def for_library_runtime(self, downsample: int) -> WatershedInputs:
        """Prepare binary, mask, marker, and optional intensity arrays for library mode."""
        from skimage.transform import downscale_local_mean

        working_image: np.ndarray = self.binary
        working_mask: np.ndarray = self.mask
        working_markers = (
            None
            if self.markers is None
            else object_label_dense_array(self.markers, dtype=np.int32)
        )
        working_intensity_image = (
            None
            if self.intensity_image is None
            else np.asarray(self.intensity_image)
        )
        if downsample > 1:
            factors = watershed_xy_downsample_factors(self.binary.ndim, downsample)
            working_image = downscale_local_mean(
                self.binary.astype(np.float32), factors
            )
            if working_intensity_image is not None:
                working_intensity_image = downscale_local_mean(
                    working_intensity_image.astype(np.float32), factors
                )
            working_mask = (
                downscale_local_mean(working_mask.astype(np.float32), factors) > 0
            )
            if working_markers is not None:
                working_markers = downscale_local_mean(
                    working_markers.astype(np.float32), factors
                )
        return WatershedInputs(
            image=working_image,
            intensity_image=working_intensity_image,
            binary=working_image,
            mask=working_mask,
            markers=working_markers,
        )

    def for_inputs_markers(self, parameters: WatershedParameters) -> np.ndarray:
        """Handle inputs presence for MarkerWatershedMethodStrategy.markers."""
        if self.markers is None:
            raise ValueError('Watershed marker mode requires marker labels.')
        markers = object_label_dense_array(self.markers, dtype=np.int32)
        if markers.shape != self.image.shape:
            raise ValueError(f'Watershed marker shape must match the input image shape; got markers={markers.shape!r}, image={self.image.shape!r}.')
        from skimage.morphology import dilation
        return dilation(markers, footprint=parameters.structuring_element).astype(np.int32, copy=False)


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
class WatershedParameters:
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
    min_distance: int
    min_intensity: float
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
