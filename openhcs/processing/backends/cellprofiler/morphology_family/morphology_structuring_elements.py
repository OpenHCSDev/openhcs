from __future__ import annotations

from dataclasses import dataclass
from enum import Enum

import numpy as np
from metaclass_registry import AutoRegisterMeta

from openhcs.core.object_labels.runtime_object_labels import (
    ObjectLabelValue,
    object_label_value_with_dense_labels,
)
from openhcs.core.payload.runtime_image_values import ImagePayloadMetadata
from openhcs.processing.backends.analysis.region_properties import LabelRegionPropertiesBackendStrategy
from openhcs.processing.backends.cellprofiler.morphology_family.morph_operation_strategies import OpenLineStructuringElement
from openhcs.processing.backends.cellprofiler.morphology_family.morph_stats import ObjectCountTransitionStats
from openhcs.processing.backends.cellprofiler.morphology_family.morph_strategies import ExpandShrinkOperationStrategy
from openhcs.processing.backends.cellprofiler.morphology_family.morphology_label_filters_numba import (
    filter_labels_by_area_numba,
    filter_labels_by_diameter_range_numba,
    filter_physical_border_objects_numba,
)
from openhcs.processing.backends.cellprofiler.morphology_family.morphology_types import ConnectedComponentConnectivity
from openhcs.processing.backends.cellprofiler.shared._preparation import CellProfilerCallableKernelPreparation
from openhcs.processing.backends.cellprofiler.shared.enum_attributes import CellProfilerEnumAttributeMixin


class MaskChoice(Enum):
    """MaskObjects mask source kind."""

    OBJECTS = "objects"
    IMAGE = "image"


@dataclass(frozen=True)
class ObjectRemovalTransitionStats(ObjectCountTransitionStats):
    """Object-count transition that also reports removed object count."""

    objects_removed: int


@dataclass(frozen=True)
class ResizeObjectsStats:
    slice_index: int
    original_height: int
    original_width: int
    new_height: int
    new_width: int
    object_count: int


@dataclass(frozen=True, kw_only=True)
class ResizeObjects3DStats(ResizeObjectsStats):
    original_depth: int
    new_depth: int


@dataclass(frozen=True)
class ErosionStats(ObjectRemovalTransitionStats):
    pass


@dataclass(frozen=True)
class DilationStats:
    slice_index: int
    object_count: int
    mean_area_before: float
    mean_area_after: float


@dataclass(frozen=True)
class DilationStats3D:
    object_count: int
    mean_volume_before: float
    mean_volume_after: float


@dataclass(frozen=True)
class CentroidStats:
    slice_index: int
    object_count: int


class HorizontalOpenLineStructuringElement(OpenLineStructuringElement):
    """Horizontal OPENLINES structuring element."""

    angle = 0

    def structure(self, line_length: int) -> np.ndarray:
        return np.ones((1, line_length), dtype=bool)


class RisingDiagonalOpenLineStructuringElement(OpenLineStructuringElement):
    """Rising diagonal OPENLINES structuring element."""

    angle = 45

    def structure(self, line_length: int) -> np.ndarray:
        return np.eye(line_length, dtype=bool)


class VerticalOpenLineStructuringElement(OpenLineStructuringElement):
    """Vertical OPENLINES structuring element."""

    angle = 90

    def structure(self, line_length: int) -> np.ndarray:
        return np.ones((line_length, 1), dtype=bool)


class FallingDiagonalOpenLineStructuringElement(OpenLineStructuringElement):
    """Falling diagonal OPENLINES structuring element."""

    angle = 135

    def structure(self, line_length: int) -> np.ndarray:
        return np.fliplr(np.eye(line_length, dtype=bool))


def face_connected_component_structure(ndim: int) -> np.ndarray:
    """Return the SciPy face-connectivity structure for an nd label image."""
    from scipy import ndimage as ndi

    return ndi.generate_binary_structure(ndim, 1)


def full_connected_component_structure(ndim: int) -> np.ndarray:
    """Return the full 3-wide neighborhood structure for an nd label image."""
    return np.ones((3,) * ndim, dtype=bool)


class FaceConnectedComponents(ConnectedComponentConnectivity):
    """Face-connected components."""

    connectivity = 1
    structure_builder = staticmethod(face_connected_component_structure)


class FullConnectedComponents(ConnectedComponentConnectivity):
    """Fully connected components over a 3-wide neighborhood."""

    connectivity = 2
    structure_builder = staticmethod(full_connected_component_structure)


class FillHolesOption(CellProfilerEnumAttributeMixin, Enum):
    """CellProfiler IdentifyPrimaryObjects hole-fill phase policy."""

    __cellprofiler_attribute_names__ = ("fill_before_declump", "fill_after_declump")
    NEVER = ("never", False, False)
    AFTER_BOTH = ("after_both", True, True)
    AFTER_DECLUMP = ("after_declump", False, True)

    def before_declump_requested(self, *, use_advanced_settings: bool) -> bool:
        """Return whether CP fills binary foreground holes before declumping."""
        return not use_advanced_settings or self.fill_before_declump

    def after_declump_requested(self, *, use_advanced_settings: bool) -> bool:
        """Return whether CP fills labeled-object holes after declumping/filtering."""
        return not use_advanced_settings or self.fill_after_declump


CELLPROFILER_LOW_RES_AUTO_MAXIMA_SUPPRESSION_SIZE = 7.0


@dataclass(frozen=True)
class DeclumpingMaximaGeometry:
    """CellProfiler declumping maxima resize and suppression geometry."""

    image_resize_factor: float
    suppress_size: float

    @classmethod
    def from_cellprofiler_settings(
        cls,
        *,
        min_diameter: int,
        low_res_maxima: bool,
        automatic_suppression: bool,
        maxima_suppression_size: float,
    ) -> DeclumpingMaximaGeometry:
        if min_diameter > 10 and low_res_maxima:
            image_resize_factor = 10.0 / float(min_diameter)
            if automatic_suppression:
                return cls(
                    image_resize_factor,
                    CELLPROFILER_LOW_RES_AUTO_MAXIMA_SUPPRESSION_SIZE,
                )
            return cls(
                image_resize_factor,
                manual_declumping_size(maxima_suppression_size) * image_resize_factor
                + 0.5,
            )
        if automatic_suppression:
            return cls(1.0, float(min_diameter) / 1.5)
        return cls(1.0, manual_declumping_size(maxima_suppression_size))


def manual_declumping_size(size: float) -> float:
    """Return the configured manual CP declumping size."""
    size = float(size)
    if size <= 0:
        return 0.0
    return size


def _border_component_ids(component_labels: np.ndarray) -> set[int]:
    border_values: list[np.ndarray] = []
    for axis in range(component_labels.ndim):
        border_values.append(np.take(component_labels, 0, axis=axis).ravel())
        border_values.append(np.take(component_labels, -1, axis=axis).ravel())
    return {
        int(component_id)
        for component_id in np.concatenate(border_values)
        if component_id != 0
    }


def _restore_eroded_objects_to_centroids(
    original: np.ndarray, eroded: np.ndarray
) -> None:
    """Preserve one centroid pixel for labels fully removed by shrinking."""
    region_props = LabelRegionPropertiesBackendStrategy.for_memory_type().measure_2d(
        original.astype(np.int32, copy=False)
    )
    if region_props.label.size == 0:
        return
    remaining_ids = set(
        (int(label_id) for label_id in np.unique(eroded) if label_id > 0)
    )
    for index, label_id in enumerate(region_props.label):
        label_int = int(label_id)
        if label_int in remaining_ids:
            continue
        cy = int(region_props.centroid_y[index])
        cx = int(region_props.centroid_x[index])
        eroded[cy, cx] = label_int


class ExpandOrShrinkObjectsKernelPreparation(
    CellProfilerCallableKernelPreparation, metaclass=AutoRegisterMeta
):
    """Own the persistent kernel cache work for expand_or_shrink_objects."""

    def execute(self) -> None:
        """Compile kernels used by common object expansion/shrink modes."""
        labels = np.zeros((16, 16), dtype=np.int32)
        labels[2:5, 3:7] = 1
        labels[8:12, 9:14] = 2
        points = np.zeros_like(labels)
        points[3, 5] = 1
        points[10, 12] = 2
        for strategy_type in ExpandShrinkOperationStrategy.__registry__.values():
            strategy = strategy_type()
            for fixture in (labels, points):
                strategy.apply(fixture, iterations=2, fill_holes=False)


@dataclass(frozen=True)
class MaskObjectsOutputLabels:
    """Typed MaskObjects label output preserving input object-label semantics."""

    source: ObjectLabelValue
    labels: np.ndarray

    def value(self) -> ObjectLabelValue:
        source_domain = self.source.object_label_domain()
        return object_label_value_with_dense_labels(
            self.source,
            self.labels,
            domain_declaration=source_domain.scope.present_ids_domain_declaration(
                self.source
            ),
        )


def dense_label_area_statistics(labels: np.ndarray) -> tuple[float, float, float]:
    """Return mean, median, and total positive-label area."""
    areas = np.bincount(np.asarray(labels).ravel())[1:]
    positive_areas = areas[areas > 0]
    if positive_areas.size == 0:
        return (0.0, 0.0, 0.0)
    return (
        float(np.mean(positive_areas)),
        float(np.median(positive_areas)),
        float(np.sum(positive_areas)),
    )


def filter_labels_below_minimum_diameter(
    labels: np.ndarray, min_diameter: float
) -> np.ndarray:
    min_area = np.pi * float(min_diameter) ** 2 / 4.0
    labels_array = np.ascontiguousarray(labels)
    areas = np.bincount(np.asarray(labels_array).ravel())
    return filter_labels_by_area_numba(
        labels_array, np.ascontiguousarray(areas), float(min_area), np.inf
    )


def filter_labels_above_maximum_diameter(
    labels: np.ndarray, max_diameter: float
) -> np.ndarray:
    max_area = np.pi * float(max_diameter) ** 2 / 4.0
    labels_array = np.ascontiguousarray(labels)
    areas = np.bincount(np.asarray(labels_array).ravel())
    return filter_labels_by_area_numba(
        labels_array, np.ascontiguousarray(areas), 0.0, float(max_area)
    )


def filter_labels_by_diameter_range(
    labels: np.ndarray, min_diameter: float, max_diameter: float
) -> tuple[np.ndarray, np.ndarray]:
    min_area = np.pi * float(min_diameter) ** 2 / 4.0
    max_area = np.pi * float(max_diameter) ** 2 / 4.0
    labels_array = np.ascontiguousarray(labels)
    areas = np.ascontiguousarray(np.bincount(np.asarray(labels_array).ravel()))
    return filter_labels_by_diameter_range_numba(
        labels_array, areas, float(min_area), float(max_area)
    )


def filter_physical_border_objects(
    labeled_image: np.ndarray,
    *,
    image_metadata: ImagePayloadMetadata = ImagePayloadMetadata(),
) -> tuple[np.ndarray, bool]:
    """Remove labels touching the physical border of one 2D label plane."""
    labeled_array = np.asarray(labeled_image)
    if labeled_array.ndim != 2:
        raise ValueError(
            "IdentifyPrimaryObjects border filtering requires one 2D label plane; "
            "the PURE_2D processing contract owns plane projection."
        )
    height, width = labeled_array.shape[:2]
    physical_edges = image_metadata.physical_border_edges_for_shape((height, width))
    return filter_physical_border_objects_numba(
        np.ascontiguousarray(labeled_array),
        bool(physical_edges[0]),
        bool(physical_edges[1]),
        bool(physical_edges[2]),
        bool(physical_edges[3]),
    )


def filter_masked_border_objects(
    labeled_image: np.ndarray,
    image_mask: np.ndarray,
    *,
    image_metadata: ImagePayloadMetadata = ImagePayloadMetadata(),
) -> np.ndarray:
    """Remove labels touching the border of an explicit binary image mask."""
    if image_metadata.mask_defines_border is False:
        return labeled_image
    from scipy import ndimage as ndi

    max_label = int(labeled_image.max())
    if max_label <= 0:
        return labeled_image
    mask = np.asarray(image_mask, dtype=bool)
    if mask.shape != labeled_image.shape:
        raise ValueError(
            f"IdentifyPrimaryObjects mask and label plane shapes must match exactly; got {mask.shape!r} and {labeled_image.shape!r}."
        )
    mask_border = np.logical_not(ndi.binary_erosion(mask, border_value=1)) & mask
    masked_border_labels = labeled_image[mask_border].astype(np.int64, copy=False)
    masked_border_histogram = np.bincount(
        masked_border_labels, minlength=max_label + 1
    )
    labels_to_remove = np.flatnonzero(masked_border_histogram[1:] > 0) + 1
    if labels_to_remove.size:
        labeled_image[np.isin(labeled_image, labels_to_remove)] = 0
    return labeled_image


def resize_object_labels_nearest(
    labels: np.ndarray, zoom_factors: tuple[float, ...]
) -> np.ndarray:
    """Resize dense object labels with SciPy order-0 nearest-neighbor geometry."""
    label_array = np.asarray(labels)
    target_shape = tuple(
        int(round(axis_size * zoom_factor))
        for axis_size, zoom_factor in zip(label_array.shape, zoom_factors, strict=True)
    )
    if any(axis_size <= 0 for axis_size in target_shape):
        from scipy.ndimage import zoom

        return zoom(label_array, zoom_factors, order=0, mode="nearest").astype(np.int32)
    resized = label_array
    for axis, target_size in enumerate(target_shape):
        source_size = resized.shape[axis]
        if source_size == target_size:
            continue
        if source_size == 1:
            source_indices = np.zeros(target_size, dtype=np.intp)
        elif target_size == 1:
            source_indices = np.zeros(1, dtype=np.intp)
        else:
            source_indices = np.rint(
                np.arange(target_size, dtype=np.float64)
                * float(source_size - 1)
                / float(target_size - 1)
            ).astype(np.intp)
        resized = np.take(resized, source_indices, axis=axis)
    return resized.astype(np.int32, copy=False)
