from dataclasses import dataclass
from typing import Optional

import numpy as np
from scipy import ndimage as ndi
from skimage.feature import peak_local_max
from skimage.morphology import h_maxima
from skimage.segmentation import watershed


def _label_binary_components(
    binary: np.ndarray,
    *,
    watershed_large_objects: bool,
    watershed_split_size: int,
    watershed_max_size: int | float,
    watershed_min_distance: int,
    watershed_footprint_size: int,
    watershed_peak_prominence: float = 0.0,
    watershed_marker_image: Optional[np.ndarray] = None,
    watershed_marker_smoothing_sigma: float = 0.0,
    watershed_marker_peak_prominence: float = 0.0,
) -> np.ndarray:
    """Label a binary mask and optionally split large connected components."""

    return _label_binary_component_stages(
        binary,
        watershed_large_objects=watershed_large_objects,
        watershed_split_size=watershed_split_size,
        watershed_max_size=watershed_max_size,
        watershed_min_distance=watershed_min_distance,
        watershed_footprint_size=watershed_footprint_size,
        watershed_peak_prominence=watershed_peak_prominence,
        watershed_marker_image=watershed_marker_image,
        watershed_marker_smoothing_sigma=watershed_marker_smoothing_sigma,
        watershed_marker_peak_prominence=watershed_marker_peak_prominence,
    ).output_labels


@dataclass(frozen=True)
class BinaryComponentStages:
    """Connected-component identities before and after optional splitting."""

    source_labels: np.ndarray
    output_labels: np.ndarray
    source_component_by_output: np.ndarray


def _label_binary_component_stages(
    binary: np.ndarray,
    *,
    watershed_large_objects: bool,
    watershed_split_size: int,
    watershed_max_size: int | float,
    watershed_min_distance: int,
    watershed_footprint_size: int,
    watershed_peak_prominence: float = 0.0,
    watershed_marker_image: Optional[np.ndarray] = None,
    watershed_marker_smoothing_sigma: float = 0.0,
    watershed_marker_peak_prominence: float = 0.0,
) -> BinaryComponentStages:
    """Retain source-component lineage across optional watershed splitting."""

    source_labels, num_objects = ndi.label(binary)
    output_labels = source_labels
    if watershed_large_objects and num_objects > 0:
        output_labels = _watershed_large_objects(
            source_labels,
            split_size=watershed_split_size,
            watershed_max_size=watershed_max_size,
            min_distance=watershed_min_distance,
            footprint_size=watershed_footprint_size,
            peak_prominence=watershed_peak_prominence,
            marker_image=watershed_marker_image,
            marker_smoothing_sigma=watershed_marker_smoothing_sigma,
            marker_peak_prominence=watershed_marker_peak_prominence,
        )
    source_labels = source_labels.astype(np.int32, copy=False)
    output_labels = output_labels.astype(np.int32, copy=False)
    source_component_by_output = np.zeros(
        int(output_labels.max()) + 1,
        dtype=np.int32,
    )
    foreground = output_labels > 0
    np.maximum.at(
        source_component_by_output,
        output_labels[foreground],
        source_labels[foreground],
    )
    return BinaryComponentStages(
        source_labels,
        output_labels,
        source_component_by_output,
    )


def _relabel_by_keep_mask(labeled: np.ndarray, keep_mask: np.ndarray) -> np.ndarray:
    """Apply a boolean label keep mask and produce dense int32 labels."""
    if keep_mask.size:
        keep_mask[0] = False

    kept_count = int(np.count_nonzero(keep_mask))
    if kept_count == 0:
        return np.zeros_like(labeled, dtype=np.int32)

    remap = np.zeros(keep_mask.shape[0], dtype=np.int32)
    remap[keep_mask] = np.arange(1, kept_count + 1, dtype=np.int32)
    return remap[labeled]


def _watershed_large_objects(
    labeled: np.ndarray,
    split_size: int,
    watershed_max_size: int | float,
    min_distance: int,
    footprint_size: int,
    peak_prominence: float = 0.0,
    marker_image: Optional[np.ndarray] = None,
    marker_smoothing_sigma: float = 0.0,
    marker_peak_prominence: float = 0.0,
) -> np.ndarray:
    """Split components above split_size and at or below watershed_max_size."""
    counts = np.bincount(labeled.ravel())
    split_mask = (counts > split_size) & (counts <= watershed_max_size)
    if split_mask.size:
        split_mask[0] = False

    split_labels = np.flatnonzero(split_mask)
    if split_labels.size == 0:
        return labeled.astype(np.int32, copy=False)

    footprint = np.ones((footprint_size, footprint_size), dtype=bool)

    def peak_coordinates(
        surface: np.ndarray,
        component: np.ndarray,
        prominence: float,
    ) -> np.ndarray:
        peak_support = h_maxima(surface, prominence) if prominence > 0.0 else component
        peak_components, _ = ndi.label(peak_support & component)
        return peak_local_max(
            surface,
            min_distance=min_distance,
            footprint=footprint,
            labels=peak_components,
            num_peaks_per_label=1 if prominence > 0.0 else np.inf,
            exclude_border=False,
        )

    marker_array = None
    if marker_image is not None:
        marker_array = np.asarray(marker_image, dtype=float)
        if marker_array.shape != labeled.shape:
            raise ValueError("watershed marker image must match the label plane")

    output = labeled.astype(np.int32, copy=True)
    object_slices = ndi.find_objects(labeled)
    next_label = int(labeled.max()) + 1
    minimum_fragment_area = max(1, int(np.floor(split_size / 2.0)))

    for label_id in split_labels:
        component_slice = object_slices[label_id - 1]
        if component_slice is None:
            continue

        component = labeled[component_slice] == label_id
        filled_component = ndi.binary_fill_holes(component)
        distance = ndi.distance_transform_edt(np.pad(filled_component, 1))[1:-1, 1:-1]
        shape_seeds = peak_coordinates(distance, component, peak_prominence)
        substantial_hole = (
            np.count_nonzero(filled_component) - np.count_nonzero(component)
            >= minimum_fragment_area
        )

        marker_surface = None
        intensity_seeds = np.empty((0, 2), dtype=np.intp)
        if marker_array is not None and not substantial_hole:
            marker_component = marker_array[component_slice]
            if marker_smoothing_sigma > 0.0:
                weights = ndi.gaussian_filter(
                    component.astype(float), marker_smoothing_sigma
                )
                weighted = ndi.gaussian_filter(
                    np.where(component, marker_component, 0.0),
                    marker_smoothing_sigma,
                )
                marker_surface = np.divide(
                    weighted,
                    weights,
                    out=np.zeros_like(weighted),
                    where=weights > np.finfo(float).eps,
                )
            else:
                marker_surface = marker_component
            intensity_seeds = peak_coordinates(
                marker_surface,
                component,
                marker_peak_prominence,
            )

        use_intensity = marker_surface is not None
        seeds = intensity_seeds if use_intensity else shape_seeds
        if len(seeds) <= 1:
            continue

        markers = np.zeros_like(component, dtype=np.int32)
        markers[seeds[:, 0], seeds[:, 1]] = np.arange(1, len(seeds) + 1)
        split_surface = marker_surface if use_intensity else distance
        component_splits = watershed(-split_surface, markers, mask=component)
        if use_intensity:
            fragment_areas = np.bincount(component_splits.ravel())[1:]
            if np.any(fragment_areas < minimum_fragment_area):
                continue

        output_view = output[component_slice]
        output_view[component] = 0
        for split_label in range(1, int(component_splits.max()) + 1):
            output_view[component_splits == split_label] = next_label
            next_label += 1

    return output
