from __future__ import annotations

from abc import ABC, abstractmethod
import math
from dataclasses import dataclass

import numpy as np
from scipy import ndimage as ndi

from openhcs.processing.backends.analysis.binary_component_segmentation import (
    _label_binary_component_stages,
    _relabel_by_keep_mask,
)
from openhcs.processing.backends.analysis.metaxpress_utils import (
    local_background_response,
    odd_size,
)


class MetaXpressWidthBoundedSettings(ABC):
    """MetaXpress settings bounded by a maximum feature width in micrometers."""

    __slots__ = ()

    @property
    @abstractmethod
    def maximum_width_um(self) -> float: ...

    def at_scale(self, coordinate_scale: float) -> MetaXpressPixelWidths:
        """Bind this width-bounded declaration to one pixel coordinate scale."""
        return MetaXpressPixelWidths(
            width_settings=self,
            pixel_coordinate_scale=coordinate_scale,
        )


@dataclass(frozen=True, slots=True)
class MetaXpressPixelWidths:
    """MetaXpress width-bounded settings bound to one pixel coordinate scale."""

    width_settings: MetaXpressWidthBoundedSettings
    pixel_coordinate_scale: float

    @property
    def maximum_width_px(self) -> float:
        """Project this declaration's maximum width into image pixels."""
        return self.width_settings.maximum_width_um / self.pixel_coordinate_scale


@dataclass(frozen=True, slots=True)
class MetaXpressWavelengthPixelWidths(MetaXpressPixelWidths):
    """Wavelength detection settings bound to one pixel coordinate scale."""

    width_settings: MetaXpressWavelengthSettings

    @property
    def minimum_width_px(self) -> float:
        """Project this wavelength's lower width into image pixels."""
        return self.width_settings.approx_min_width / self.pixel_coordinate_scale


@dataclass(frozen=True)
class MetaXpressWavelengthSettings(MetaXpressWidthBoundedSettings):
    """User-facing MetaXpress-style detection settings for one wavelength."""

    channel_index: int = 0
    """Zero-based index of this wavelength in the channel stack."""

    approx_min_width: float = 5.0
    """Approximate minimum short-axis width in micrometers."""

    approx_max_width: float = 30.0
    """Approximate maximum short-axis width in micrometers."""

    intensity_above_local_background: float = 100.0
    """Minimum raw-intensity difference above adaptive local background."""

    @property
    def maximum_width_um(self) -> float:
        return self.approx_max_width

    def at_scale(self, coordinate_scale: float) -> MetaXpressWavelengthPixelWidths:
        """Bind this wavelength declaration to one pixel coordinate scale."""
        return MetaXpressWavelengthPixelWidths(
            width_settings=self,
            pixel_coordinate_scale=coordinate_scale,
        )

    def validate(self, name: str) -> None:
        """Validate one wavelength's complete public settings block."""

        if self.channel_index < 0:
            raise ValueError(f"{name}.channel_index must be >= 0")
        if not np.isfinite(self.approx_min_width) or self.approx_min_width <= 0:
            raise ValueError(f"{name}.approx_min_width must be > 0")
        if (
            not np.isfinite(self.approx_max_width)
            or self.approx_max_width < self.approx_min_width
        ):
            raise ValueError(
                f"{name}.approx_max_width must be >= {name}.approx_min_width"
            )
        if (
            not np.isfinite(self.intensity_above_local_background)
            or self.intensity_above_local_background < 0
        ):
            raise ValueError(f"{name}.intensity_above_local_background must be >= 0")


@dataclass(frozen=True)
class LabelShapeStatistics:
    """Vectorized per-label geometry indexed by the label value."""

    counts: np.ndarray
    centroid_rows_px: np.ndarray
    centroid_columns_px: np.ndarray
    major_axis_lengths_px: np.ndarray
    minor_axis_lengths_px: np.ndarray


@dataclass(frozen=True)
class RoundObjectSegmentationStages:
    """Exact pre-filter labels and acceptance evidence for round objects."""

    prefilter_labels: np.ndarray
    source_component_by_label: np.ndarray
    shape_statistics: LabelShapeStatistics
    peak_response_by_label: np.ndarray
    mean_response_by_label: np.ndarray
    width_keep_mask: np.ndarray
    adjacent_satellite_mask: np.ndarray

    @property
    def keep_mask(self) -> np.ndarray:
        return self.width_keep_mask & ~self.adjacent_satellite_mask

    @property
    def accepted_labels(self) -> np.ndarray:
        return _relabel_by_keep_mask(self.prefilter_labels, self.keep_mask)


def segment_metaxpress_round_objects(
    slice_data: np.ndarray,
    settings: MetaXpressWavelengthSettings,
    coordinate_scale: float,
) -> np.ndarray:
    """Segment bright round objects using shared MetaXpress-style controls."""
    return round_object_segmentation_stages(
        slice_data, settings, coordinate_scale
    ).accepted_labels


def round_object_segmentation_stages(
    slice_data: np.ndarray,
    settings: MetaXpressWavelengthSettings,
    coordinate_scale: float,
) -> RoundObjectSegmentationStages:
    """Run the shared detector once and retain its exact acceptance evidence."""

    scaled = settings.at_scale(coordinate_scale)
    min_width_px = scaled.minimum_width_px
    max_width_px = scaled.maximum_width_px
    intensity_above_background = local_background_response(
        slice_data,
        object_width_px=max_width_px,
        bright_objects=True,
    )
    binary = intensity_above_background >= settings.intensity_above_local_background

    minimum_pair_area = max(
        1,
        int(np.ceil(2.0 * np.pi * (min_width_px / 2.0) ** 2)),
    )
    seed_spacing = max(1, int(round(min_width_px / 2.0)))
    seed_footprint = odd_size(max(1.0, min_width_px / 2.0))
    seed_prominence = max(1.0, min_width_px / 4.0)
    intensity_smoothing_sigma = max(0.5, min_width_px / 4.0)
    component_stages = _label_binary_component_stages(
        binary,
        watershed_large_objects=True,
        watershed_split_size=minimum_pair_area,
        watershed_max_size=math.inf,
        watershed_min_distance=seed_spacing,
        watershed_footprint_size=seed_footprint,
        watershed_peak_prominence=seed_prominence,
        watershed_marker_image=intensity_above_background,
        watershed_marker_smoothing_sigma=intensity_smoothing_sigma,
        watershed_marker_peak_prominence=(
            settings.intensity_above_local_background / 4.0
        ),
    )
    labeled = component_stages.output_labels

    shape_statistics = _shape_statistics_by_label(labeled)
    peak_response, mean_response = _response_statistics_by_label(
        labeled,
        intensity_above_background,
    )
    width_keep_mask = (shape_statistics.minor_axis_lengths_px >= min_width_px) & (
        shape_statistics.minor_axis_lengths_px <= max_width_px
    )
    if width_keep_mask.size:
        width_keep_mask[0] = False
    adjacent_satellite_mask = _adjacent_satellite_mask(
        labeled,
        shape_statistics.counts,
        peak_response,
        width_keep_mask,
        maximum_candidate_area=minimum_pair_area,
        minimum_core_response=(2.0 * settings.intensity_above_local_background),
        maximum_gap_px=seed_spacing,
    )
    return RoundObjectSegmentationStages(
        labeled,
        component_stages.source_component_by_output,
        shape_statistics,
        peak_response,
        mean_response,
        width_keep_mask,
        adjacent_satellite_mask,
    )


def _adjacent_satellite_mask(
    labeled: np.ndarray,
    counts: np.ndarray,
    peak_response: np.ndarray,
    width_keep_mask: np.ndarray,
    *,
    maximum_candidate_area: int,
    minimum_core_response: float,
    maximum_gap_px: int,
) -> np.ndarray:
    """Identify small weak fragments adjacent to a supported round object.

    The rule is deliberately conjunctive: an object must already pass the
    declared width gate, lack a supported intensity core, be smaller than the
    area needed for two minimum-width nuclei, and sit within the existing
    watershed seed spacing of a larger width-accepted object with a supported
    core. Isolated faint objects are retained for downstream QA rather than
    being rejected by intensity alone.
    """

    if labeled.ndim != 2:
        raise ValueError("Adjacent-satellite detection requires a 2D label plane")
    if not (
        counts.shape == peak_response.shape == width_keep_mask.shape
        and counts.shape[0] == int(labeled.max()) + 1
    ):
        raise ValueError("Adjacent-satellite evidence must share label indexing")
    if maximum_gap_px < 1:
        raise ValueError("maximum_gap_px must be >= 1")

    weak_small = (
        width_keep_mask
        & (counts < maximum_candidate_area)
        & (peak_response < minimum_core_response)
    )
    if weak_small.size:
        weak_small[0] = False
    candidates = np.flatnonzero(weak_small)
    rejected = np.zeros_like(width_keep_mask, dtype=bool)
    if not len(candidates):
        return rejected

    offsets = np.arange(-maximum_gap_px, maximum_gap_px + 1)
    offset_rows, offset_columns = np.meshgrid(offsets, offsets, indexing="ij")
    neighborhood = (
        np.square(offset_rows) + np.square(offset_columns) <= maximum_gap_px**2
    )
    object_slices = ndi.find_objects(labeled)
    for candidate in candidates:
        object_slice = object_slices[candidate - 1]
        if object_slice is None:
            continue
        expanded_slice = tuple(
            slice(
                max(0, axis_slice.start - maximum_gap_px),
                min(axis_size, axis_slice.stop + maximum_gap_px),
            )
            for axis_slice, axis_size in zip(
                object_slice,
                labeled.shape,
                strict=True,
            )
        )
        local_labels = labeled[expanded_slice]
        nearby = ndi.binary_dilation(
            local_labels == candidate,
            structure=neighborhood,
        )
        neighbor_labels = np.unique(
            local_labels[nearby & (local_labels != 0) & (local_labels != candidate)]
        )
        if np.any(
            width_keep_mask[neighbor_labels]
            & (counts[neighbor_labels] >= maximum_candidate_area)
            & (peak_response[neighbor_labels] >= minimum_core_response)
        ):
            rejected[candidate] = True
    return rejected


def _shape_statistics_by_label(labeled: np.ndarray) -> LabelShapeStatistics:
    """Return vectorized geometry indexed by 2D object label."""

    labels = np.asarray(labeled)
    if labels.ndim != 2:
        raise ValueError(
            f"Object axis lengths require a 2D label image, got shape {labels.shape}."
        )
    label_count = int(labels.max())
    output_size = label_count + 1
    flat_labels = labels.ravel()
    foreground_indices = np.flatnonzero(flat_labels)
    if not len(foreground_indices):
        empty = np.zeros(output_size, dtype=float)
        return LabelShapeStatistics(
            empty,
            empty.copy(),
            empty.copy(),
            empty.copy(),
            empty.copy(),
        )

    object_labels = flat_labels[foreground_indices]
    rows = (foreground_indices // labels.shape[1]).astype(float, copy=False)
    columns = (foreground_indices % labels.shape[1]).astype(float, copy=False)
    counts = np.bincount(object_labels, minlength=output_size).astype(float)
    row_sums = np.bincount(object_labels, weights=rows, minlength=output_size)
    column_sums = np.bincount(
        object_labels,
        weights=columns,
        minlength=output_size,
    )
    mean_rows = np.divide(
        row_sums,
        counts,
        out=np.zeros(output_size, dtype=float),
        where=counts > 0,
    )
    mean_columns = np.divide(
        column_sums,
        counts,
        out=np.zeros(output_size, dtype=float),
        where=counts > 0,
    )
    row_variances = np.divide(
        np.bincount(
            object_labels,
            weights=rows * rows,
            minlength=output_size,
        ),
        counts,
        out=np.zeros(output_size, dtype=float),
        where=counts > 0,
    ) - np.square(mean_rows)
    column_variances = np.divide(
        np.bincount(
            object_labels,
            weights=columns * columns,
            minlength=output_size,
        ),
        counts,
        out=np.zeros(output_size, dtype=float),
        where=counts > 0,
    ) - np.square(mean_columns)
    covariance = np.divide(
        np.bincount(
            object_labels,
            weights=rows * columns,
            minlength=output_size,
        ),
        counts,
        out=np.zeros(output_size, dtype=float),
        where=counts > 0,
    ) - (mean_rows * mean_columns)
    discriminant = np.sqrt(
        np.maximum(
            0.0,
            np.square(row_variances - column_variances) + 4.0 * np.square(covariance),
        )
    )
    major_variances = np.maximum(
        0.0,
        0.5 * (row_variances + column_variances + discriminant),
    )
    minor_variances = np.maximum(
        0.0,
        0.5 * (row_variances + column_variances - discriminant),
    )
    return LabelShapeStatistics(
        counts,
        mean_rows,
        mean_columns,
        4.0 * np.sqrt(major_variances),
        4.0 * np.sqrt(minor_variances),
    )


def _response_statistics_by_label(
    labeled: np.ndarray,
    response: np.ndarray,
) -> tuple[np.ndarray, np.ndarray]:
    """Return peak and mean response values indexed by object label."""

    if response.shape != labeled.shape:
        raise ValueError("Response image must match the object-label plane")
    output_size = int(labeled.max()) + 1
    foreground = labeled > 0
    if not np.any(foreground):
        empty = np.zeros(output_size, dtype=float)
        return empty, empty.copy()

    object_labels = labeled[foreground]
    object_responses = np.asarray(response, dtype=float)[foreground]
    counts = np.bincount(object_labels, minlength=output_size)
    response_sums = np.bincount(
        object_labels,
        weights=object_responses,
        minlength=output_size,
    )
    mean_response = np.divide(
        response_sums,
        counts,
        out=np.zeros(output_size, dtype=float),
        where=counts > 0,
    )
    peak_response = np.full(output_size, -np.inf, dtype=float)
    np.maximum.at(peak_response, object_labels, object_responses)
    peak_response[~np.isfinite(peak_response)] = 0.0
    return peak_response, mean_response
