from __future__ import annotations

import re
from abc import ABC, abstractmethod
from dataclasses import dataclass
from enum import Enum
from typing import ClassVar, TypeVar

import numpy as np
from arraypipe.callable.callable_request_decorators import processing_prepare
from arraypipe.callable.processing_contracts import Pure2DContract
from arraypipe.measurements.measurement_sparse_columnar_rows import MeasurementSparseColumnarRows
from arraypipe.memory.decorators import numpy
from arraypipe.object_labels.runtime_object_labels import (
    ObjectLabelPayload,
    ObjectLabelValue,
)
from arraypipe.payload.aligned_image_payload import pack_aligned_image_outputs
from arraypipe.payload.aligned_image_stacks import AlignedImageStack
from arraypipe.payload.runtime_array_values import RuntimeArrayData
from arraypipe.payload.runtime_image_values import ImagePayload
from metaclass_registry import AutoRegisterMeta
from metaclass_registry.strategies import EnumKeyedStrategyMixin
from scipy.ndimage import binary_erosion, find_objects, label

from openhcs.processing.backends.cellprofiler.shared.worm_geometry import (
    calculate_cumulative_lengths,
    skeletonize_worm_mask,
)
from openhcs.processing.backends.cellprofiler.shared.worm_skeleton_tables import eight_connectivity
from openhcs.processing.backends.cellprofiler.worms_family.worm_path_selection import (
    WormClusterPathSelectionPolicy,
    WormControlPointGeometry,
    WormLabelCandidates,
    WormShapeCostRequest,
    _worm_label_outputs,
)
from openhcs.processing.backends.cellprofiler.worms_family.worms_graph import (
    WormGraphFromBinaryRequest,
    _coerce_inverse_covariance,
    _coerce_mean_angles,
    _coerce_worm_radii,
    _longest_worm_graph_path_coords,
    _nonoverlapping_worm_outline,
    _offset_path_coords,
    _overlapping_worm_outline,
    _worm_descriptor_rows,
)


class OverlapStyle(str, Enum):
    WITH_OVERLAP = "with_overlap"
    WITHOUT_OVERLAP = "without_overlap"
    BOTH = "both"


WormOutput = TypeVar("WormOutput")


class WormLabelOutputStrategy(
    EnumKeyedStrategyMixin[OverlapStyle], ABC, metaclass=AutoRegisterMeta
):
    """Own the exact UntangleWorms output topology for one overlap style."""

    __registry_key__ = "overlap_style_label"
    __enum_member_attr__ = "overlap_style"
    overlap_style_label: ClassVar[str | None] = None
    overlap_style: ClassVar[OverlapStyle | None] = None
    callable_name: ClassVar[str]

    @classmethod
    def for_overlap_style(
        cls, overlap_style: OverlapStyle
    ) -> WormLabelOutputStrategy:
        return cls.for_enum_member(overlap_style)

    @abstractmethod
    def select(
        self,
        *,
        overlapping: WormOutput,
        nonoverlapping: WormOutput,
    ) -> tuple[WormOutput, ...]:
        """Select ordered values from the two declared object roles."""


@dataclass(frozen=True, slots=True)
class UntangleWormsExecution:
    """Shared algorithm result lowered by the three public output ABIs."""

    image: RuntimeArrayData
    measurements: MeasurementSparseColumnarRows
    labels: WormLabelCandidates

    def canonical_image_output(
        self,
        *,
        overlap_style: OverlapStyle,
        retain_overlapping_outline: bool,
        retain_nonoverlapping_outline: bool,
        overlapping_outline_colormap: str,
    ) -> RuntimeArrayData | AlignedImageStack:
        strategy = WormLabelOutputStrategy.for_overlap_style(overlap_style)
        selected = strategy.select(
            overlapping=(
                _overlapping_worm_outline(
                    self.image,
                    self.labels.overlapping,
                    overlapping_outline_colormap,
                )
                if retain_overlapping_outline
                else None
            ),
            nonoverlapping=(
                _nonoverlapping_worm_outline(
                    self.image,
                    self.labels.nonoverlapping,
                )
                if retain_nonoverlapping_outline
                else None
            ),
        )
        retained = tuple(output for output in selected if output is not None)
        return pack_aligned_image_outputs(retained) if retained else self.image


def _execute_untangle_worms(
    image: RuntimeArrayData,
    min_worm_area: float = 100.0,
    max_worm_area: float = 5000.0,
    num_control_points: int = 21,
    cost_threshold: float = 100.0,
    min_path_length: float = 50.0,
    max_path_length: float = 500.0,
    overlap_weight: float = 5.0,
    leftover_weight: float = 10.0,
    median_worm_area: float | None = None,
    max_radius: float | None = None,
    max_skel_length: float | None = None,
    mean_angles: tuple[float, ...] = (),
    inv_angles_covariance_matrix: tuple[tuple[float, ...], ...] = (),
    radii_from_training: tuple[float, ...] = (),
) -> UntangleWormsExecution:
    """
    Untangle overlapping worms in a binary image.

    This function takes a binary image where foreground indicates worm shapes
    and attempts to identify and separate individual worms, even when they
    overlap or cross each other.

    Args:
        min_worm_area: Minimum accepted worm area in square pixels.
        max_worm_area: Maximum accepted worm area in square pixels.
        num_control_points: Number of points sampled along each candidate worm.
        cost_threshold: Maximum model-assignment cost accepted for a candidate worm.
        min_path_length: Minimum skeleton-path length in pixels.
        max_path_length: Maximum skeleton-path length in pixels.
        overlap_weight: Cost penalty for pixels assigned to overlapping worms.
        leftover_weight: Cost penalty for foreground pixels left unassigned.
        median_worm_area: Training-set median worm area in square pixels.
        max_radius: Maximum training-model radius in pixels.
        max_skel_length: Maximum accepted skeleton length in pixels.
        mean_angles: Training-set mean angle at each interior control point.
        inv_angles_covariance_matrix: Inverse covariance matrix for the training angles.
        radii_from_training: Training-set worm radii sampled at the control points.

    Returns the complete semantic result before output-topology projection.
    """
    mean_angles_array = _coerce_mean_angles(mean_angles, num_control_points)
    inv_angles_covariance_array = _coerce_inverse_covariance(
        inv_angles_covariance_matrix, num_control_points
    )
    radii_array = _coerce_worm_radii(radii_from_training, num_control_points)
    binary = image > 0
    labels, count = label(binary, structure=eight_connectivity())
    if count == 0:
        return UntangleWormsExecution(
            image=image,
            measurements=_worm_descriptor_rows(
                [],
                num_control_points=num_control_points,
            ),
            labels=_worm_label_outputs(
                [],
                source_image=image,
                image_shape=image.shape,
                radii_from_training=radii_array,
            ),
        )
    skeleton = skeletonize_worm_mask(binary)
    eroded = binary_erosion(binary, structure=eight_connectivity())
    skeleton = skeletonize_worm_mask(skeleton & eroded)
    areas = np.bincount(labels.ravel())
    component_slices = find_objects(labels)
    all_path_coords: list[np.ndarray] = []
    for i, object_slice in enumerate(component_slices, start=1):
        if object_slice is None:
            continue
        component_area = areas[i]
        if component_area < min_worm_area:
            continue
        row_slice, column_slice = object_slice
        local_labels = labels[object_slice]
        mask = local_labels == i
        component_skeleton = skeleton[object_slice] & mask
        if not np.any(component_skeleton):
            continue
        if component_area <= max_worm_area:
            path_coords = _longest_worm_graph_path_coords(
                mask, component_skeleton, max_length=max_path_length
            )
            if len(path_coords) < 2:
                continue
            cumul_lengths = calculate_cumulative_lengths(path_coords)
            if not WormShapeCostRequest(
                geometry=WormControlPointGeometry.from_path_coords(
                    path_coords,
                    cumul_lengths,
                    num_control_points=num_control_points,
                ),
                mean_angles=mean_angles_array,
                inv_angles_covariance_matrix=inv_angles_covariance_array,
            ).passes(cost_threshold):
                continue
            all_path_coords.append(
                _offset_path_coords(
                    path_coords,
                    row_offset=row_slice.start,
                    column_offset=column_slice.start,
                )
            )
        else:
            graph = WormGraphFromBinaryRequest(
                binary_image=mask,
                skeleton=component_skeleton,
                max_radius=max_radius,
                max_skel_length=max_skel_length,
            ).build()
            paths = graph.paths_between_lengths(
                min_length=min_path_length, max_length=max_path_length
            )
            all_path_coords.extend(
                (
                    _offset_path_coords(
                        path_coords,
                        row_offset=row_slice.start,
                        column_offset=column_slice.start,
                    )
                    for path_coords in WormClusterPathSelectionPolicy(
                        median_worm_area=median_worm_area,
                        component_area=int(component_area),
                        num_control_points=num_control_points,
                        mean_angles=mean_angles_array,
                        inv_angles_covariance_matrix=inv_angles_covariance_array,
                        cost_threshold=cost_threshold,
                        overlap_weight=overlap_weight,
                        leftover_weight=leftover_weight,
                        min_path_length=min_path_length,
                        max_path_length=max_path_length,
                    ).select(graph, paths)
                )
            )
    worm_geometries = tuple(
        WormControlPointGeometry.from_path_coords(
            path_coords,
            calculate_cumulative_lengths(path_coords),
            num_control_points=num_control_points,
        )
        for path_coords in all_path_coords
    )
    return UntangleWormsExecution(
        image=image,
        measurements=_worm_descriptor_rows(
            worm_geometries,
            num_control_points=num_control_points,
        ),
        labels=_worm_label_outputs(
            worm_geometries,
            source_image=image,
            image_shape=image.shape,
            radii_from_training=radii_array,
        ),
    )


def coerce_overlap_style(value: str | OverlapStyle) -> OverlapStyle:
    """Normalize CellProfiler overlap-style literals into the typed enum."""
    if isinstance(value, OverlapStyle):
        return value
    normalized = re.sub("[^a-z0-9]+", "_", str(value).strip().lower()).strip("_")
    for style in OverlapStyle:
        literals = (style.name.lower(), style.value, style.value.replace("_", ""))
        if normalized in literals:
            return style
    raise ValueError(
        f"overlap_style must be one of {', '.join((style.value for style in OverlapStyle))}; got {value!r}."
    )


def _untangle_worms_output(
    image: RuntimeArrayData,
    *,
    expected_style: OverlapStyle,
    overlap_style: OverlapStyle,
    min_worm_area: float,
    max_worm_area: float,
    num_control_points: int,
    cost_threshold: float,
    min_path_length: float,
    max_path_length: float,
    overlap_weight: float,
    leftover_weight: float,
    median_worm_area: float | None,
    max_radius: float | None,
    max_skel_length: float | None,
    mean_angles: tuple[float, ...],
    inv_angles_covariance_matrix: tuple[tuple[float, ...], ...],
    radii_from_training: tuple[float, ...],
    retain_overlapping_outline: bool,
    retain_nonoverlapping_outline: bool,
    overlapping_outline_colormap: str,
) -> tuple[
    RuntimeArrayData
    | AlignedImageStack
    | MeasurementSparseColumnarRows
    | ObjectLabelValue,
    ...,
]:
    """Execute once and lower through the statically selected public ABI."""

    resolved_style = coerce_overlap_style(overlap_style)
    if resolved_style is not expected_style:
        raise ValueError(
            f"{WormLabelOutputStrategy.for_overlap_style(expected_style).callable_name} "
            f"requires overlap_style={expected_style.value!r}, got "
            f"{resolved_style.value!r}."
        )
    execution = _execute_untangle_worms(
        image,
        min_worm_area=min_worm_area,
        max_worm_area=max_worm_area,
        num_control_points=num_control_points,
        cost_threshold=cost_threshold,
        min_path_length=min_path_length,
        max_path_length=max_path_length,
        overlap_weight=overlap_weight,
        leftover_weight=leftover_weight,
        median_worm_area=median_worm_area,
        max_radius=max_radius,
        max_skel_length=max_skel_length,
        mean_angles=mean_angles,
        inv_angles_covariance_matrix=inv_angles_covariance_matrix,
        radii_from_training=radii_from_training,
    )
    labels = WormLabelOutputStrategy.for_overlap_style(resolved_style).select(
        overlapping=execution.labels.overlapping,
        nonoverlapping=execution.labels.nonoverlapping,
    )
    return (
        execution.canonical_image_output(
            overlap_style=resolved_style,
            retain_overlapping_outline=retain_overlapping_outline,
            retain_nonoverlapping_outline=retain_nonoverlapping_outline,
            overlapping_outline_colormap=overlapping_outline_colormap,
        ),
        execution.measurements,
        *labels,
    )


@numpy(contract=Pure2DContract)
def untangle_worms(
    image: ImagePayload,
    overlap_style: OverlapStyle = OverlapStyle.WITHOUT_OVERLAP,
    min_worm_area: float = 100.0,
    max_worm_area: float = 5000.0,
    num_control_points: int = 21,
    cost_threshold: float = 100.0,
    min_path_length: float = 50.0,
    max_path_length: float = 500.0,
    overlap_weight: float = 5.0,
    leftover_weight: float = 10.0,
    median_worm_area: float | None = None,
    max_radius: float | None = None,
    max_skel_length: float | None = None,
    mean_angles: tuple[float, ...] = (),
    inv_angles_covariance_matrix: tuple[tuple[float, ...], ...] = (),
    radii_from_training: tuple[float, ...] = (),
    retain_overlapping_outline: bool = False,
    retain_nonoverlapping_outline: bool = False,
    overlapping_outline_colormap: str = "viridis",
) -> tuple[
    RuntimeArrayData | AlignedImageStack,
    MeasurementSparseColumnarRows,
    ObjectLabelPayload,
]:
    """Untangle worms while excluding pixels shared by multiple worms."""

    output = _untangle_worms_output(
        image,
        expected_style=OverlapStyle.WITHOUT_OVERLAP,
        overlap_style=overlap_style,
        min_worm_area=min_worm_area,
        max_worm_area=max_worm_area,
        num_control_points=num_control_points,
        cost_threshold=cost_threshold,
        min_path_length=min_path_length,
        max_path_length=max_path_length,
        overlap_weight=overlap_weight,
        leftover_weight=leftover_weight,
        median_worm_area=median_worm_area,
        max_radius=max_radius,
        max_skel_length=max_skel_length,
        mean_angles=mean_angles,
        inv_angles_covariance_matrix=inv_angles_covariance_matrix,
        radii_from_training=radii_from_training,
        retain_overlapping_outline=retain_overlapping_outline,
        retain_nonoverlapping_outline=retain_nonoverlapping_outline,
        overlapping_outline_colormap=overlapping_outline_colormap,
    )
    return (output[0], output[1], output[2])


@numpy(contract=Pure2DContract)
def untangle_worms_with_overlap(
    image: ImagePayload,
    overlap_style: OverlapStyle = OverlapStyle.WITH_OVERLAP,
    min_worm_area: float = 100.0,
    max_worm_area: float = 5000.0,
    num_control_points: int = 21,
    cost_threshold: float = 100.0,
    min_path_length: float = 50.0,
    max_path_length: float = 500.0,
    overlap_weight: float = 5.0,
    leftover_weight: float = 10.0,
    median_worm_area: float | None = None,
    max_radius: float | None = None,
    max_skel_length: float | None = None,
    mean_angles: tuple[float, ...] = (),
    inv_angles_covariance_matrix: tuple[tuple[float, ...], ...] = (),
    radii_from_training: tuple[float, ...] = (),
    retain_overlapping_outline: bool = False,
    retain_nonoverlapping_outline: bool = False,
    overlapping_outline_colormap: str = "viridis",
) -> tuple[
    RuntimeArrayData | AlignedImageStack,
    MeasurementSparseColumnarRows,
    ObjectLabelValue,
]:
    """Untangle worms while retaining pixels shared by multiple worms."""

    output = _untangle_worms_output(
        image,
        expected_style=OverlapStyle.WITH_OVERLAP,
        overlap_style=overlap_style,
        min_worm_area=min_worm_area,
        max_worm_area=max_worm_area,
        num_control_points=num_control_points,
        cost_threshold=cost_threshold,
        min_path_length=min_path_length,
        max_path_length=max_path_length,
        overlap_weight=overlap_weight,
        leftover_weight=leftover_weight,
        median_worm_area=median_worm_area,
        max_radius=max_radius,
        max_skel_length=max_skel_length,
        mean_angles=mean_angles,
        inv_angles_covariance_matrix=inv_angles_covariance_matrix,
        radii_from_training=radii_from_training,
        retain_overlapping_outline=retain_overlapping_outline,
        retain_nonoverlapping_outline=retain_nonoverlapping_outline,
        overlapping_outline_colormap=overlapping_outline_colormap,
    )
    return (output[0], output[1], output[2])


@numpy(contract=Pure2DContract)
def untangle_worms_both(
    image: ImagePayload,
    overlap_style: OverlapStyle = OverlapStyle.BOTH,
    min_worm_area: float = 100.0,
    max_worm_area: float = 5000.0,
    num_control_points: int = 21,
    cost_threshold: float = 100.0,
    min_path_length: float = 50.0,
    max_path_length: float = 500.0,
    overlap_weight: float = 5.0,
    leftover_weight: float = 10.0,
    median_worm_area: float | None = None,
    max_radius: float | None = None,
    max_skel_length: float | None = None,
    mean_angles: tuple[float, ...] = (),
    inv_angles_covariance_matrix: tuple[tuple[float, ...], ...] = (),
    radii_from_training: tuple[float, ...] = (),
    retain_overlapping_outline: bool = False,
    retain_nonoverlapping_outline: bool = False,
    overlapping_outline_colormap: str = "viridis",
) -> tuple[
    RuntimeArrayData | AlignedImageStack,
    MeasurementSparseColumnarRows,
    ObjectLabelValue,
    ObjectLabelPayload,
]:
    """Untangle worms and return both overlapping and exclusive object sets."""

    output = _untangle_worms_output(
        image,
        expected_style=OverlapStyle.BOTH,
        overlap_style=overlap_style,
        min_worm_area=min_worm_area,
        max_worm_area=max_worm_area,
        num_control_points=num_control_points,
        cost_threshold=cost_threshold,
        min_path_length=min_path_length,
        max_path_length=max_path_length,
        overlap_weight=overlap_weight,
        leftover_weight=leftover_weight,
        median_worm_area=median_worm_area,
        max_radius=max_radius,
        max_skel_length=max_skel_length,
        mean_angles=mean_angles,
        inv_angles_covariance_matrix=inv_angles_covariance_matrix,
        radii_from_training=radii_from_training,
        retain_overlapping_outline=retain_overlapping_outline,
        retain_nonoverlapping_outline=retain_nonoverlapping_outline,
        overlapping_outline_colormap=overlapping_outline_colormap,
    )
    return (output[0], output[1], output[2], output[3])


@processing_prepare(untangle_worms, untangle_worms_with_overlap, untangle_worms_both)
def prepare_untangle_worms() -> None:
    """Compile the ordered-thinning kernel before a worm pipeline runs."""
    mask = np.zeros((16, 16), dtype=bool)
    mask[4:12, 3:13] = True
    skeletonize_worm_mask(mask)
