from __future__ import annotations

from abc import ABC, abstractmethod
from dataclasses import dataclass
from enum import Enum
from typing import ClassVar, TypeVar

import numpy as np
from arraypipe.measurements.measurement_sparse_columnar_rows import MeasurementSparseColumnarRows
from arraypipe.payload.aligned_image_payload import pack_aligned_image_outputs
from arraypipe.payload.aligned_image_stacks import AlignedImageStack
from arraypipe.payload.runtime_array_values import RuntimeArrayData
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
