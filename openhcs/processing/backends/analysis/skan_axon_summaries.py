from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass
from datetime import datetime
from enum import Enum

import numpy as np

from openhcs.utils.skan_runtime import SKAN_RUNTIME


def _render_skeleton_2d(
    slice_image: np.ndarray, slice_binary: np.ndarray, slice_skeleton: np.ndarray
) -> np.ndarray:
    return slice_skeleton.astype(np.uint8) * 255


def _render_skeleton_overlay_2d(
    slice_image: np.ndarray, slice_binary: np.ndarray, slice_skeleton: np.ndarray
) -> np.ndarray:
    output = slice_image.copy()
    if slice_skeleton.any():
        output[slice_skeleton] = slice_image.max()
    return output


def _render_original_2d(
    slice_image: np.ndarray, slice_binary: np.ndarray, slice_skeleton: np.ndarray
) -> np.ndarray:
    return slice_image.copy()


def _render_composite_2d(
    slice_image: np.ndarray, slice_binary: np.ndarray, slice_skeleton: np.ndarray
) -> np.ndarray:
    y, x = slice_image.shape
    composite = np.zeros((y, x * 3), dtype=slice_image.dtype)
    composite[:, :x] = slice_image
    binary_scaled = (slice_binary.astype(np.float32) * slice_image.max()).astype(
        slice_image.dtype
    )
    composite[:, x : 2 * x] = binary_scaled
    skeleton_scaled = (slice_skeleton.astype(np.float32) * slice_image.max()).astype(
        slice_image.dtype
    )
    composite[:, 2 * x : 3 * x] = skeleton_scaled
    return composite


class OutputMode(Enum):
    """Output array format options."""

    _render: Callable[[np.ndarray, np.ndarray, np.ndarray], np.ndarray]

    def __new__(
        cls,
        value: str,
        renderer: Callable[[np.ndarray, np.ndarray, np.ndarray], np.ndarray],
    ) -> OutputMode:
        obj = object.__new__(cls)
        obj._value_ = value
        obj._render = renderer
        return obj

    SKELETON = ("skeleton", _render_skeleton_2d)
    SKELETON_OVERLAY = ("skeleton_overlay", _render_skeleton_overlay_2d)
    ORIGINAL = ("original", _render_original_2d)
    COMPOSITE = ("composite", _render_composite_2d)

    def render_2d(
        self,
        slice_image: np.ndarray,
        slice_binary: np.ndarray,
        slice_skeleton: np.ndarray,
    ) -> np.ndarray:
        """Generate 2D output array for this visualization mode."""
        return self._render(slice_image, slice_binary, slice_skeleton)


@dataclass(frozen=True)
class AxonAnalysisSummary:
    """One artifact-scoped summary row for an axon skeleton analysis."""

    total_axon_length: float
    num_branches: int
    num_junction_points: int
    num_endpoints: int
    mean_branch_length: float
    max_branch_length: float
    mean_tortuosity: float
    network_density: float
    branching_ratio: float
    total_volume: float
    total_voxels: int
    segmented_voxels: int
    skeleton_voxels: int
    segmentation_fraction: float
    skeleton_fraction: float
    analysis_type: str
    voxel_spacing: tuple[float, float, float]
    threshold_method: str
    min_object_size: int
    min_branch_length: float
    image_shape: tuple[int, int, int]
    image_dtype: str
    intensity_min: float
    intensity_max: float
    processing_timestamp: str
    skan_version: str


def _compile_analysis_summary(
    branch_data,
    skeleton_stack,
    binary_stack,
    image_stack,
    voxel_spacing,
    analysis_type,
    threshold_method,
    min_object_size,
    min_branch_length,
):
    """Compile one schema-bearing analysis summary row."""

    # Compute summary metrics
    summary = _compute_summary_metrics(branch_data, skeleton_stack.shape, voxel_spacing)

    # Add segmentation metrics
    total_voxels = np.prod(image_stack.shape)
    binary_voxels = np.sum(binary_stack)
    skeleton_voxels = np.sum(skeleton_stack)

    return AxonAnalysisSummary(
        **summary,
        total_voxels=int(total_voxels),
        segmented_voxels=int(binary_voxels),
        skeleton_voxels=int(skeleton_voxels),
        segmentation_fraction=float(binary_voxels / total_voxels),
        skeleton_fraction=(
            float(skeleton_voxels / binary_voxels) if binary_voxels > 0 else 0.0
        ),
        analysis_type=analysis_type,
        voxel_spacing=tuple(float(value) for value in voxel_spacing),
        threshold_method=threshold_method.value,
        min_object_size=int(min_object_size),
        min_branch_length=float(min_branch_length),
        image_shape=tuple(int(value) for value in image_stack.shape),
        image_dtype=str(image_stack.dtype),
        intensity_min=float(image_stack.min()),
        intensity_max=float(image_stack.max()),
        processing_timestamp=datetime.now().isoformat(),
        skan_version=_get_skan_version(),
    )


def _compute_summary_metrics(branch_data, skeleton_shape, voxel_spacing):
    """Compute summary statistics from branch data."""
    if len(branch_data) == 0:
        return {
            "total_axon_length": 0.0,
            "num_branches": 0,
            "num_junction_points": 0,
            "num_endpoints": 0,
            "mean_branch_length": 0.0,
            "max_branch_length": 0.0,
            "mean_tortuosity": 0.0,
            "network_density": 0.0,
            "branching_ratio": 0.0,
            "total_volume": float(np.prod(skeleton_shape) * np.prod(voxel_spacing)),
        }

    # Basic metrics
    total_length = branch_data["branch_distance"].sum()
    num_branches = len(branch_data)
    mean_length = branch_data["branch_distance"].mean()
    max_length = branch_data["branch_distance"].max()

    # Tortuosity is undefined for zero-displacement cycles and non-finite rows.
    branch_distance = branch_data["branch_distance"].to_numpy(dtype=float)
    euclidean_distance = branch_data["euclidean_distance"].to_numpy(dtype=float)
    valid_tortuosity = (
        np.isfinite(branch_distance)
        & np.isfinite(euclidean_distance)
        & (euclidean_distance > 0)
    )
    mean_tortuosity = (
        float(
            np.mean(
                branch_distance[valid_tortuosity] / euclidean_distance[valid_tortuosity]
            )
        )
        if np.any(valid_tortuosity)
        else 0.0
    )

    # Count junction points and endpoints based on branch types
    # Branch types: 0=endpoint-endpoint, 1=junction-endpoint, 2=junction-junction, 3=cycle
    junction_branches = branch_data[branch_data["branch_type"].isin([1, 2])]
    num_junction_points = (
        len(junction_branches["node_id_src"].unique())
        if len(junction_branches) > 0
        else 0
    )

    endpoint_branches = branch_data[branch_data["branch_type"].isin([0, 1])]
    num_endpoints = (
        len(endpoint_branches) * 2 if len(endpoint_branches) > 0 else 0
    )  # Each branch has 2 endpoints

    # Volume and density
    total_volume = float(np.prod(skeleton_shape) * np.prod(voxel_spacing))
    network_density = num_branches / total_volume if total_volume > 0 else 0.0

    # Branching ratio
    branching_ratio = num_junction_points / num_endpoints if num_endpoints > 0 else 0.0

    return {
        "total_axon_length": float(total_length),
        "num_branches": int(num_branches),
        "num_junction_points": int(num_junction_points),
        "num_endpoints": int(num_endpoints),
        "mean_branch_length": float(mean_length),
        "max_branch_length": float(max_length),
        "mean_tortuosity": float(mean_tortuosity),
        "network_density": float(network_density),
        "branching_ratio": float(branching_ratio),
        "total_volume": total_volume,
    }


def _get_skan_version():
    """Get skan library version."""
    return SKAN_RUNTIME.version
