from __future__ import annotations

import logging
from dataclasses import dataclass, field, fields
from datetime import datetime
from enum import Enum
from typing import Mapping

import numpy as np
import pandas as pd

from openhcs.utils.skan_runtime import SKAN_RUNTIME


logger = logging.getLogger(__name__)


class OutputMode(Enum):
    """Output array format options."""

    SKELETON = "skeleton"
    SKELETON_OVERLAY = "skeleton_overlay"
    ORIGINAL = "original"
    COMPOSITE = "composite"


class AnalysisDimension(Enum):
    """Analysis dimension modes."""

    TWO_D = "2d"
    THREE_D = "3d"

    @property
    def analysis_label(self) -> str:
        return "3D volumetric" if self is AnalysisDimension.THREE_D else "2D slice-by-slice"

    def analyze_skeleton(
        self,
        skeleton_stack: np.ndarray,
        voxel_spacing: tuple[float, float, float],
    ) -> pd.DataFrame:
        if self is AnalysisDimension.THREE_D:
            return _analyze_3d_skeleton(skeleton_stack, voxel_spacing)
        return _analyze_2d_slices(skeleton_stack, voxel_spacing)

    def prune_short_branches(
        self,
        skeleton_stack: np.ndarray,
        short_branches: pd.DataFrame,
        voxel_spacing: tuple[float, float, float],
    ) -> np.ndarray:
        pruned_skeleton = skeleton_stack.copy()
        if self is AnalysisDimension.THREE_D:
            skeleton_obj = SKAN_RUNTIME.create_skeleton(
                skeleton_stack, spacing=voxel_spacing
            )
            for idx, _row in short_branches.iterrows():
                path = skeleton_obj.path_coordinates(idx)
                if len(path) > 0:
                    coords = np.round(path).astype(int)
                    valid_mask = (
                        (coords[:, 0] >= 0)
                        & (coords[:, 0] < skeleton_stack.shape[0])
                        & (coords[:, 1] >= 0)
                        & (coords[:, 1] < skeleton_stack.shape[1])
                        & (coords[:, 2] >= 0)
                        & (coords[:, 2] < skeleton_stack.shape[2])
                    )
                    coords = coords[valid_mask]
                    if len(coords) > 0:
                        pruned_skeleton[coords[:, 0], coords[:, 1], coords[:, 2]] = 0
            return pruned_skeleton

        for z in range(skeleton_stack.shape[0]):
            slice_skeleton = skeleton_stack[z]
            if not slice_skeleton.any():
                continue
            slice_branches = (
                short_branches[short_branches["z_slice"] == z]
                if "z_slice" in short_branches.columns
                else pd.DataFrame()
            )
            if len(slice_branches) == 0:
                continue
            skeleton_obj_2d = SKAN_RUNTIME.create_skeleton(
                slice_skeleton, spacing=voxel_spacing[1:]
            )
            for idx, _row in slice_branches.iterrows():
                path = skeleton_obj_2d.path_coordinates(idx)
                if len(path) > 0:
                    coords = np.round(path).astype(int)
                    valid_mask = (
                        (coords[:, 0] >= 0)
                        & (coords[:, 0] < slice_skeleton.shape[0])
                        & (coords[:, 1] >= 0)
                        & (coords[:, 1] < slice_skeleton.shape[1])
                    )
                    coords = coords[valid_mask]
                    if len(coords) > 0:
                        pruned_skeleton[z, coords[:, 0], coords[:, 1]] = 0
        return pruned_skeleton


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


@dataclass(frozen=True)
class AxonBranchResult:
    """Skan branch measurements keyed by the emitted branch label."""

    object_label: int = field(metadata={"branch_dataframe_column": False})
    skeleton_id: int | str | None
    node_id_src: int | None
    node_id_dst: int | None
    branch_distance: float | None
    branch_type: int | None
    mean_pixel_value: float | None
    stdev_pixel_value: float | None
    image_coord_src_0: float | None
    image_coord_src_1: float | None
    image_coord_src_2: float | None
    image_coord_dst_0: float | None
    image_coord_dst_1: float | None
    image_coord_dst_2: float | None
    coord_src_0: float | None
    coord_src_1: float | None
    coord_src_2: float | None
    coord_dst_0: float | None
    coord_dst_1: float | None
    coord_dst_2: float | None
    euclidean_distance: float | None
    z_slice: int | None = field(metadata={"branch_2d_only": True})
    z_coord: float | None = field(metadata={"branch_2d_only": True})

    @classmethod
    def from_mapping(
        cls,
        object_label: int,
        row: Mapping[str, object],
    ) -> AxonBranchResult:
        values: dict[str, object] = {"object_label": object_label}
        for row_field in fields(cls):
            if row_field.name == "object_label":
                continue
            value = row.get(row_field.name)
            if value is not None and pd.isna(value):
                value = None
            if isinstance(value, np.generic):
                value = value.item()
            values[row_field.name] = value
        return cls(**values)


def _create_empty_branch_dataframe(include_2d_columns: bool = False):
    """
    Create an empty DataFrame with the expected skan branch data schema.

    This ensures consistent DataFrame structure even when no branches are found,
    preventing KeyError when filtering or processing results.

    Args:
        include_2d_columns: If True, include additional columns for 2D slice analysis

    Returns:
        Empty DataFrame with proper column schema
    """
    columns = [
        row_field.name
        for row_field in fields(AxonBranchResult)
        if row_field.metadata.get("branch_dataframe_column", True)
        and (include_2d_columns or not row_field.metadata.get("branch_2d_only", False))
    ]

    return pd.DataFrame(columns=columns)


def _analyze_3d_skeleton(skeleton_stack, voxel_spacing):
    """Analyze skeleton as single 3D network."""
    if not skeleton_stack.any():
        logger.warning("Empty skeleton - returning empty analysis")
        return _create_empty_branch_dataframe()

    # Single 3D analysis - preserves Z-connections
    skeleton_obj = SKAN_RUNTIME.create_skeleton(skeleton_stack, spacing=voxel_spacing)
    branch_data = SKAN_RUNTIME.summarize_skeleton(skeleton_obj, separator="_")

    logger.debug(f"3D analysis: {len(branch_data)} branches found")
    return branch_data


def _analyze_2d_slices(skeleton_stack, voxel_spacing):
    """Analyze each Z-slice as separate 2D skeleton."""
    all_branch_data = []
    z_spacing, y_spacing, x_spacing = voxel_spacing

    for z_idx, slice_skeleton in enumerate(skeleton_stack):
        if slice_skeleton.any():  # Skip empty slices
            # 2D analysis with XY spacing only
            skeleton_obj = SKAN_RUNTIME.create_skeleton(
                slice_skeleton, spacing=(y_spacing, x_spacing)
            )
            slice_data = SKAN_RUNTIME.summarize_skeleton(skeleton_obj, separator="_")

            if len(slice_data) > 0:
                # Add Z-coordinate information
                slice_data["z_slice"] = z_idx
                slice_data["z_coord"] = z_idx * z_spacing
                slice_data["skeleton_id"] = f"slice_{z_idx:03d}"

                all_branch_data.append(slice_data)

    # Combine all slices
    if all_branch_data:
        combined_data = pd.concat(all_branch_data, ignore_index=True)
        logger.debug(
            f"2D analysis: {len(combined_data)} branches across "
            f"{len(all_branch_data)} slices"
        )
        return combined_data
    else:
        logger.warning("No skeleton data found in any slice")
        return _create_empty_branch_dataframe(include_2d_columns=True)


def _create_output_array_2d(slice_image, slice_binary, slice_skeleton, output_mode):
    """Generate 2D output array based on specified mode."""

    if output_mode == OutputMode.SKELETON:
        # Return binary skeleton
        return slice_skeleton.astype(np.uint8) * 255

    elif output_mode == OutputMode.SKELETON_OVERLAY:
        # Overlay skeleton on original image
        output = slice_image.copy()
        # Highlight skeleton pixels with maximum intensity
        if slice_skeleton.any():
            output[slice_skeleton] = slice_image.max()
        return output

    elif output_mode == OutputMode.ORIGINAL:
        # Return original unchanged
        return slice_image.copy()

    elif output_mode == OutputMode.COMPOSITE:
        # Side-by-side: original | binary | skeleton
        y, x = slice_image.shape
        composite = np.zeros((y, x * 3), dtype=slice_image.dtype)

        # Original image
        composite[:, :x] = slice_image

        # Binary segmentation (scaled to match original intensity range)
        binary_scaled = (slice_binary.astype(np.float32) * slice_image.max()).astype(
            slice_image.dtype
        )
        composite[:, x : 2 * x] = binary_scaled

        # Skeleton (scaled to match original intensity range)
        skeleton_scaled = (
            slice_skeleton.astype(np.float32) * slice_image.max()
        ).astype(slice_image.dtype)
        composite[:, 2 * x : 3 * x] = skeleton_scaled

        return composite

    else:
        raise ValueError(f"Unknown output_mode: {output_mode}")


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
