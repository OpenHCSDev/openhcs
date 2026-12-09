from __future__ import annotations

import logging
from dataclasses import dataclass, field, fields
from enum import Enum
from typing import Mapping

import numpy as np
import pandas as pd

from openhcs.utils.skan_runtime import SKAN_RUNTIME


logger = logging.getLogger(__name__)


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
