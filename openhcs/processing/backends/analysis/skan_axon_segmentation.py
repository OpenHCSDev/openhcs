"""Axon segmentation, skeletonization, and pruning helpers for Skan analysis."""

from __future__ import annotations

import logging
from enum import Enum
from typing import Tuple

import numpy as np
import pandas as pd

from openhcs.processing.backends.analysis.skan_axon_metrics import AnalysisDimension
from openhcs.utils.skan_runtime import SKAN_RUNTIME


logger = logging.getLogger(__name__)


class ThresholdMethod(Enum):
    """Segmentation methods for axon detection."""

    OTSU = "otsu"
    MANUAL = "manual"
    ADAPTIVE = "adaptive"


class ImageEdge(Enum):
    """Image boundary selection for edge-touching object filtering."""

    LEFT = "left"
    RIGHT = "right"
    TOP = "top"
    BOTTOM = "bottom"

    def edge_labels(self, labeled: np.ndarray) -> np.ndarray:
        if self is ImageEdge.LEFT:
            return labeled[:, 0]
        elif self is ImageEdge.RIGHT:
            return labeled[:, -1]
        elif self is ImageEdge.TOP:
            return labeled[0, :]
        else:
            return labeled[-1, :]


# Helper functions for segmentation and preprocessing
def _segment_axons(image_stack, threshold_method, threshold_value):
    """Segment axons from grayscale image."""
    from skimage import filters

    if threshold_method == ThresholdMethod.OTSU:
        # Global Otsu thresholding
        threshold = filters.threshold_otsu(image_stack)
        binary_stack = image_stack > threshold
        logger.debug(f"Otsu threshold: {threshold}")

    elif threshold_method == ThresholdMethod.MANUAL:
        # Manual threshold (threshold_value already validated)
        binary_stack = image_stack > threshold_value
        logger.debug(f"Manual threshold: {threshold_value}")

    elif threshold_method == ThresholdMethod.ADAPTIVE:
        # Slice-by-slice adaptive thresholding
        binary_stack = np.zeros_like(image_stack, dtype=bool)
        for z in range(image_stack.shape[0]):
            if image_stack[z].max() > 0:  # Skip empty slices
                threshold = filters.threshold_local(image_stack[z], block_size=51)
                binary_stack[z] = image_stack[z] > threshold
        logger.debug("Applied adaptive thresholding slice-by-slice")

    else:
        raise ValueError(f"Unknown threshold_method: {threshold_method}")

    return binary_stack


def _remove_small_objects(binary_stack, min_size):
    """Remove small objects from binary image."""
    from skimage import morphology

    # Apply to each slice to preserve 3D connectivity
    cleaned_stack = np.zeros_like(binary_stack)
    removed_count = 0

    for z in range(binary_stack.shape[0]):
        if binary_stack[z].any():
            original_objects = np.sum(binary_stack[z])
            cleaned_stack[z] = morphology.remove_small_objects(
                binary_stack[z], min_size=min_size
            )
            removed_objects = original_objects - np.sum(cleaned_stack[z])
            removed_count += removed_objects

    logger.debug(f"Removed {removed_count} small object pixels (min_size={min_size})")
    return cleaned_stack


def _skeletonize_3d(binary_stack):
    """Create 3D skeleton from binary image."""
    from skimage import morphology

    # Use 3D skeletonization to preserve connectivity
    skeleton_stack = morphology.skeletonize(binary_stack)

    # Count skeleton pixels for logging
    skeleton_pixels = np.sum(skeleton_stack)
    binary_pixels = np.sum(binary_stack)
    reduction_ratio = skeleton_pixels / binary_pixels if binary_pixels > 0 else 0

    logger.debug(
        f"Skeletonization: {binary_pixels} → {skeleton_pixels} pixels "
        f"(reduction: {reduction_ratio:.3f})"
    )

    return skeleton_stack


def _prune_skeleton(
    skeleton_stack: np.ndarray,
    branch_data: pd.DataFrame,
    min_branch_length: float,
    voxel_spacing: Tuple[float, float, float],
    analysis_dimension: AnalysisDimension,
) -> np.ndarray:
    """
    Remove branches shorter than min_branch_length from the skeleton.

    This actually modifies the skeleton geometry, not just the analysis results.

    Args:
        skeleton_stack: Binary skeleton mask (Z, Y, X)
        branch_data: DataFrame from skan analysis
        min_branch_length: Minimum branch length threshold (micrometers)
        voxel_spacing: Physical voxel spacing (z, y, x)
        analysis_dimension: Whether this is 2D or 3D analysis

    Returns:
        Pruned skeleton mask
    """
    if not skeleton_stack.any() or len(branch_data) == 0:
        return skeleton_stack

    # Identify branches to remove (below threshold)
    short_branches = branch_data[branch_data["branch_distance"] < min_branch_length]

    if len(short_branches) == 0:
        logger.info(
            f"No branches below {min_branch_length}µm threshold - no pruning needed"
        )
        return skeleton_stack

    pruned_skeleton = analysis_dimension.prune_short_branches(
        skeleton_stack, short_branches, voxel_spacing
    )

    branches_before = len(branch_data)
    branches_after = branches_before - len(short_branches)
    logger.info(
        f"Pruned {len(short_branches)} branches < {min_branch_length}µm ({branches_before} → {branches_after} branches)"
    )

    return pruned_skeleton


def _filter_by_edge(binary_stack: np.ndarray, edge: ImageEdge) -> np.ndarray:
    """Keep only objects that touch the specified edge of the image.

    Args:
        binary_stack: 3D binary mask (Z, Y, X)
        edge: Which edge to filter by

    Returns:
        Filtered binary mask with only objects touching the specified edge
    """
    from skimage.measure import label

    valid_edges = {"left", "right", "top", "bottom"}
    if edge.lower() not in valid_edges:
        raise ValueError(f"Invalid edge '{edge}'. Must be one of: {valid_edges}")

    edge = edge.lower()

    # Process each Z slice independently
    filtered_stack = np.zeros_like(binary_stack)

    for z in range(binary_stack.shape[0]):
        slice_binary = binary_stack[z]

        if not slice_binary.any():
            continue

        # Label connected components
        labeled = label(slice_binary)

        edge_labels = set(edge.edge_labels(labeled).flat)

        # Remove background label (0)
        edge_labels.discard(0)

        # Keep only objects that touch the edge
        if edge_labels:
            mask = np.isin(labeled, list(edge_labels))
            filtered_stack[z] = mask

    objects_before = np.unique(label(binary_stack))[1:]  # Exclude background
    objects_after = np.unique(label(filtered_stack))[1:]
    logger.info(
        f"Edge filtering ({edge}): {len(objects_before)} → {len(objects_after)} objects"
    )

    return filtered_stack


def _skeleton_mask_to_labels(skeleton_stack: np.ndarray) -> np.ndarray:
    """
    Convert a binary skeleton mask into a label mask using skan's branch identification.

    Uses skan.Skeleton.path_label_image() to label each pixel according to which branch
    it belongs to. This ensures the visualization matches exactly what skan analyzes.

    Args:
        skeleton_stack: Binary skeleton mask (Z, Y, X)

    Returns:
        Label mask (Z, Y, X) where each branch has a unique integer label matching skan's analysis
    """
    if skeleton_stack.ndim == 2:
        skeleton_stack = skeleton_stack[np.newaxis, :, :]
        was_2d = True
    elif skeleton_stack.ndim != 3:
        logger.error(
            f"🔍 SKELETON_TO_LABELS: Expected 2D/3D skeleton, got {skeleton_stack.ndim}D"
        )
        return np.zeros_like(skeleton_stack, dtype=np.uint16)
    else:
        was_2d = False

    # Check if skeleton is empty
    if not skeleton_stack.any():
        logger.info("🔍 SKELETON_TO_LABELS: Empty skeleton mask, returning zeros")
        label_stack = np.zeros_like(skeleton_stack, dtype=np.uint16)
        return label_stack[0] if was_2d else label_stack

    # Create output label array
    label_stack = np.zeros_like(skeleton_stack, dtype=np.uint16)

    current_label = 1

    # Process each Z-slice independently
    for z_idx, skeleton_slice in enumerate(skeleton_stack):
        if not skeleton_slice.any():
            continue

        try:
            # Create skan Skeleton object for this slice
            skeleton_obj = SKAN_RUNTIME.create_skeleton(skeleton_slice)

            # Get path label image - this labels ALL skeleton pixels according to branch
            # This matches exactly what skan analyzes
            slice_labels = skeleton_obj.path_label_image()

            # Renumber labels to be globally unique across all slices
            if slice_labels.max() > 0:
                # Shift labels to avoid conflicts between slices
                slice_labels_shifted = slice_labels.copy()
                slice_labels_shifted[slice_labels > 0] += current_label - 1
                label_stack[z_idx] = slice_labels_shifted.astype(np.uint16)

                num_branches = int(slice_labels.max())
                current_label += num_branches

                # Verify all skeleton pixels are labeled
                skeleton_pixels = skeleton_slice.sum()
                labeled_pixels = (slice_labels > 0).sum()
                if skeleton_pixels != labeled_pixels:
                    logger.warning(
                        f"🔍 SKELETON_TO_LABELS: Z-slice {z_idx} has {skeleton_pixels} skeleton pixels but only {labeled_pixels} labeled"
                    )

                logger.debug(
                    f"🔍 SKELETON_TO_LABELS: Labeled {num_branches} branches in Z-slice {z_idx} ({labeled_pixels} pixels)"
                )

        except (ArithmeticError, RuntimeError, TypeError, ValueError) as e:
            logger.warning(
                f"🔍 SKELETON_TO_LABELS: Failed to label Z-slice {z_idx}: {e}"
            )
            continue

    total_labels = current_label - 1
    total_labeled_pixels = (label_stack > 0).sum()
    total_skeleton_pixels = skeleton_stack.sum()

    logger.info(
        f"🔍 SKELETON_TO_LABELS: Created label mask with {total_labels} branches using skan's branch identification"
    )
    logger.info(
        f"🔍 SKELETON_TO_LABELS: Labeled {total_labeled_pixels}/{total_skeleton_pixels} skeleton pixels"
    )

    return label_stack[0] if was_2d else label_stack
