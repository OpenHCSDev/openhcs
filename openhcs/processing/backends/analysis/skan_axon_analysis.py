"""
Skan-based axon skeletonization and analysis for OpenHCS.

This module provides comprehensive axon analysis using the skan library,
including segmentation, skeletonization, and quantitative skeleton analysis.
Supports both 2D and 3D analysis modes with multiple output formats.
"""
from __future__ import annotations


import numpy as np
from typing import Optional, Tuple
import logging

from arraypipe.artifacts.main_flow_specs import MainFlowStackOutputSpec
from arraypipe.artifacts.specs import ArtifactSpec
from arraypipe.measurements.measurement_row_materialization import DataclassMeasurementColumnarRows

# OpenHCS imports
from openhcs.core.artifacts.relations import (
    ArtifactMeasurementSubjectRelation,
    ObjectMeasurementSubjectRelation,
)
from openhcs.core.artifacts.kinds import (
    ImageArtifactType,
    MeasurementsArtifactType,
    ObjectLabelsArtifactType,
)
from openhcs.core.materialization.contracts import MaterializationSpec
from openhcs.core.memory import numpy as numpy_func
from openhcs.core.pipeline.function_contracts import artifact_outputs
from openhcs.core.materialization.options import CsvOptions, TiffStackOptions
from openhcs.domains.microscopy.roi.options import ROIOptions
from openhcs.processing.backends.analysis.skan_axon_metrics import (
    AnalysisDimension,
    AxonBranchResult,
)
from openhcs.processing.backends.analysis.skan_axon_segmentation import (
    ImageEdge,
    ThresholdMethod,
    _filter_by_edge,
    _prune_skeleton,
    _remove_small_objects,
    _segment_axons,
    _skeleton_mask_to_labels,
    _skeletonize_3d,
)
from openhcs.processing.backends.analysis.skan_axon_summaries import (
    AxonAnalysisSummary,
    OutputMode,
    _compile_analysis_summary,
    _create_output_array_2d,
)

logger = logging.getLogger(__name__)


SKELETON_MASKS_OUTPUT = ArtifactSpec.output(
    "skeleton_masks",
    ObjectLabelsArtifactType,
    materialization=MaterializationSpec(ROIOptions()),
)
AXON_SUMMARY_OUTPUT = ArtifactSpec.output(
    "axon_summary",
    MeasurementsArtifactType,
    materialization=MaterializationSpec(CsvOptions()),
    relations=(ArtifactMeasurementSubjectRelation(),),
)
AXON_BRANCHES_OUTPUT = ArtifactSpec.output(
    "axon_branches",
    MeasurementsArtifactType,
    materialization=MaterializationSpec(CsvOptions()),
    relations=(
        ObjectMeasurementSubjectRelation(
            source=SKELETON_MASKS_OUTPUT.ref(),
            id_field="object_label",
        ),
    ),
)
SKELETON_VISUALIZATIONS_OUTPUT = MainFlowStackOutputSpec.output(
    "skeleton_visualizations",
    ImageArtifactType,
    materialization=MaterializationSpec(
        TiffStackOptions(
            summary_suffix="_skeleton_summary.txt",
        )
    ),
)


@artifact_outputs(
    AXON_SUMMARY_OUTPUT,
    AXON_BRANCHES_OUTPUT,
    SKELETON_VISUALIZATIONS_OUTPUT,
    SKELETON_MASKS_OUTPUT,
)
@numpy_func
def skan_axon_skeletonize_and_analyze(
    image_stack: np.ndarray,
    voxel_spacing: Tuple[float, float, float] = (1.0, 1.0, 1.0),
    threshold_method: ThresholdMethod = ThresholdMethod.OTSU,
    threshold_value: Optional[float] = None,
    min_object_size: int = 100,
    min_branch_length: float = 0.0,
    filter_edge: ImageEdge | None = None,
    return_skeleton_visualizations: bool = False,
    skeleton_visualization_mode: OutputMode = OutputMode.SKELETON_OVERLAY,
    analysis_dimension: AnalysisDimension = AnalysisDimension.THREE_D,
) -> tuple[
    np.ndarray,
    DataclassMeasurementColumnarRows,
    DataclassMeasurementColumnarRows,
    np.ndarray,
    np.ndarray,
]:
    """
    Skeletonize axon images and perform comprehensive skeleton analysis.

    Complete workflow: segmentation → skeletonization → analysis

    Args:
        image_stack: 3D grayscale image to skeletonize (Z, Y, X format)
        voxel_spacing: Physical voxel spacing (z, y, x) in micrometers
        threshold_method: Segmentation method (OTSU, MANUAL, ADAPTIVE)
        threshold_value: Manual threshold value (if threshold_method=MANUAL)
        min_object_size: Minimum object size for noise removal (voxels)
        min_branch_length: Minimum branch length threshold (micrometers)
        filter_edge: Keep only objects touching this edge ('left', 'right', 'top', 'bottom', or None for no filtering)
        return_skeleton_visualizations: Whether to generate skeleton visualizations as special output
        skeleton_visualization_mode: Type of visualization (SKELETON, SKELETON_OVERLAY, ORIGINAL, COMPOSITE)
        analysis_dimension: Analysis mode (TWO_D or THREE_D)
    Returns:
        Tuple containing:
        - Original image stack: Input image unchanged (Z, Y, X)
        - Axon analysis results: Complete analysis data structure
        - Skeleton visualizations: (Special output) List of visualization arrays if return_skeleton_visualizations=True
        - Skeleton mask: (Special output) Binary skeleton mask (Z, Y, X) - gets converted to ROIs by materializer
    """
    # Validate input
    if len(image_stack.shape) != 3:
        raise ValueError(
            f"Expected 3D image, got {len(image_stack.shape)}D with shape {image_stack.shape}"
        )

    if threshold_method == ThresholdMethod.MANUAL and threshold_value is None:
        raise ValueError("threshold_value required when threshold_method=MANUAL")

    logger.info(
        f"Starting skan axon analysis: {image_stack.shape} image (ndim={image_stack.ndim}, dtype={image_stack.dtype})"
    )
    logger.info(
        f"Parameters: threshold={threshold_method.value}, "
        f"analysis={analysis_dimension.value}, visualizations={return_skeleton_visualizations}"
    )

    # Step 1: Segmentation/Thresholding
    binary_stack = _segment_axons(image_stack, threshold_method, threshold_value)

    # Step 2: Noise removal
    if min_object_size > 0:
        binary_stack = _remove_small_objects(binary_stack, min_object_size)

    # Step 2.5: Edge filtering (keep only objects touching specified edge)
    if filter_edge is not None:
        binary_stack = _filter_by_edge(binary_stack, filter_edge)

    # Step 3: Skeletonization
    skeleton_stack = _skeletonize_3d(binary_stack)

    # Step 4: Skeleton analysis (initial pass to identify branches)
    branch_data = analysis_dimension.analyze_skeleton(skeleton_stack, voxel_spacing)
    analysis_type = analysis_dimension.analysis_label

    # Step 5: Prune small branches from skeleton (modifies skeleton geometry)
    if min_branch_length > 0 and len(branch_data) > 0:
        skeleton_stack = _prune_skeleton(
            skeleton_stack,
            branch_data,
            min_branch_length,
            voxel_spacing,
            analysis_dimension,
        )

        # Re-analyze after pruning to get updated branch data
        branch_data = analysis_dimension.analyze_skeleton(skeleton_stack, voxel_spacing)

    # Step 6: Generate skeleton visualizations if requested
    skeleton_visualizations: list[np.ndarray] = []
    if return_skeleton_visualizations:
        # Generate visualization for each slice
        for z in range(image_stack.shape[0]):
            slice_image = image_stack[z]
            slice_binary = binary_stack[z]
            slice_skeleton = skeleton_stack[z]

            # Create visualization for this slice
            visualization = _create_output_array_2d(
                slice_image, slice_binary, slice_skeleton, skeleton_visualization_mode
            )
            skeleton_visualizations.append(visualization)

    if skeleton_visualizations:
        skeleton_visualization_output = np.stack(skeleton_visualizations)
    else:
        skeleton_visualization_output = np.zeros_like(image_stack)

    # Step 7: Build the branch-label payload consumed by generic ROI rendering.
    skeleton_mask_output = _skeleton_mask_to_labels(skeleton_stack)

    # Step 8: Compile comprehensive results
    summary = _compile_analysis_summary(
        branch_data,
        skeleton_stack,
        binary_stack,
        image_stack,
        voxel_spacing,
        analysis_type,
        threshold_method,
        min_object_size,
        min_branch_length,
    )
    branch_rows = tuple(
        AxonBranchResult.from_mapping(object_label, row)
        for object_label, row in enumerate(
            branch_data.to_dict("records"),
            start=1,
        )
    )

    logger.info(f"Analysis complete: {len(branch_data)} branches found")
    logger.info(f"Returning skeleton labels: {skeleton_mask_output.shape}")

    # Return: original image, analysis results, skeleton visualizations, skeleton mask
    return (
        image_stack,
        DataclassMeasurementColumnarRows(
            (summary,),
            row_type=AxonAnalysisSummary,
        ),
        DataclassMeasurementColumnarRows(
            branch_rows,
            row_type=AxonBranchResult,
        ),
        skeleton_visualization_output,
        skeleton_mask_output,
    )
