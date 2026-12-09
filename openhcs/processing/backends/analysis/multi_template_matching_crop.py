"""Multi-template crop entrypoint."""

from __future__ import annotations

import logging
from typing import List, Tuple

import cv2
import numpy as np
from arraypipe.payload.vfs_protocol import DatasetInputFile

from openhcs.core.memory import numpy as numpy_func
from openhcs.core.pipeline.function_contracts import artifact_outputs
from openhcs.processing.backends.analysis.multi_template_matching_ops import (
    _TEMPLATE_MATCH_OUTPUTS,
    OpenCVTemplateMatchMethod,
    TemplateMatchResult,
    TemplatePaddingMode,
    _create_rotated_templates,
    _process_single_slice,
    _stack_with_padding,
)


logger = logging.getLogger(__name__)


@numpy_func
@artifact_outputs(*_TEMPLATE_MATCH_OUTPUTS)
def multi_template_crop(
    image_stack: np.ndarray,
    template_path: DatasetInputFile,
    score_threshold: float = 0.8,
    max_matches: int = 1,
    crop_margin: int = 0,
    method: OpenCVTemplateMatchMethod = OpenCVTemplateMatchMethod.CCOEFF_NORMED,
    use_best_match_only: bool = True,
    normalize_input: bool = True,
    pad_mode: TemplatePaddingMode = TemplatePaddingMode.CONSTANT,
    rotation_range: float = 0.0,
    rotation_step: float = 45.0,
    rotate_result: bool = True,
    crop_enabled: bool = True,
) -> Tuple[np.ndarray, List[TemplateMatchResult]]:
    """
    Perform multi-template matching on each slice of a 3D image stack and return cropped regions.

    This function applies template matching to each Z-slice independently, finds the best matches,
    and crops the regions around the matched templates. All cropped regions are stacked back into
    a 3D array with consistent dimensions.

    Parameters
    ----------
    template_path : str
        Path to the template image file (supports common formats: PNG, JPEG, TIFF)
    score_threshold : float, default=0.8
        Minimum correlation score for template matches (0.0 to 1.0)
    max_matches : int, default=1
        Maximum number of matches to find per slice
    crop_margin : int, default=0
        Additional pixels to include around the matched template region
    method : OpenCVTemplateMatchMethod
        OpenCV template matching method used by MTM.
    use_best_match_only : bool, default=True
        If True, only crop around the best match per slice
    normalize_input : bool, default=True
        Whether to normalize input slices to uint8 range for MTM processing
    pad_mode : str, default="constant"
        Padding mode for size normalization ('constant', 'edge', 'reflect', etc.)
    rotation_range : float, default=0.0
        Total rotation range in degrees (e.g., 360.0 for full rotation)
    rotation_step : float, default=45.0
        Rotation increment in degrees (e.g., 45.0 for 8 orientations)
    rotate_result : bool, default=True
        Whether to rotate cropped results back to upright orientation
    crop_enabled : bool, default=True
        Whether to crop regions around matches. If False, returns original stack with match results

    Returns
    -------
    cropped_stack : np.ndarray
        3D array of cropped regions stacked together (if crop_enabled=True),
        or original image stack (if crop_enabled=False)
    match_results : List[TemplateMatchResult]
        Detailed results for each slice including match info and crop coordinates

    Raises
    ------
    ImportError
        If MTM library is not installed
    ValueError
        If template image cannot be loaded or input dimensions are invalid
    """

    if image_stack.ndim != 3:
        raise ValueError(f"Expected 3D image stack, got {image_stack.ndim}D array")

    # Load template image
    template = cv2.imread(template_path, cv2.IMREAD_GRAYSCALE)
    if template is None:
        raise ValueError(f"Could not load template image from {template_path}")

    logger.info(f"Loaded template of size {template.shape} from {template_path}")

    # Generate rotated templates if rotation is enabled
    if rotation_range > 0:
        template_list = _create_rotated_templates(
            template, rotation_range, rotation_step
        )
        logger.info(
            f"Generated {len(template_list)} rotated templates (range: {rotation_range}°, step: {rotation_step}°)"
        )
    else:
        template_list = [("template_0", template)]

    # Results storage
    cropped_slices = []
    match_results = []

    logger.info(f"Processing {image_stack.shape[0]} slices with template matching")

    # Process each slice
    for z_idx in range(image_stack.shape[0]):
        slice_img = image_stack[z_idx]
        result = _process_single_slice(
            slice_img,
            template_list,
            z_idx,
            score_threshold,
            max_matches,
            crop_margin,
            use_best_match_only,
            normalize_input,
            method=method,
        )

        match_results.append(result)

        # Extract cropped slice from result or use original slice
        cropped_slice = result.apply_crop(
            slice_img, crop_enabled=crop_enabled, rotate_result=rotate_result
        )

        cropped_slices.append(cropped_slice)

    # Stack slices with consistent dimensions (only pad if cropping was enabled)
    if crop_enabled:
        cropped_stack = _stack_with_padding(cropped_slices, pad_mode)
        logger.info(
            f"Template matching complete. Cropped output shape: {cropped_stack.shape}"
        )
    else:
        # Return original stack when cropping is disabled
        cropped_stack = image_stack
        logger.info(
            f"Template matching complete. Original stack shape preserved: {cropped_stack.shape}"
        )

    return cropped_stack, match_results
