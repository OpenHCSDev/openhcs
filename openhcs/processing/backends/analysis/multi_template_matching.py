"""
Multi-Template Matching functions for OpenHCS.

This module provides template matching capabilities using the Multi-Template-Matching library
to detect and crop regions of interest in image stacks.
"""
from __future__ import annotations


import logging
from typing import List, Optional, Tuple

import numpy as np
from arraypipe.memory import numpy as numpy_func
from arraypipe.payload.projected_image_output import SelectedPlaneImageOutput
from arraypipe.payload.vfs_protocol import DatasetInputFile
from arraypipe.pipeline.function_contracts import artifact_outputs
from python_introspect import set_signature_analysis_target

from openhcs.processing.backends.analysis.multi_template_matching_ops import (
    _TEMPLATE_MATCH_OUTPUTS,
    OpenCVTemplateMatchMethod,
    TemplateMatchResult,
    TemplatePaddingMode,
    _load_rotated_templates,
    _process_single_slice,
    _stack_with_padding,
)
from openhcs.processing.backends.analysis.multi_template_matching_ops import (
    _apply_reference_crop_to_channels,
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

    template_list = _load_rotated_templates(
        template_path, rotation_range, rotation_step
    )
    cropped_slices = []
    match_results = []

    logger.info(f"Processing {image_stack.shape[0]} slices with template matching")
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
        cropped_slices.append(
            result.apply_crop(
                slice_img, crop_enabled=crop_enabled, rotate_result=rotate_result
            )
        )

    cropped_stack = (
        _stack_with_padding(cropped_slices, pad_mode) if crop_enabled else image_stack
    )
    return cropped_stack, match_results


logger = logging.getLogger(__name__)


def _match_reference_channel(
    image_stack: np.ndarray,
    template_path: DatasetInputFile,
    reference_channel: int,
    *,
    score_threshold: float,
    max_matches: int,
    crop_margin: int,
    method: OpenCVTemplateMatchMethod,
    use_best_match_only: bool,
    normalize_input: bool,
    rotation_range: float,
    rotation_step: float,
) -> tuple[np.ndarray, TemplateMatchResult]:
    """Validate stack + reference channel, load templates, and match the reference slice."""
    if not isinstance(image_stack, np.ndarray):
        logger.warning("Converting template-matching input from %s", type(image_stack))
        image_stack = np.array(image_stack)
    if image_stack.ndim != 3:
        raise ValueError(f"Expected 3D image stack, got {image_stack.ndim}D array")
    if reference_channel < 0 or reference_channel >= image_stack.shape[0]:
        raise ValueError(
            f"reference_channel {reference_channel} is out of range for stack with {image_stack.shape[0]} channels"
        )
    template_list = _load_rotated_templates(
        template_path, rotation_range, rotation_step
    )
    reference_result = _process_single_slice(
        image_stack[reference_channel],
        template_list,
        reference_channel,
        score_threshold,
        max_matches,
        crop_margin,
        use_best_match_only,
        normalize_input,
        method=method,
    )
    return image_stack, reference_result


@numpy_func
@artifact_outputs(*_TEMPLATE_MATCH_OUTPUTS)
def multi_template_crop_reference_channel(
    image_stack: np.ndarray,
    template_path: DatasetInputFile,
    reference_channel: int = 0,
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
    Perform template matching on a reference channel and apply the same crop to all channels.

    This function uses ONE channel (e.g., brightfield) for template matching, then applies
    the same crop coordinates to ALL channels in the stack. Perfect for multi-channel imaging
    where you want to use a bright, high-contrast channel for matching but crop all channels.

    Parameters
    ----------
    reference_channel : int, default=0
        Channel index to use for template matching (0-based). All other channels
        will be cropped using the coordinates found in this channel.

    Returns
    -------
    cropped_stack : np.ndarray
        3D array where ALL channels are cropped using the reference channel's best match
    match_results : List[TemplateMatchResult]
        Results from the reference channel matching (other channels marked as "applied")

    Raises
    ------
    ImportError
        If MTM library is not installed
    ValueError
        If template image cannot be loaded, reference_channel is invalid, or input dimensions are invalid
    """
    image_stack, reference_result = _match_reference_channel(
        image_stack,
        template_path,
        reference_channel,
        score_threshold=score_threshold,
        max_matches=max_matches,
        crop_margin=crop_margin,
        method=method,
        use_best_match_only=use_best_match_only,
        normalize_input=normalize_input,
        rotation_range=rotation_range,
        rotation_step=rotation_step,
    )
    return _apply_reference_crop_to_channels(
        image_stack,
        reference_result,
        reference_channel,
        list(range(image_stack.shape[0])),
        crop_enabled=crop_enabled,
        rotate_result=rotate_result,
        pad_mode=pad_mode,
    )


@numpy_func
@artifact_outputs(*_TEMPLATE_MATCH_OUTPUTS)
def multi_template_crop_subset(
    image_stack: np.ndarray,
    template_path: DatasetInputFile,
    reference_channel: int = 0,
    target_channels: Optional[List[int]] = None,
    score_threshold: float = 0.8,
    max_matches: int = 1,
    crop_margin: int = 0,
    method: OpenCVTemplateMatchMethod = OpenCVTemplateMatchMethod.CCOEFF,
    use_best_match_only: bool = True,
    normalize_input: bool = True,
    pad_mode: TemplatePaddingMode = TemplatePaddingMode.CONSTANT,
    rotation_range: float = 0.0,
    rotation_step: float = 45.0,
    rotate_result: bool = True,
    crop_enabled: bool = True,
) -> Tuple[SelectedPlaneImageOutput, List[TemplateMatchResult]]:
    """
    Perform template matching on a reference channel and crop only specified target channels.

    This function uses ONE channel for template matching, then crops only the specified
    subset of channels. Perfect when you want to use brightfield for matching but only
    crop specific fluorescence channels.

    Parameters
    ----------
    reference_channel : int, default=0
        Channel index to use for template matching (0-based)
    target_channels : List[int], optional
        List of channel indices to crop. If None, crops all channels.
        Example: [0, 2, 3] to crop channels 0, 2, and 3 only

    Returns
    -------
    cropped_stack : SelectedPlaneImageOutput
        Array-compatible 3D crop retaining the ordered source channel indices.
        Use np.asarray(cropped_stack) to obtain a NumPy array outside a pipeline.
    match_results : List[TemplateMatchResult]
        Results for each target channel (reference channel gets actual results, others get "applied")

    Examples
    --------
    # Use brightfield (channel 0) to match, crop only DAPI (channel 1) and GFP (channel 2)
    cropped, results = multi_template_crop_subset(
        stack, "template.png",
        reference_channel=0,
        target_channels=[1, 2]
    )
    """
    if target_channels is None:
        target_channels = list(range(image_stack.shape[0]))
    for ch in target_channels:
        if ch < 0 or ch >= image_stack.shape[0]:
            raise ValueError(
                f"target_channel {ch} is out of range for stack with {image_stack.shape[0]} channels"
            )
    if reference_channel not in target_channels:
        logger.warning(
            f"Reference channel {reference_channel} is not in target_channels {target_channels}. "
            f"Template matching will be performed but reference channel won't be in output."
        )

    image_stack, reference_result = _match_reference_channel(
        image_stack,
        template_path,
        reference_channel,
        score_threshold=score_threshold,
        max_matches=max_matches,
        crop_margin=crop_margin,
        method=method,
        use_best_match_only=use_best_match_only,
        normalize_input=normalize_input,
        rotation_range=rotation_range,
        rotation_step=rotation_step,
    )
    cropped_stack, target_results = _apply_reference_crop_to_channels(
        image_stack,
        reference_result,
        reference_channel,
        target_channels,
        crop_enabled=crop_enabled,
        rotate_result=rotate_result,
        pad_mode=pad_mode,
    )
    return (
        SelectedPlaneImageOutput(cropped_stack, tuple(target_channels)),
        target_results,
    )


set_signature_analysis_target(
    multi_template_crop_reference_channel,
    multi_template_crop,
)
set_signature_analysis_target(
    multi_template_crop_subset,
    multi_template_crop,
)
