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

from openhcs.processing.backends.analysis.multi_template_matching_crop import multi_template_crop
from openhcs.processing.backends.analysis.multi_template_matching_ops import (
    _TEMPLATE_MATCH_OUTPUTS,
    OpenCVTemplateMatchMethod,
    TemplateMatchResult,
    TemplatePaddingMode,
    _apply_reference_crop_to_channels,
    _load_rotated_templates,
    _process_single_slice,
)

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
