from __future__ import annotations

from typing import Unpack

import numpy as np

from openhcs.processing.backends.cellprofiler.thresholding_family.threshold_primitive_backends import (
    threshold_primitives,
)
from openhcs.processing.backends.cellprofiler.thresholding_family.threshold_primitives import (
    CellProfilerThresholdAssignment,
)
from openhcs.processing.backends.cellprofiler.thresholding_family.threshold_settings import (
    CellProfilerThresholdMethod,
    GlobalThresholdKeywordArguments,
    GlobalThresholdMethodParameters,
    GlobalThresholdRequest,
)
from openhcs.processing.backends.cellprofiler.thresholding_family.threshold_types import (
    clip_threshold,
    threshold_mask_for_image_domain,
)
import scipy.interpolate


def cellprofiler_get_global_threshold(
    image: np.ndarray,
    *,
    mask: np.ndarray | None = None,
    threshold_method: CellProfilerThresholdMethod = CellProfilerThresholdMethod.OTSU,
    threshold_min: float = 0,
    threshold_max: float = 1,
    threshold_correction_factor: float = 1,
    assign_middle_to_foreground: CellProfilerThresholdAssignment = CellProfilerThresholdAssignment.FOREGROUND,
    log_transform: bool = False,
    proven_unit_interval_scale: int | None = None,
    method_parameters: GlobalThresholdMethodParameters | None = None,
    **kwargs: Unpack[GlobalThresholdKeywordArguments],
) -> float:
    """Compute one global threshold using independent CP-compatible semantics."""
    primitives = threshold_primitives()
    method = threshold_method
    assignment = assign_middle_to_foreground
    if method_parameters is not None and kwargs:
        raise TypeError(
            "Pass either method_parameters or individual threshold method keyword arguments, not both."
        )
    resolved_parameters = (
        GlobalThresholdMethodParameters.from_kwargs(**kwargs)
        if method_parameters is None
        else method_parameters
    )
    threshold_image = np.asarray(image, dtype=np.float32)
    if log_transform:
        threshold_image, conversion = primitives.log_transform(threshold_image)
    else:
        conversion = None
    threshold_mask = (
        None
        if mask is None
        else threshold_mask_for_image_domain(
            mask, threshold_image.shape, context="Global threshold"
        )
    )
    values = (
        threshold_image[threshold_mask]
        if threshold_mask is not None
        else threshold_image.ravel()
    )
    finite_values = np.isfinite(values)
    if not bool(np.all(finite_values)):
        values = values[finite_values]
    if values.size == 0:
        threshold = 0.0
    elif np.all(values == values.ravel()[0]):
        threshold = float(values.ravel()[0])
    else:
        threshold = method.compute_global_threshold(
            GlobalThresholdRequest(
                primitives=primitives,
                threshold_image=threshold_image,
                threshold_mask=threshold_mask,
                values=values,
                assignment=assignment,
                log_transform=log_transform,
                proven_unit_interval_scale=(
                    proven_unit_interval_scale if not log_transform else None
                ),
                method_parameters=resolved_parameters,
            )
        )
    if conversion is not None:
        threshold = float(primitives.inverse_log_transform(threshold, conversion))
    threshold *= threshold_correction_factor
    return clip_threshold(threshold, threshold_min, threshold_max)


def cellprofiler_get_adaptive_threshold(
    image: np.ndarray,
    *,
    mask: np.ndarray | None = None,
    threshold_method: CellProfilerThresholdMethod = CellProfilerThresholdMethod.OTSU,
    window_size: int = 50,
    threshold_min: float = 0,
    threshold_max: float = 1,
    threshold_correction_factor: float = 1,
    assign_middle_to_foreground: CellProfilerThresholdAssignment = CellProfilerThresholdAssignment.FOREGROUND,
    global_limits: tuple[float, float] = (0.7, 1.5),
    log_transform: bool = False,
    method_parameters: GlobalThresholdMethodParameters | None = None,
    **kwargs: Unpack[GlobalThresholdKeywordArguments],
) -> np.ndarray:
    """Compute CP-style adaptive thresholds without depending on CP packages."""
    primitives = threshold_primitives()
    if method_parameters is not None and kwargs:
        raise TypeError(
            "Pass either method_parameters or individual threshold method keyword arguments, not both."
        )
    resolved_parameters = (
        GlobalThresholdMethodParameters.from_kwargs(**kwargs)
        if method_parameters is None
        else method_parameters
    )
    method = threshold_method
    assignment = assign_middle_to_foreground
    data = np.asarray(image, dtype=np.float32)
    if mask is not None:
        data = np.where(np.asarray(mask, dtype=bool), data, False)
    if log_transform:
        transformed, conversion = primitives.log_transform(data)
    else:
        transformed = data
        conversion = None
    if transformed.size == 0 or np.all(np.isnan(transformed)):
        thresholds = np.zeros_like(transformed)
    elif np.all(transformed == transformed.ravel()[0]):
        thresholds = np.full_like(transformed, transformed.ravel()[0])
    elif method.is_sauvola:
        if window_size % 2 == 0:
            window_size += 1
        thresholds = primitives.sauvola_threshold_image(
            transformed, window_size=window_size
        )
    else:
        thresholds = adaptive_threshold_blocks(
            transformed,
            window_size=window_size,
            threshold_method=method,
            assign_middle_to_foreground=assignment,
            method_parameters=resolved_parameters,
        )
    global_value = cellprofiler_get_global_threshold(
        transformed,
        mask=None,
        threshold_method=method,
        threshold_min=threshold_min,
        threshold_max=threshold_max,
        threshold_correction_factor=threshold_correction_factor,
        assign_middle_to_foreground=assignment,
        log_transform=False,
        method_parameters=resolved_parameters,
    )
    if conversion is not None:
        thresholds = primitives.inverse_log_transform(thresholds, conversion)
        global_value = float(primitives.inverse_log_transform(global_value, conversion))
    thresholds = thresholds * threshold_correction_factor
    t_min = max(threshold_min, global_value * global_limits[0])
    t_max = min(threshold_max, global_value * global_limits[1])
    thresholds[thresholds < t_min] = t_min
    thresholds[thresholds > t_max] = t_max
    return thresholds


def adaptive_threshold_blocks(
    image: np.ndarray,
    *,
    window_size: int,
    threshold_method: CellProfilerThresholdMethod,
    assign_middle_to_foreground: CellProfilerThresholdAssignment,
    method_parameters: GlobalThresholdMethodParameters,
) -> np.ndarray:

    image_size = np.array(image.shape[:2], dtype=int)
    nblocks = image_size // window_size
    if any((count < 2 for count in nblocks)):
        raise ValueError(
            f"Adaptive window cannot exceed 50% of an image dimension.\nWindow of {window_size}px is too large for a {image_size[1]}x{image_size[0]} image"
        )
    increment = np.array(image_size, dtype=float) / np.array(nblocks, dtype=float)
    block_threshold = np.zeros([nblocks[0], nblocks[1]])
    for row in range(nblocks[0]):
        row_start = int(row * increment[0])
        row_stop = int((row + 1) * increment[0])
        for column in range(nblocks[1]):
            column_start = int(column * increment[1])
            column_stop = int((column + 1) * increment[1])
            block = image[row_start:row_stop, column_start:column_stop]
            block = block[~np.logical_not(block)]
            block_threshold[row, column] = block_threshold_value(
                block,
                threshold_method=threshold_method,
                assign_middle_to_foreground=assign_middle_to_foreground,
                method_parameters=method_parameters,
            )
    spline_order = min(3, int(np.min(nblocks)) - 1)
    row_start = int(increment[0] / 2)
    row_end = int((nblocks[0] - 0.5) * increment[0])
    column_start = int(increment[1] / 2)
    column_end = int((nblocks[1] - 0.5) * increment[1])
    interpolation = scipy.interpolate.RectBivariateSpline(
        np.linspace(row_start, row_end, nblocks[0]),
        np.linspace(column_start, column_end, nblocks[1]),
        block_threshold,
        bbox=(0.5, image.shape[0] - 0.5, 0.5, image.shape[1] - 0.5),
        kx=spline_order,
        ky=spline_order,
    )
    return interpolation(
        np.linspace(0.5, int(nblocks[0] * increment[0]) - 0.5, image.shape[0]),
        np.linspace(0.5, int(nblocks[1] * increment[1]) - 0.5, image.shape[1]),
    )


def block_threshold_value(
    block: np.ndarray,
    *,
    threshold_method: CellProfilerThresholdMethod,
    assign_middle_to_foreground: CellProfilerThresholdAssignment,
    method_parameters: GlobalThresholdMethodParameters,
) -> float:
    if block.size == 0:
        return 0.0
    if np.all(block == block[0]):
        return float(block[0])
    if (
        threshold_method.is_multi_otsu
        and np.unique(block).size < 3
    ):
        return threshold_primitives().otsu_threshold(block)
    return cellprofiler_get_global_threshold(
        block,
        threshold_method=threshold_method,
        assign_middle_to_foreground=assign_middle_to_foreground,
        threshold_min=0,
        threshold_max=1,
        threshold_correction_factor=1,
        log_transform=False,
        method_parameters=method_parameters,
    )
