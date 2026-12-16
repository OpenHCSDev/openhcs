from __future__ import annotations

import itertools
import logging
import math
import warnings

import numpy as np
import scipy.ndimage
import skimage.registration


logger = logging.getLogger(__name__)


class DataWarning(Warning):
    """Warnings about the content of user-provided image data."""


def warn_data(message):
    """Issue a warning about image data."""
    warnings.warn(message, DataWarning)


class Intersection:
    """Calculate intersection region between two tiles (extracted from Ashlar)."""

    @classmethod
    def _array_module(cls):
        return np

    def __init__(self, corners1, corners2, min_size=0):
        xp = self._array_module()
        if np.isscalar(min_size):
            min_size = xp.full(2, min_size)
        else:
            min_size = xp.asarray(min_size)
        self._calculate(corners1, corners2, min_size)

    def _calculate(self, corners1, corners2, min_size):
        """Calculate intersection parameters with robust boundary validation."""
        xp = self._array_module()
        # corners1 and corners2 are arrays of shape (2, 2) containing
        # the upper-left and lower-right corners of the two tiles
        max_shape = (corners2 - corners1).max(axis=0)
        min_size = xp.clip(min_size, 1, max_shape)
        position = corners1.max(axis=0)
        initial_shape = xp.floor(corners2.min(axis=0) - position).astype(int)
        clipped_shape = xp.maximum(initial_shape, min_size)
        self.shape = xp.ceil(clipped_shape).astype(int)
        self.padding = self.shape - initial_shape

        # Calculate offsets with boundary validation
        raw_offsets = xp.maximum(position - corners1 - self.padding, 0)

        # Validate that offsets + shape don't exceed tile boundaries
        tile_sizes = corners2 - corners1
        for i in range(2):
            # Ensure offset + shape <= tile_size for each tile
            max_offset = tile_sizes[i] - self.shape
            raw_offsets[i] = xp.minimum(raw_offsets[i], xp.maximum(max_offset, 0))

            # Ensure shape doesn't exceed available space
            available_space = tile_sizes[i] - raw_offsets[i]
            self.shape = xp.minimum(self.shape, available_space.astype(int))

        # Final validation - ensure shape is positive
        self.shape = xp.maximum(self.shape, 1)

        self.offsets = raw_offsets.astype(int)

        # Calculate fractional offset difference for subpixel accuracy
        offset_diff = self.offsets[1] - self.offsets[0]
        self.offset_diff_frac = offset_diff - xp.round(offset_diff)


def _get_window(shape, *, xp=np):
    """Build a 2D Hann window (from Ashlar utils.get_window) on ``xp``."""
    wy = xp.hanning(shape[0]).astype(xp.float32)
    wx = xp.hanning(shape[1]).astype(xp.float32)
    return xp.outer(wy, wx)


def _has_valid_2d_pair(img1, img2) -> bool:
    if img1 is None or img2 is None:
        return False
    if img1.size == 0 or img2.size == 0:
        return False
    if img1.shape != img2.shape or len(img1.shape) != 2:
        return False
    return img1.shape[0] >= 1 and img1.shape[1] >= 1


def nccw_error_from_correlation(
    correlation: float,
    total_amplitude: float,
    *,
    backend_label: str,
) -> float:
    """Convert raw Ashlar correlation and amplitude into a logged NCCW error."""
    if correlation > 0 and total_amplitude > 0:
        diff = correlation - total_amplitude
        if diff <= 0:
            error = float(-math.log(correlation / total_amplitude))
        elif diff < 1e-3:
            # Numerical precision tolerance when tiles are nearly identical.
            error = 0.0
        else:
            logger.warning(
                f"Ashlar {backend_label}: NCCW numerical precision issue - diff={diff:.6f}, using error=100.0"
            )
            error = 100.0
    else:
        logger.warning(
            f"Ashlar {backend_label}: NCCW invalid correlation - correlation={correlation:.6f}, total_amplitude={total_amplitude:.6f}"
        )
        error = float("inf")

    if error > 10.0:
        logger.warning(f"Ashlar {backend_label}: HIGH NCCW ERROR - Error={error:.4f}")
        logger.warning("  This indicates poor image correlation between tiles")
    else:
        logger.info(f"Ashlar {backend_label}: NCCW - Error={error:.4f}")

    return error


def ashlar_register_no_preprocessing(img1, img2, upsample=10):
    """
    Robust Ashlar register function with comprehensive input validation.

    This is based on ashlar.utils.register() but adds validation to handle
    edge cases that can occur with real microscopy data.
    """

    if not _has_valid_2d_pair(img1, img2):
        return np.array([0.0, 0.0]), np.inf

    # Convert to float32 (equivalent to what whiten() does) - match GPU version
    img1w = img1.astype(np.float32)
    img2w = img2.astype(np.float32)

    # Apply windowing function (from original Ashlar)
    img1w = img1w * _get_window(img1w.shape)
    img2w = img2w * _get_window(img2w.shape)

    # Use skimage's phase cross correlation with error handling
    try:
        shift = skimage.registration.phase_cross_correlation(
            img1w, img2w, upsample_factor=upsample, normalization=None
        )[0]
    except (ArithmeticError, RuntimeError, TypeError, ValueError) as e:
        # If phase correlation fails, return large error
        logger.error(f"Ashlar CPU: PHASE CORRELATION FAILED - Exception: {e}")
        logger.error("  Returning infinite error")
        return np.array([0.0, 0.0]), np.inf

    # At this point we may have a shift in the wrong quadrant since the FFT
    # assumes the signal is periodic. We test all four possibilities and return
    # the shift that gives the highest direct correlation (sum of products).
    shape = np.array(img1.shape)
    shift_pos = (shift + shape) % shape
    shift_neg = shift_pos - shape
    shifts = list(itertools.product(*zip(shift_pos, shift_neg)))
    correlations = []
    for s in shifts:
        try:
            shifted_img = scipy.ndimage.shift(img2w, s, order=0)
            corr = np.abs(np.sum(img1w * shifted_img))
            correlations.append(corr)
        except Exception:
            correlations.append(0.0)

    if not correlations or max(correlations) == 0:
        logger.warning(
            "Ashlar CPU: NO VALID CORRELATIONS - All correlations failed or zero"
        )
        return np.array([0.0, 0.0]), np.inf

    idx = np.argmax(correlations)
    shift = shifts[idx]
    correlation = correlations[idx]
    total_amplitude = np.linalg.norm(img1w) * np.linalg.norm(img2w)
    if correlation > 0 and total_amplitude > 0:
        error = -np.log(correlation / total_amplitude)
    else:
        error = np.inf

    # Log all correlation results at INFO level for user visibility
    if error > 1.0:  # High error threshold for Ashlar
        logger.warning(
            f"Ashlar CPU: HIGH CORRELATION ERROR - Error={error:.4f}, Shift=({shift[0]:.2f}, {shift[1]:.2f})"
        )
        logger.warning("  This indicates poor overlap or image quality between tiles")
    else:
        logger.info(
            f"Ashlar CPU: Correlation - Error={error:.4f}, Shift=({shift[0]:.2f}, {shift[1]:.2f})"
        )

    return shift, error


def ashlar_nccw_for_backend(
    img1,
    img2,
    *,
    xp,
    backend_label: str,
    validate_pair: bool = True,
) -> float:
    """Compute Ashlar NCCW error on array module ``xp``."""
    if validate_pair and not _has_valid_2d_pair(img1, img2):
        return float("inf")
    if not isinstance(img1, xp.ndarray):
        img1 = xp.asarray(img1)
    if not isinstance(img2, xp.ndarray):
        img2 = xp.asarray(img2)
    img1w = img1.astype(xp.float32)
    img2w = img2.astype(xp.float32)
    correlation = float(xp.abs(xp.sum(img1w * img2w)))
    total_amplitude = float(xp.linalg.norm(img1w) * xp.linalg.norm(img2w))
    return nccw_error_from_correlation(
        correlation,
        total_amplitude,
        backend_label=backend_label,
    )


def ashlar_nccw_no_preprocessing(img1, img2):
    """
    Robust Ashlar nccw function with comprehensive input validation.

    This is based on ashlar.utils.nccw() but adds validation to handle
    edge cases that can occur with real microscopy data.
    """
    return ashlar_nccw_for_backend(img1, img2, xp=np, backend_label="CPU")


def ashlar_crop(img, offset, shape):
    """
    Robust Ashlar crop function with comprehensive boundary validation.

    This is based on ashlar.utils.crop() but adds validation to handle
    edge cases that can occur with real microscopy data.
    """
    # Input validation
    if img is None or img.size == 0:
        raise ValueError("Cannot crop from empty or None image")

    # Convert to integers and validate
    start = offset.round().astype(int)
    shape = np.round(shape).astype(int)

    # Ensure start is non-negative
    start = np.maximum(start, 0)

    # Ensure shape is positive
    shape = np.maximum(shape, 1)

    # Validate bounds
    img_height, img_width = img.shape[:2]
    end = start + shape

    # Clamp to image boundaries
    start[0] = min(start[0], img_height - 1)
    start[1] = min(start[1], img_width - 1)
    end[0] = min(end[0], img_height)
    end[1] = min(end[1], img_width)

    # Ensure we have a valid region
    if end[0] <= start[0] or end[1] <= start[1]:
        # Return minimum valid region if bounds are invalid
        return img[start[0] : start[0] + 1, start[1] : start[1] + 1]

    return img[start[0] : end[0], start[1] : end[1]]
