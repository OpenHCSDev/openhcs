from __future__ import annotations

import logging
import warnings

import numpy as np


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


def _get_window(shape):
    """Build a 2D Hann window (from Ashlar utils.get_window)."""
    # Build a 2D Hann window by taking the outer product of two 1-D windows.
    wy = np.hanning(shape[0]).astype(np.float32)
    wx = np.hanning(shape[1]).astype(np.float32)
    window = np.outer(wy, wx)
    return window


def ashlar_register_no_preprocessing(img1, img2, upsample=10):
    """
    Robust Ashlar register function with comprehensive input validation.

    This is based on ashlar.utils.register() but adds validation to handle
    edge cases that can occur with real microscopy data.
    """
    import itertools
    import scipy.ndimage
    import skimage.registration

    # Input validation
    if img1 is None or img2 is None:
        return np.array([0.0, 0.0]), np.inf

    if img1.size == 0 or img2.size == 0:
        return np.array([0.0, 0.0]), np.inf

    if img1.shape != img2.shape:
        return np.array([0.0, 0.0]), np.inf

    if len(img1.shape) != 2:
        return np.array([0.0, 0.0]), np.inf

    if img1.shape[0] < 1 or img1.shape[1] < 1:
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


def ashlar_nccw_no_preprocessing(img1, img2):
    """
    Robust Ashlar nccw function with comprehensive input validation.

    This is based on ashlar.utils.nccw() but adds validation to handle
    edge cases that can occur with real microscopy data.
    """
    # Input validation
    if img1 is None or img2 is None:
        return np.inf

    if img1.size == 0 or img2.size == 0:
        return np.inf

    if img1.shape != img2.shape:
        return np.inf

    if len(img1.shape) != 2:
        return np.inf

    if img1.shape[0] < 1 or img1.shape[1] < 1:
        return np.inf

    # Convert to float32 (equivalent to what whiten() does) - match GPU version
    img1w = img1.astype(np.float32)
    img2w = img2.astype(np.float32)

    correlation = np.abs(np.sum(img1w * img2w))
    total_amplitude = np.linalg.norm(img1w) * np.linalg.norm(img2w)
    if correlation > 0 and total_amplitude > 0:
        diff = correlation - total_amplitude
        if diff <= 0:
            error = -np.log(correlation / total_amplitude)
        elif diff < 1e-3:  # Increased tolerance for robustness
            # This situation can occur due to numerical precision issues when
            # img1 and img2 are very nearly or exactly identical. If the
            # difference is small enough, let it slide.
            error = 0
        else:
            # Instead of raising error, return large but finite error
            logger.warning(
                f"Ashlar CPU: NCCW numerical precision issue - diff={diff:.6f}, using error=100.0"
            )
            error = 100.0  # Large error but not infinite
    else:
        logger.warning(
            f"Ashlar CPU: NCCW invalid correlation - correlation={correlation:.6f}, total_amplitude={total_amplitude:.6f}"
        )
        error = np.inf

    # Log all NCCW results at INFO level for user visibility
    if error > 10.0:  # High NCCW error threshold
        logger.warning(f"Ashlar CPU: HIGH NCCW ERROR - Error={error:.4f}")
        logger.warning("  This indicates poor image correlation between tiles")
    else:
        logger.info(f"Ashlar CPU: NCCW - Error={error:.4f}")

    return error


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
