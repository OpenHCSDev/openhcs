"""
Phase Correlation Functions for MIST Algorithm

GPU-accelerated phase correlation with subpixel accuracy.
"""
from __future__ import annotations


from typing import Tuple

from openhcs.processing.backends.pos_gen.mist.gpu_kernels import validate_cupy_array
from openhcs.processing.backends.pos_gen.mist.phase_correlation_nist import cp


def phase_correlation_gpu_only(
    image1: cp.ndarray,  # type: ignore
    image2: cp.ndarray,  # type: ignore
    *,
    window: bool = True,
    subpixel: bool = True,
    subpixel_radius: int = 3,
    regularization_eps_multiplier: float = 1000.0,
) -> Tuple[float, float]:
    """
    Full GPU phase correlation with all operations on device.

    Args:
        image1: First image (CuPy array)
        image2: Second image (CuPy array)
        window: Apply Hann window
        subpixel: Enable subpixel accuracy
        subpixel_radius: Radius for subpixel interpolation
        regularization_eps_multiplier: Multiplier for numerical stability

    Returns:
        (dy, dx) shift values
    """
    validate_cupy_array(image1, "image1")
    validate_cupy_array(image2, "image2")

    if image1.shape != image2.shape:
        raise ValueError(
            f"Images must have the same shape, got {image1.shape} and {image2.shape}"
        )

    # Ensure float32 and remove DC component (all GPU operations)
    img1 = image1.astype(cp.float32)
    img2 = image2.astype(cp.float32)

    img1 = img1 - cp.mean(img1)
    img2 = img2 - cp.mean(img2)

    # Apply Hann window (all GPU)
    if window:
        h, w = img1.shape
        win_y = cp.hanning(h).reshape(-1, 1)
        win_x = cp.hanning(w).reshape(1, -1)
        window_2d = win_y * win_x
        img1 = img1 * window_2d
        img2 = img2 * window_2d

    # FFT operations (GPU)
    fft1 = cp.fft.fft2(img1)
    fft2 = cp.fft.fft2(img2)

    # Cross-power spectrum with configurable regularization (GPU)
    cross_power = fft1 * cp.conj(fft2)
    magnitude = cp.abs(cross_power)

    # More robust regularization - use relative threshold
    eps = cp.finfo(cp.float32).eps * regularization_eps_multiplier
    magnitude_threshold = cp.maximum(eps, cp.mean(magnitude) * 1e-6)
    cross_power_norm = cross_power / (magnitude + magnitude_threshold)

    # Inverse FFT (GPU)
    correlation = cp.real(cp.fft.ifft2(cross_power_norm))

    # Find peak (GPU)
    peak_idx = cp.unravel_index(cp.argmax(correlation), correlation.shape)
    y_peak = peak_idx[0]  # Keep as CuPy scalar
    x_peak = peak_idx[1]  # Keep as CuPy scalar

    # Convert to signed shifts (GPU arithmetic)
    # For FFT shift conversion, peaks in second half represent negative shifts
    h, w = correlation.shape
    dy = cp.where(y_peak < h // 2, y_peak, y_peak - h)
    dx = cp.where(x_peak < w // 2, x_peak, x_peak - w)

    # Subpixel refinement (all GPU)
    if subpixel:
        # Convert to int for indexing
        y_peak_int = int(y_peak)
        x_peak_int = int(x_peak)

        y_min = cp.maximum(0, y_peak_int - subpixel_radius)
        y_max = cp.minimum(h, y_peak_int + subpixel_radius + 1)
        x_min = cp.maximum(0, x_peak_int - subpixel_radius)
        x_max = cp.minimum(w, x_peak_int + subpixel_radius + 1)

        region = correlation[y_min:y_max, x_min:x_max]

        total_mass = cp.sum(region)
        if total_mass > 0:
            # Create local coordinates for the region, then convert to global
            region_h, region_w = region.shape
            y_local, x_local = cp.mgrid[0:region_h, 0:region_w]

            # Calculate center of mass in local coordinates
            y_com_local = cp.sum(y_local * region) / total_mass
            x_com_local = cp.sum(x_local * region) / total_mass

            # Convert local COM to global coordinates
            y_com = y_min + y_com_local
            x_com = x_min + x_com_local

            # Apply same FFT coordinate conversion for subpixel values
            dy = cp.where(y_com < h // 2, y_com, y_com - h)
            dx = cp.where(x_com < w // 2, x_com, x_com - w)

    return float(dy), float(dx)
