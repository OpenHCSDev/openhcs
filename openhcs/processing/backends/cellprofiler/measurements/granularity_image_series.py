from __future__ import annotations

import hashlib
import time
from dataclasses import dataclass

import cv2
import numpy as np
from scipy import ndimage as ndi
from skimage import morphology
from metaclass_registry.caches import ProcessLocalBoundedCache, SynchronizedBoundedCache

from openhcs.processing.backends.cellprofiler._granularity_native import sample_order_one_grid as _sample_order_one_grid
from openhcs.processing.backends.cellprofiler.measurements.granularity_reconstruction import (
    granularity_grey_erosion,
    granularity_reconstruction_series,
    log_profile,
)

GRANULARITY_SPECTRUM_LENGTH = 16


@dataclass(frozen=True, slots=True)
class GranularitySamplingGrid:
    """CP logical extent, physical samples and coordinate-grid policy."""

    logical_shape: tuple[float, float]

    def __post_init__(self) -> None:
        if len(self.logical_shape) != 2 or not all(
            np.isfinite(value) for value in self.logical_shape
        ):
            raise ValueError("Granularity logical grids require two finite dimensions.")
        object.__setattr__(
            self, "logical_shape", tuple(float(value) for value in self.logical_shape)
        )

    @property
    def array_shape(self) -> tuple[int, int]:
        rows, cols = self.logical_shape
        return (max(0, int(np.ceil(rows))), max(0, int(np.ceil(cols))))

    def subsampled(self, factor: float) -> GranularitySamplingGrid:
        rows, cols = self.logical_shape
        scale = float(factor)
        return type(self)((rows * scale, cols * scale))

    def coordinate_scales_from(
        self, source: GranularitySamplingGrid
    ) -> tuple[float, float]:
        source_rows, source_cols = source.logical_shape
        target_rows, target_cols = self.logical_shape
        return (
            (source_rows - 1.0) / (target_rows - 1.0) if target_rows > 1.0 else 0.0,
            (source_cols - 1.0) / (target_cols - 1.0) if target_cols > 1.0 else 0.0,
        )

    def for_image(self, image: np.ndarray) -> GranularityImageSampler:
        """Bind one 2-D source image to this sampling grid."""
        return GranularityImageSampler(sampling_grid=self, source_image=image)


@dataclass(frozen=True, slots=True)
class GranularityImageSampler:
    """Granularity sampling grid bound to one source image."""

    sampling_grid: GranularitySamplingGrid
    source_image: np.ndarray

    def sample_pixels(
        self, *, coordinate_scales: tuple[float, float]
    ) -> np.ndarray:
        """Sample origin-scaled coordinates without materializing coordinate planes."""
        image_array = np.asarray(self.source_image)
        if image_array.ndim != 2:
            raise ValueError("Granularity sampling requires a 2-D image.")
        dtype = image_array.dtype.newbyteorder("=")
        output = np.empty(self.sampling_grid.array_shape, dtype=dtype)
        if np.iscomplexobj(image_array):
            output.real = self.sampling_grid.for_image(
                image_array.real
            ).sample_pixels(coordinate_scales=coordinate_scales)
            output.imag = self.sampling_grid.for_image(
                image_array.imag
            ).sample_pixels(coordinate_scales=coordinate_scales)
        else:
            _sample_order_one_grid(
                np.ascontiguousarray(image_array, dtype=dtype),
                output,
                float(coordinate_scales[0]),
                float(coordinate_scales[1]),
            )
        return output

    def sample_positions(
        self,
        source: GranularitySamplingGrid,
        rows: np.ndarray,
        columns: np.ndarray,
    ) -> np.ndarray:
        """Sample supplied physical positions through the same logical grid policy."""
        scales = self.sampling_grid.coordinate_scales_from(source)
        coordinates = (
            np.asarray(rows, dtype=np.float64) * scales[0],
            np.asarray(columns, dtype=np.float64) * scales[1],
        )
        return ndi.map_coordinates(self.source_image, coordinates, order=1)

    def sample_grid(
        self, source: GranularitySamplingGrid
    ) -> np.ndarray:
        """Sample another logical grid with CP endpoint coordinate scales."""
        return self.sample_pixels(
            coordinate_scales=self.sampling_grid.coordinate_scales_from(source)
        )


@dataclass(frozen=True, slots=True)
class GranularityImageSeries:
    """Background-corrected image and reconstruction series."""

    pixels: np.ndarray
    grid: GranularitySamplingGrid
    reconstructions: tuple[np.ndarray, ...]


@dataclass(frozen=True, kw_only=True)
class SubsampleSizeBackgroundSubsampleSizeMixin:
    """Shared subsample_size, background_subsample_size, element_radius declarations."""

    __slots__ = ()

    subsample_size: float
    background_subsample_size: float
    element_radius: int
    spectrum_length: int


@dataclass(frozen=True, slots=True, kw_only=True)
class GranularityImageSeriesRequest(SubsampleSizeBackgroundSubsampleSizeMixin):
    """Request for reusable background-corrected granularity reconstructions."""

    image: np.ndarray
    profile_function: str

    @classmethod
    def compute(
        cls,
        image: np.ndarray,
        *,
        subsample_size: float,
        background_subsample_size: float,
        element_radius: int,
        spectrum_length: int,
        profile_function: str,
    ) -> GranularityImageSeries:
        return cls(
            image=image,
            subsample_size=subsample_size,
            background_subsample_size=background_subsample_size,
            element_radius=element_radius,
            spectrum_length=spectrum_length,
            profile_function=profile_function,
        ).series()

    def log_profile(self, label: str, seconds: float, **fields: object) -> None:
        log_profile(label, seconds, function=self.profile_function, **fields)

    def series(self) -> GranularityImageSeries:
        image_array = np.asarray(self.image)
        phase_started_at = time.perf_counter()
        dtype, shape, digest = granularity_image_content_key(image_array)
        self.log_profile(
            "granularity_series_key", time.perf_counter() - phase_started_at
        )
        key = (
            dtype,
            shape,
            digest,
            float(self.subsample_size),
            float(self.background_subsample_size),
            int(self.element_radius),
            int(self.spectrum_length),
        )
        cache = GranularityImageSeriesCache.process_cache()
        entry = cache.cached_value(key)
        if entry is not None:
            self.log_profile("granularity_series_cache_hit", 0.0)
            return entry
        phase_started_at = time.perf_counter()
        pixels, grid = background_corrected_pixels(
            image_array,
            self.subsample_size,
            self.background_subsample_size,
            self.element_radius,
        )
        self.log_profile(
            "granularity_background_correct",
            time.perf_counter() - phase_started_at,
            shape=tuple((int(value) for value in pixels.shape)),
        )
        phase_started_at = time.perf_counter()
        reconstructions = granularity_reconstruction_series(
            pixels, self.spectrum_length
        )
        self.log_profile(
            "granularity_reconstruction_series",
            time.perf_counter() - phase_started_at,
            reconstructions=len(reconstructions),
        )
        series = GranularityImageSeries(
            pixels=pixels, grid=grid, reconstructions=reconstructions
        )
        return cache.store_value(key, series)


@dataclass
class GranularityImageSeriesCache(
    SynchronizedBoundedCache[
        tuple[str, tuple[int, ...], bytes, float, float, int, int],
        GranularityImageSeries,
    ],
    ProcessLocalBoundedCache[
        tuple[str, tuple[int, ...], bytes, float, float, int, int],
        GranularityImageSeries,
    ],
):
    """Process-local reconstructed spectra; calculation and keys stay numerical."""

    max_entries: int = 16


def granularity_array_content_key(
    array: np.ndarray,
) -> tuple[str, tuple[int, ...], bytes]:
    """Return an exact content key for a granularity array."""
    contiguous = np.ascontiguousarray(array)
    digest = hashlib.sha1(contiguous.view(np.uint8)).digest()
    return (
        str(contiguous.dtype),
        tuple((int(value) for value in contiguous.shape)),
        digest,
    )


def granularity_image_content_key(
    image: np.ndarray,
) -> tuple[str, tuple[int, ...], bytes]:
    """Return an exact value key for deterministic granularity series reuse."""
    return granularity_array_content_key(image)


def background_corrected_pixels(
    image: np.ndarray,
    subsample_size: float,
    background_subsample_size: float,
    element_radius: int,
) -> tuple[np.ndarray, GranularitySamplingGrid]:
    """Return background-subtracted pixels and their owned CP sampling grid."""
    image = np.asarray(image)
    original_grid = GranularitySamplingGrid(tuple(image.shape))
    if subsample_size < 1:
        grid = original_grid.subsampled(subsample_size)
        scale = 1.0 / float(subsample_size)
        pixels = grid.for_image(image).sample_pixels(coordinate_scales=(scale, scale))
    else:
        pixels = image.copy()
        grid = original_grid
    if background_subsample_size < 1:
        background_grid = grid.subsampled(background_subsample_size)
        scale = 1.0 / float(background_subsample_size)
        back_pixels = background_grid.for_image(pixels).sample_pixels(
            coordinate_scales=(scale, scale)
        )
    else:
        back_pixels = pixels.copy()
        background_grid = grid
    footprint = morphology.disk(int(element_radius), dtype=np.uint8)
    back_pixels = granularity_grey_erosion(back_pixels, footprint)
    back_pixels = granularity_grey_dilation(back_pixels, footprint)
    if background_subsample_size < 1:
        back_pixels = grid.for_image(back_pixels).sample_grid(background_grid)
    pixels = pixels - back_pixels
    pixels[pixels < 0] = 0
    return pixels, grid


def granularity_grey_dilation(image: np.ndarray, footprint: np.ndarray) -> np.ndarray:
    """Return CP/skimage-equivalent greyscale dilation for granularity footprints."""
    return cv2.dilate(
        np.asarray(image),
        np.asarray(footprint, dtype=np.uint8),
        borderType=cv2.BORDER_REPLICATE,
    )
