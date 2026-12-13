from __future__ import annotations

import dataclasses
import hashlib
import re
import time
from abc import abstractmethod
from collections.abc import Mapping
from dataclasses import dataclass, field
from types import MappingProxyType

import cv2
import numpy as np
from arraypipe.callable.runtime_batch_contracts import RuntimeBatchInvocationRequest
from arraypipe.equivalence.cell_numeric_equivalence import runtime_cell_signature_counters_equivalent
from arraypipe.equivalence.keys import RuntimeMeasurementFeatureKey
from arraypipe.equivalence.measurement_feature_semantics import RuntimeMeasurementIndexedDescriptorEquivalence
from arraypipe.equivalence.policy import RuntimeEquivalencePolicy
from arraypipe.measurements.measurement_row_materialization import ObjectMeasurementColumnarRows
from arraypipe.measurements.runtime_measurements import RuntimeMeasurementIndexedDescriptorDeclaration
from arraypipe.object_labels.object_label_storage import object_label_dense_array
from arraypipe.payload.field_spec import FieldSpec
from arraypipe.payload.runtime_tabular_values import FieldsColumnarRows
from arraypipe.util.numba_runtime import njit
from metaclass_registry.caches import ProcessLocalBoundedCache, SynchronizedBoundedCache

from openhcs.processing.backends.cellprofiler._granularity_native import sample_order_one_grid as _sample_order_one_grid
from openhcs.processing.backends.cellprofiler.colocalization_family.colocalization_models import SliceIndexColumnsMixin
from openhcs.processing.backends.cellprofiler.measurements.granularity_reconstruction import (
    granularity_grey_erosion,
    granularity_reconstruction_series,
    log_profile,
)

GRANULARITY_SPECTRUM_LENGTH = 16


@dataclass(frozen=True, slots=True)
class GranularitySpectrumDescriptor:
    """Nominal identity of one CellProfiler granularity spectrum index."""

    spectrum_index: int

    def __post_init__(self) -> None:
        if self.spectrum_index < 1:
            raise ValueError(
                f"Granularity spectrum index must be positive, got {self.spectrum_index}."
            )


class GranularitySpectrumDescriptorDeclaration(
    RuntimeMeasurementIndexedDescriptorDeclaration,
    RuntimeMeasurementIndexedDescriptorEquivalence,
):
    """Parse and render exact MeasureGranularity spectrum identities."""

    declaration_key = "cellprofiler_granularity_spectrum"
    feature_category = "Granularity"
    _row_field_pattern = re.compile(r"gs([1-9][0-9]*)\Z")
    _feature_name_pattern = re.compile(r"Granularity_([1-9][0-9]*)\Z", re.I)

    @classmethod
    def from_measurement_row_field_name(
        cls,
        field_name: str,
    ) -> GranularitySpectrumDescriptor | None:
        """Return the descriptor declared by one raw producer row field."""
        match = cls._row_field_pattern.fullmatch(str(field_name))
        if match is None:
            return None
        return GranularitySpectrumDescriptor(int(match.group(1)))

    @classmethod
    def from_feature_name(
        cls,
        feature_name: str,
    ) -> GranularitySpectrumDescriptor | None:
        """Parse one unqualified native CellProfiler granularity feature name."""
        match = cls._feature_name_pattern.fullmatch(str(feature_name))
        if match is None:
            return None
        return GranularitySpectrumDescriptor(int(match.group(1)))

    @classmethod
    def measurement_row_field_name(
        cls, descriptor: GranularitySpectrumDescriptor
    ) -> str:
        """Render the producer field for one actual spectrum sample."""
        return f"gs{descriptor.spectrum_index}"

    @classmethod
    def feature_name(cls, descriptor: object) -> str:
        """Render one unqualified native CellProfiler granularity feature name."""
        if not isinstance(descriptor, GranularitySpectrumDescriptor):
            raise TypeError(
                f"{cls.__name__}.feature_name requires GranularitySpectrumDescriptor."
            )
        return f"{cls.feature_category}_{descriptor.spectrum_index}"

    @classmethod
    def source_qualified_feature_name(
        cls,
        descriptor: GranularitySpectrumDescriptor,
        *,
        source_image_name: str,
    ) -> str:
        """Render one exact source-qualified producer feature identity."""
        if not source_image_name:
            raise ValueError("Granularity source image name cannot be empty.")
        return f"{cls.feature_name(descriptor)}_{source_image_name}"

    @classmethod
    def indexed_suffix_token_width(
        cls,
        feature_tokens: tuple[str, ...],
    ) -> int | None:
        """Keep the native index before source identity, not as an export suffix."""
        del feature_tokens
        return None

    @classmethod
    def descriptor_values_equivalent(
        cls,
        descriptor: object,
        key: RuntimeMeasurementFeatureKey,
        left: object,
        right: object,
        policy: RuntimeEquivalencePolicy,
    ) -> bool:
        """Use ordinary numeric equivalence for granularity descriptor values."""
        del cls, descriptor, key
        return runtime_cell_signature_counters_equivalent(left, right, policy)


@dataclass(frozen=True, slots=True, kw_only=True)
class GranularitySpectrumMeasurementRows(SliceIndexColumnsMixin, FieldsColumnarRows):
    """One actual spectrum matrix and its derived measurement columns."""

    gs_values: np.ndarray
    _fields: tuple[FieldSpec, ...] = field(init=False, repr=False, compare=False)

    def __post_init__(self) -> None:
        values = np.asarray(self.gs_values, dtype=np.float64)
        if values.ndim != 2:
            raise ValueError("Granularity values must be a 2-D spectrum matrix.")
        object.__setattr__(self, "gs_values", values)
        identities = self.identity_columns()
        columns = dict(identities)
        for index in range(values.shape[1]):
            descriptor = GranularitySpectrumDescriptor(index + 1)
            name = GranularitySpectrumDescriptorDeclaration.measurement_row_field_name(
                descriptor
            )
            columns[name] = values[:, index]
        object.__setattr__(self, "_columns", MappingProxyType(columns))
        object.__setattr__(
            self,
            "_fields",
            tuple(
                FieldSpec(name, int if name in identities else float)
                for name in columns
            ),
        )
        self.validate_fields()

    @abstractmethod
    def identity_columns(self) -> Mapping[str, np.ndarray]:
        """Declare image or object row identities for this spectrum matrix."""


@dataclass(frozen=True, slots=True)
class ImageGranularityMeasurementRows(GranularitySpectrumMeasurementRows):
    """A single image's measured spectrum, including its exact sample count."""

    def identity_columns(self) -> Mapping[str, np.ndarray]:
        if self.gs_values.shape[0] != 1:
            raise ValueError("Image granularity rows require exactly one spectrum.")
        return {"slice_index": np.asarray((self.slice_index,), dtype=np.int32)}


@dataclass(frozen=True, slots=True)
class ObjectGranularityMeasurementRows(
    GranularitySpectrumMeasurementRows,
    ObjectMeasurementColumnarRows,
):
    """Actual object spectra over the emitted label-id domain."""

    object_ids: np.ndarray

    def identity_columns(self) -> Mapping[str, np.ndarray]:
        object_ids = np.asarray(self.object_ids, dtype=np.int32)
        if object_ids.ndim != 1 or object_ids.size != self.gs_values.shape[0]:
            raise ValueError(
                "Object granularity rows require one spectrum per object ID."
            )
        object.__setattr__(self, "object_ids", object_ids)
        return {
            "slice_index": np.full(
                object_ids.size, int(self.slice_index), dtype=np.int32
            ),
            "object_id": object_ids,
        }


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
        return tuple(max(0, int(np.ceil(value))) for value in self.logical_shape)

    def subsampled(self, factor: float) -> GranularitySamplingGrid:
        return type(self)(tuple(value * float(factor) for value in self.logical_shape))

    def coordinate_scales_from(
        self, source: GranularitySamplingGrid
    ) -> tuple[float, float]:
        return tuple(
            (source_size - 1.0) / (target_size - 1.0) if target_size > 1.0 else 0.0
            for source_size, target_size in zip(
                source.logical_shape, self.logical_shape, strict=True
            )
        )

    def sample_pixels(
        self, image: np.ndarray, *, coordinate_scales: tuple[float, float]
    ) -> np.ndarray:
        """Sample origin-scaled coordinates without materializing coordinate planes."""
        image_array = np.asarray(image)
        if image_array.ndim != 2:
            raise ValueError("Granularity sampling requires a 2-D image.")
        dtype = image_array.dtype.newbyteorder("=")
        output = np.empty(self.array_shape, dtype=dtype)
        if np.iscomplexobj(image_array):
            output.real = self.sample_pixels(
                image_array.real, coordinate_scales=coordinate_scales
            )
            output.imag = self.sample_pixels(
                image_array.imag, coordinate_scales=coordinate_scales
            )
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
        image: np.ndarray,
        source: GranularitySamplingGrid,
        rows: np.ndarray,
        columns: np.ndarray,
    ) -> np.ndarray:
        """Sample supplied physical positions through the same logical grid policy."""
        from scipy import ndimage as ndi

        scales = self.coordinate_scales_from(source)
        coordinates = (
            np.asarray(rows, dtype=np.float64) * scales[0],
            np.asarray(columns, dtype=np.float64) * scales[1],
        )
        return ndi.map_coordinates(image, coordinates, order=1)

    def sample_grid(
        self, image: np.ndarray, source: GranularitySamplingGrid
    ) -> np.ndarray:
        """Sample another logical grid with CP endpoint coordinate scales."""
        return self.sample_pixels(
            image, coordinate_scales=self.coordinate_scales_from(source)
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
class GranularityBatchSettings(SubsampleSizeBackgroundSubsampleSizeMixin):
    """Granularity settings that determine the reusable reconstruction series."""

    @classmethod
    def from_request(
        cls, request: RuntimeBatchInvocationRequest
    ) -> GranularityBatchSettings:
        return cls(**{
            f.name: f.type(request.kwargs[f.name])
            for f in dataclasses.fields(cls)
        })


@dataclass(frozen=True, slots=True)
class GranularityBatchInvocation:
    """One object-granularity request prepared for shared image-series execution."""

    index: int
    request: RuntimeBatchInvocationRequest
    image: np.ndarray
    labels: np.ndarray
    object_range: np.ndarray
    settings: GranularityBatchSettings

    @classmethod
    def from_request(
        cls,
        index: int,
        request: RuntimeBatchInvocationRequest,
    ) -> GranularityBatchInvocation | None:
        if "labels" not in request.kwargs:
            return None
        image = np.asarray(request.image.data)
        labels = object_label_dense_array(request.kwargs["labels"], dtype=np.int32)
        object_range = np.unique(labels[labels > 0]).astype(np.int32, copy=False)
        return cls(
            index=index,
            request=request,
            image=image,
            labels=labels,
            object_range=object_range,
            settings=GranularityBatchSettings.from_request(request),
        )

    def series_key(
        self,
    ) -> tuple[
        str,
        tuple[int, ...],
        bytes,
        GranularityBatchSettings,
    ]:
        dtype, shape, digest = granularity_image_content_key(self.image)
        return (dtype, shape, digest, self.settings)

    def output(self, series: GranularityImageSeries) -> tuple[object, object]:
        if self.object_range.size == 0:
            return (
                self.request.image,
                ObjectGranularityMeasurementRows(
                    object_ids=np.empty(0, dtype=np.int32),
                    gs_values=np.empty(
                        (0, self.settings.spectrum_length), dtype=np.float64
                    ),
                ),
            )
        gs_per_object = object_granularity_values(
            self.image,
            self.labels,
            self.object_range,
            series,
            subsample_size=self.settings.subsample_size,
            spectrum_length=self.settings.spectrum_length,
        )
        return (
            self.request.image,
            ObjectGranularityMeasurementRows(
                object_ids=self.object_range, gs_values=gs_per_object
            ),
        )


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
    from skimage import morphology

    image = np.asarray(image)
    original_grid = GranularitySamplingGrid(tuple(image.shape))
    if subsample_size < 1:
        grid = original_grid.subsampled(subsample_size)
        scale = 1.0 / float(subsample_size)
        pixels = grid.sample_pixels(image, coordinate_scales=(scale, scale))
    else:
        pixels = image.copy()
        grid = original_grid
    if background_subsample_size < 1:
        background_grid = grid.subsampled(background_subsample_size)
        scale = 1.0 / float(background_subsample_size)
        back_pixels = background_grid.sample_pixels(
            pixels, coordinate_scales=(scale, scale)
        )
    else:
        back_pixels = pixels.copy()
        background_grid = grid
    footprint = morphology.disk(int(element_radius), dtype=np.uint8)
    back_pixels = granularity_grey_erosion(back_pixels, footprint)
    back_pixels = granularity_grey_dilation(back_pixels, footprint)
    if background_subsample_size < 1:
        back_pixels = grid.sample_grid(back_pixels, background_grid)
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


@dataclass(frozen=True, slots=True)
class GranularityLabelPixels:
    """Foreground label pixels used to compute object granularity means."""

    grid: GranularitySamplingGrid
    object_ids: np.ndarray
    flat_offsets: np.ndarray
    row_offsets: np.ndarray
    column_offsets: np.ndarray
    object_indexes: np.ndarray
    object_counts: np.ndarray

    @classmethod
    def from_labels(
        cls,
        labels: np.ndarray,
        object_ids: np.ndarray,
    ) -> GranularityLabelPixels:
        label_array = np.asarray(labels, dtype=np.int32)
        object_ids = np.asarray(object_ids, dtype=np.int32)
        grid = GranularitySamplingGrid(tuple(label_array.shape))
        if object_ids.size == 0:
            empty = np.empty(0, dtype=np.int64)
            return cls(grid, object_ids, empty, empty, empty, empty, empty)
        label_to_index = np.full(int(object_ids.max()) + 1, -1, dtype=np.int64)
        label_to_index[object_ids] = np.arange(object_ids.size, dtype=np.int64)
        flat_labels = label_array.ravel()
        candidate_offsets = np.flatnonzero(
            (flat_labels > 0) & (flat_labels <= int(object_ids.max()))
        ).astype(np.int64, copy=False)
        object_indexes = label_to_index[flat_labels[candidate_offsets]]
        present_mask = object_indexes >= 0
        flat_offsets = candidate_offsets[present_mask]
        object_indexes = object_indexes[present_mask].astype(np.int64, copy=False)
        row_offsets = (flat_offsets // label_array.shape[1]).astype(
            np.int64, copy=False
        )
        column_offsets = (flat_offsets % label_array.shape[1]).astype(
            np.int64,
            copy=False,
        )
        object_counts = np.bincount(
            object_indexes,
            minlength=int(object_ids.size),
        ).astype(np.float64, copy=False)
        return cls(
            grid=grid,
            object_ids=object_ids,
            flat_offsets=flat_offsets,
            row_offsets=row_offsets,
            column_offsets=column_offsets,
            object_indexes=object_indexes,
            object_counts=object_counts,
        )

    def means_from_image(self, image: np.ndarray) -> np.ndarray:
        """Return per-object means from an image aligned to the label grid."""
        return _granularity_label_pixel_means(
            np.asarray(image).ravel(),
            self.flat_offsets,
            self.object_indexes,
            self.object_counts,
        )

    def means_from_resampled_image(
        self,
        image: np.ndarray,
        source_grid: GranularitySamplingGrid,
    ) -> np.ndarray:
        """Return per-object means after CP coordinate-grid resampling."""
        sampled_values = self.resampled_values(image, source_grid)
        return _granularity_label_values_means(
            sampled_values,
            self.object_indexes,
            self.object_counts,
        )

    def resampled_values(
        self,
        image: np.ndarray,
        source_grid: GranularitySamplingGrid,
    ) -> np.ndarray:
        return self.grid.sample_positions(
            image, source_grid, self.row_offsets, self.column_offsets
        )


@njit(cache=True)
def _granularity_label_pixel_means(
    image_values: np.ndarray,
    flat_offsets: np.ndarray,
    object_indexes: np.ndarray,
    object_counts: np.ndarray,
) -> np.ndarray:
    sums = np.zeros(object_counts.size, dtype=np.float64)
    for pixel_index in range(flat_offsets.size):
        sums[object_indexes[pixel_index]] += float(
            image_values[flat_offsets[pixel_index]]
        )
    means = np.empty(object_counts.size, dtype=np.float64)
    for object_index in range(object_counts.size):
        if object_counts[object_index] > 0.0:
            means[object_index] = sums[object_index] / object_counts[object_index]
        else:
            means[object_index] = np.nan
    return means


@njit(cache=True)
def _granularity_label_values_means(
    values: np.ndarray,
    object_indexes: np.ndarray,
    object_counts: np.ndarray,
) -> np.ndarray:
    sums = np.zeros(object_counts.size, dtype=np.float64)
    for value_index in range(values.size):
        sums[object_indexes[value_index]] += float(values[value_index])
    means = np.empty(object_counts.size, dtype=np.float64)
    for object_index in range(object_counts.size):
        if object_counts[object_index] > 0.0:
            means[object_index] = sums[object_index] / object_counts[object_index]
        else:
            means[object_index] = np.nan
    return means


def object_granularity_values(
    image: np.ndarray,
    labels: np.ndarray,
    object_range: np.ndarray,
    series: GranularityImageSeries,
    *,
    subsample_size: float,
    spectrum_length: int,
) -> np.ndarray:
    """Return CP granularity spectrum values for each object id."""
    image = np.asarray(image)
    labels = np.asarray(labels)
    if image.ndim != 2 or labels.ndim != 2 or image.shape != labels.shape:
        raise ValueError(
            "MeasureGranularity object measurements require one 2-D image plane "
            "and one same-shaped 2-D object-label plane; got "
            f"image shape {image.shape!r} and labels shape {labels.shape!r}."
        )
    label_pixels = GranularityLabelPixels.from_labels(labels, object_range)
    current_means = label_pixels.means_from_image(image)
    start_means = np.maximum(current_means, np.finfo(float).eps)
    gs_per_object = np.zeros((int(object_range.size), int(spectrum_length)))
    for gs_idx, rec in enumerate(series.reconstructions[: int(spectrum_length)]):
        prev_means = current_means.copy()
        if subsample_size < 1:
            new_means = label_pixels.means_from_resampled_image(
                rec,
                series.grid,
            )
        else:
            new_means = label_pixels.means_from_image(rec)
        gs_values = (prev_means - new_means) * 100 / start_means
        gs_per_object[:, gs_idx] = gs_values
        current_means = new_means
    return gs_per_object
