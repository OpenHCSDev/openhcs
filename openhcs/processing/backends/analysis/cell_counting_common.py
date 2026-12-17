"""Shared model types for cell-counting analysis backends."""

from __future__ import annotations
from typing import Generic, TypeVar

from collections.abc import Mapping, Sequence
from typing import Protocol, cast
import numpy.typing as npt


class _XpNamespace(Protocol):
    uint8: npt.DTypeLike
    uint16: npt.DTypeLike
    int32: npt.DTypeLike
    float32: npt.DTypeLike
    float64: npt.DTypeLike
    ogrid: object
    def ones(self, *args: object, **kwargs: object) -> np.ndarray: ...
    def zeros(self, *args: object, **kwargs: object) -> np.ndarray: ...
    def zeros_like(self, *args: object, **kwargs: object) -> np.ndarray: ...
    def asarray(self, *args: object, **kwargs: object) -> np.ndarray: ...
    def stack(self, *args: object, **kwargs: object) -> np.ndarray: ...
    def clip(self, *args: object, **kwargs: object) -> np.ndarray: ...

import dataclasses
import logging
import math
from abc import ABC, abstractmethod
from dataclasses import dataclass
from enum import Enum
from typing import Callable, ClassVar, Self

import numpy as np
from arraypipe.materialization.contracts import MaterializationSpec
from arraypipe.materialization.options import CsvOptions, JsonOptions
from arraypipe.pipeline.function_contracts import artifact_outputs



MULTI_CHANNEL_ARTIFACT_OUTPUT = (
    "multi_channel_counts",
    MaterializationSpec(
        JsonOptions(filename_suffix=".json", wrap_list=True),
        CsvOptions(filename_suffix="_details.csv"),
        primary=0,
    ),
)


class DetectionMethod(Enum):
    """Cell detection methods available."""

    _detector: Callable[..., CellCountResult]

    BLOB_LOG = (
        "blob_log",
        lambda backend, image, idx, params: backend.detect_blob_log(image, idx, params),
    )
    BLOB_DOG = (
        "blob_dog",
        lambda backend, image, idx, params: backend.detect_blob_dog(image, idx, params),
    )
    BLOB_DOH = (
        "blob_doh",
        lambda backend, image, idx, params: backend.detect_blob_doh(image, idx, params),
    )
    WATERSHED = (
        "watershed",
        lambda backend, image, idx, params: backend.detect_watershed(image, idx, params),
    )
    THRESHOLD = (
        "threshold",
        lambda backend, image, idx, params: backend.detect_threshold(image, idx, params),
    )

    def __new__(
        cls,
        value: str,
        detector: Callable[..., CellCountResult],
    ) -> DetectionMethod:
        member = object.__new__(cls)
        member._value_ = value
        member._detector = detector
        return member

    def detect(
        self,
        backend: CellCountingBackend,
        image: np.ndarray,
        slice_idx: int,
        params: CellDetectionParams,
    ) -> CellCountResult:
        return self._detector(backend, image, slice_idx, params)




@dataclass(frozen=True, slots=True)
class CellDetectionParams:
    """Typed single-channel cell detection parameters shared across backends."""

    detection_method: str
    min_sigma: float
    max_sigma: float
    num_sigma: int
    threshold: float
    overlap: float
    watershed_footprint_size: int
    watershed_min_distance: int | None
    watershed_threshold_method: str
    gaussian_sigma: float
    median_disk_size: int
    min_cell_area: int
    max_cell_area: int
    remove_border_cells: bool

    def as_mapping(self) -> dict[str, object]:
        return dataclasses.asdict(self)

    @classmethod
    def from_options(
        cls,
        *,
        detection_method: DetectionMethod,
        min_sigma: float,
        max_sigma: float,
        num_sigma: int,
        threshold: float,
        overlap: float,
        watershed_footprint_size: int,
        watershed_min_distance: int | None,
        watershed_threshold_method: ThresholdMethod,
        gaussian_sigma: float,
        median_disk_size: int,
        min_cell_area: int,
        max_cell_area: int,
        remove_border_cells: bool,
        **extra: object,
    ) -> Self:
        """Build typed detection parameters from backend enum options."""
        return cls(
            detection_method=detection_method.value,
            min_sigma=min_sigma,
            max_sigma=max_sigma,
            num_sigma=num_sigma,
            threshold=threshold,
            overlap=overlap,
            watershed_footprint_size=watershed_footprint_size,
            watershed_min_distance=watershed_min_distance,
            watershed_threshold_method=watershed_threshold_method.value,
            gaussian_sigma=gaussian_sigma,
            median_disk_size=median_disk_size,
            min_cell_area=min_cell_area,
            max_cell_area=max_cell_area,
            remove_border_cells=remove_border_cells,
            **extra,
        )


@dataclass(frozen=True, slots=True)
class CpuCellDetectionParams(CellDetectionParams):
    """Typed CPU single-channel cell detection parameters with eccentricity control."""

    watershed_max_eccentricity: float = 0.95


_OVERLAP_DISTANCE_THRESHOLD = 2.0
_INTENSITY_PAIRING_DISTANCE_THRESHOLD = 5.0


@dataclass(frozen=True, kw_only=True)
class SliceCellCountFields:
    """Shared slice index and detected cell count."""

    slice_index: int
    cell_count: int


@dataclass(frozen=True, kw_only=True)
class CellCountMeasurementFields(SliceCellCountFields):
    """Shared measurement fields for cell counting results and serializable rows."""

    method: str
    cell_positions: list[tuple[float, float]]
    cell_areas: list[float]
    cell_intensities: list[float]
    detection_confidence: list[float]
    parameters_used: dict[str, object]


@dataclass(frozen=True, kw_only=True)
class CellCountResult(CellCountMeasurementFields):
    """Results for single-channel cell counting."""

    binary_mask: np.ndarray | None = None

    @classmethod
    def from_measurements(
        cls,
        slice_index: int,
        method: str,
        positions: list[tuple[float, float]],
        areas: list[float],
        intensities: list[float],
        confidences: list[float],
        parameters: dict[str, object],
        binary_mask: np.ndarray | None = None,
    ) -> CellCountResult:
        """Build a count result from parallel detection measurement vectors."""
        return cls(
            slice_index=slice_index,
            method=method,
            cell_count=len(positions),
            cell_positions=positions,
            cell_areas=areas,
            cell_intensities=intensities,
            detection_confidence=confidences,
            parameters_used=parameters,
            binary_mask=binary_mask,
        )

    def colocalization_empty_result(
        self,
        other: CellCountResult,
        method: ColocalizationMethod,
    ) -> MultiChannelResult:
        return MultiChannelResult.from_channels(
            self,
            other,
            colocalization_method=method,
            colocalization_metrics={},
            overlap_positions=[],
        )

    def colocalization_distance_based(
        self,
        other: CellCountResult,
        max_distance: float,
    ) -> MultiChannelResult:
        if not (self.cell_positions and other.cell_positions):
            return self.colocalization_empty_result(
                other, ColocalizationMethod.DISTANCE_BASED
            )

        colocalized_pairs = _nearest_colocalization_pairs(
            self.cell_positions,
            other.cell_positions,
            max_distance,
        )
        pair_distances = [
            _point_distance(
                self.cell_positions[first_index],
                other.cell_positions[second_index],
            )
            for first_index, second_index in colocalized_pairs
        ]
        colocalization_metrics: dict[str, object] = {
            "average_colocalization_distance": (
                sum(pair_distances) / len(pair_distances) if pair_distances else 0.0
            ),
            "max_colocalization_distance": max(pair_distances) if pair_distances else 0.0,
            "distance_threshold_used": max_distance,
        }
        return MultiChannelResult.from_channels(
            self,
            other,
            colocalization_method=ColocalizationMethod.DISTANCE_BASED,
            colocalization_metrics=colocalization_metrics,
            overlap_positions=[
                _average_position(
                    self.cell_positions[first_index],
                    other.cell_positions[second_index],
                )
                for first_index, second_index in colocalized_pairs
            ],
        )

    def colocalization_overlap_based(
        self,
        other: CellCountResult,
        min_overlap_area: float,
    ) -> MultiChannelResult:
        result = self.colocalization_distance_based(other, _OVERLAP_DISTANCE_THRESHOLD)
        result.colocalization_method = ColocalizationMethod.OVERLAP_AREA
        result.colocalization_metrics["min_overlap_threshold"] = min_overlap_area
        result.colocalization_metrics["note"] = "Approximated using distance-based method"
        return result

    def colocalization_intensity_based(
        self,
        other: CellCountResult,
        intensity_threshold: float,
    ) -> MultiChannelResult:
        if not (self.cell_positions and other.cell_positions):
            return self.colocalization_empty_result(
                other, ColocalizationMethod.INTENSITY_CORRELATION
            )

        overlap_positions: list[tuple[float, float]] = []
        for first_index, first_position in enumerate(self.cell_positions):
            for second_index, second_position in enumerate(other.cell_positions):
                if (
                    _point_distance(first_position, second_position)
                    > _INTENSITY_PAIRING_DISTANCE_THRESHOLD
                ):
                    continue
                if (
                    self.cell_intensities[first_index] >= intensity_threshold
                    and other.cell_intensities[second_index] >= intensity_threshold
                ):
                    overlap_positions.append(
                        _average_position(first_position, second_position)
                    )
                    break

        return MultiChannelResult.from_channels(
            self,
            other,
            colocalization_method=ColocalizationMethod.INTENSITY_CORRELATION,
            colocalization_metrics={
                "intensity_threshold_used": intensity_threshold,
                "correlation_method": "threshold_based",
            },
            overlap_positions=overlap_positions,
        )

    def colocalization_manders(
        self,
        other: CellCountResult,
        intensity_threshold: float,
    ) -> MultiChannelResult:
        if not (self.cell_positions and other.cell_positions):
            return self.colocalization_empty_result(
                other, ColocalizationMethod.MANDERS_COEFFICIENTS
            )

        result = self.colocalization_intensity_based(other, intensity_threshold)
        total_intensity_1 = sum(self.cell_intensities)
        total_intensity_2 = sum(other.cell_intensities)
        coloc_intensity_1 = (
            self.cell_intensities[0]
            if self.cell_intensities and other.cell_positions
            else 0.0
        )
        result.colocalization_method = ColocalizationMethod.MANDERS_COEFFICIENTS
        result.colocalization_metrics.update(
            {
                "manders_m1": (
                    coloc_intensity_1 / total_intensity_1 if total_intensity_1 > 0 else 0
                ),
                "manders_m2": (
                    coloc_intensity_1 / total_intensity_2 if total_intensity_2 > 0 else 0
                ),
                "note": "Simplified cell-based Manders calculation",
            }
        )
        return result


def _point_distance(
    first_position: tuple[float, float],
    second_position: tuple[float, float],
) -> float:
    return math.sqrt(
        (first_position[0] - second_position[0]) ** 2
        + (first_position[1] - second_position[1]) ** 2
    )


def _average_position(
    first_position: tuple[float, float],
    second_position: tuple[float, float],
) -> tuple[float, float]:
    return (
        (first_position[0] + second_position[0]) / 2,
        (first_position[1] + second_position[1]) / 2,
    )


def _nearest_colocalization_pairs(
    positions_1: list[tuple[float, float]],
    positions_2: list[tuple[float, float]],
    max_distance: float,
) -> list[tuple[int, int]]:
    pairs: list[tuple[int, int]] = []
    used_second_indices: set[int] = set()
    for first_index, first_position in enumerate(positions_1):
        candidate_distances = [
            _point_distance(first_position, second_position)
            for second_position in positions_2
        ]
        second_index = min(
            range(len(candidate_distances)),
            key=candidate_distances.__getitem__,
        )
        if (
            candidate_distances[second_index] <= max_distance
            and second_index not in used_second_indices
        ):
            pairs.append((first_index, second_index))
            used_second_indices.add(second_index)
    return pairs


class ColocalizationMethod(Enum):
    """Methods for multi-channel colocalization analysis."""

    OVERLAP_AREA = (
        "overlap_area",
        lambda c1, c2, _max_dist, min_overlap, _thr: c1.colocalization_overlap_based(
            c2, min_overlap
        ),
    )
    DISTANCE_BASED = (
        "distance_based",
        lambda c1, c2, max_dist, _min_overlap, _thr: c1.colocalization_distance_based(
            c2, max_dist
        ),
    )
    INTENSITY_CORRELATION = (
        "intensity_correlation",
        lambda c1, c2, _max_dist, _min_overlap, thr: c1.colocalization_intensity_based(
            c2, thr
        ),
    )
    MANDERS_COEFFICIENTS = (
        "manders_coefficients",
        lambda c1, c2, _max_dist, _min_overlap, thr: c1.colocalization_manders(
            c2, thr
        ),
    )

    def __new__(
        cls,
        value: str,
        analyzer: Callable[..., MultiChannelResult],
    ) -> ColocalizationMethod:
        member = object.__new__(cls)
        member._value_ = value
        member._analyzer = analyzer
        return member

    def analyze(
        self,
        chan_1_result: CellCountResult,
        chan_2_result: CellCountResult,
        max_distance: float,
        min_overlap_area: float,
        intensity_threshold: float,
    ) -> MultiChannelResult:
        return self._analyzer(
            chan_1_result,
            chan_2_result,
            max_distance,
            min_overlap_area,
            intensity_threshold,
        )


def create_colocalization_map(
    chan_1_img,
    chan_2_img,
    coloc_result: MultiChannelResult,
    *,
    xp=np,
):
    """Create colocalization visualization map using the caller's array module."""
    del chan_2_img
    coloc_map = xp.zeros_like(chan_1_img)
    for x, y in coloc_result.overlap_positions:
        rr, cc = xp.ogrid[: chan_1_img.shape[0], : chan_1_img.shape[1]]
        mask = (
            ((rr - y) ** 2 + (cc - x) ** 2 <= 25)
            & (rr >= 0)
            & (rr < chan_1_img.shape[0])
            & (cc >= 0)
            & (cc < chan_1_img.shape[1])
        )
        coloc_map[mask] = chan_1_img.max()
    return coloc_map


class ThresholdMethod(Enum):
    """Automatic thresholding methods for watershed segmentation."""

    _resolver: Callable[..., np.ndarray]

    OTSU = ("otsu", lambda backend, image, _raw: backend.threshold_otsu(image))
    LI = ("li", lambda backend, image, _raw: backend.threshold_li(image))
    MANUAL = ("manual", lambda _backend, _image, raw: float(raw))

    def __new__(
        cls,
        value: str,
        *extra: Callable[..., np.ndarray],
    ) -> ThresholdMethod:
        member = object.__new__(cls)
        member._value_ = value
        (member._resolver,) = extra
        return member

    @classmethod
    def resolve_threshold(
        cls,
        backend: SkimageLikeCellCountingBackend,
        image: np.ndarray,
        raw_method: str,
    ) -> np.ndarray:
        """Return the threshold value for one watershed method or numeric string."""
        try:
            member = cls(raw_method)
        except ValueError:
            member = cls.MANUAL
        return member._resolver(backend, image, raw_method)


@dataclass
class MultiChannelResult:
    """Results for multi-channel cell counting and colocalization."""

    slice_index: int
    chan_1_results: CellCountResult
    chan_2_results: CellCountResult
    colocalization_method: ColocalizationMethod
    colocalized_count: int
    colocalization_percentage: float
    chan_1_only_count: int
    chan_2_only_count: int
    colocalization_metrics: dict[str, object]
    overlap_positions: list[tuple[float, float]]

    @classmethod
    def from_channels(
        cls,
        chan_1_result: CellCountResult,
        chan_2_result: CellCountResult,
        *,
        colocalization_method: ColocalizationMethod,
        colocalization_metrics: dict[str, object],
        overlap_positions: list[tuple[float, float]],
    ) -> MultiChannelResult:
        """Build a multi-channel result deriving overlap counts and percentage."""
        colocalized_count = len(overlap_positions)
        total_cells = chan_1_result.cell_count + chan_2_result.cell_count
        colocalization_percentage = (
            2 * colocalized_count / total_cells * 100 if total_cells > 0 else 0.0
        )
        return cls(
            slice_index=chan_1_result.slice_index,
            chan_1_results=chan_1_result,
            chan_2_results=chan_2_result,
            colocalization_method=colocalization_method,
            colocalized_count=colocalized_count,
            colocalization_percentage=colocalization_percentage,
            chan_1_only_count=chan_1_result.cell_count - colocalized_count,
            chan_2_only_count=chan_2_result.cell_count - colocalized_count,
            colocalization_metrics=colocalization_metrics,
            overlap_positions=overlap_positions,
        )


def filter_detections_by_area(
    positions: list[tuple[float, float]],
    areas: list[float],
    intensities: list[float],
    confidences: list[float],
    *,
    min_area: float,
    max_area: float,
) -> tuple[list[tuple[float, float]], list[float], list[float], list[float]]:
    """Filter parallel per-object detection vectors by cell area bounds."""
    filtered_positions: list[tuple[float, float]] = []
    filtered_areas: list[float] = []
    filtered_intensities: list[float] = []
    filtered_confidences: list[float] = []
    for position, area, intensity, confidence in zip(
        positions, areas, intensities, confidences
    ):
        if min_area <= area <= max_area:
            filtered_positions.append(position)
            filtered_areas.append(area)
            filtered_intensities.append(intensity)
            filtered_confidences.append(confidence)
    return filtered_positions, filtered_areas, filtered_intensities, filtered_confidences


def finalize_blob_detections(
    image: np.ndarray,
    blobs: np.ndarray,
    slice_idx: int,
    method: DetectionMethod,
    params: CellDetectionParams,
) -> CellCountResult:
    """Convert raw `(y, x, sigma)` blob detections into an area-filtered `CellCountResult`."""
    positions: list[tuple[float, float]] = []
    areas: list[float] = []
    intensities: list[float] = []
    confidences: list[float] = []

    sqrt2 = math.sqrt(2.0)
    for blob in blobs:
        y, x, sigma = blob
        positions.append((float(x), float(y)))
        radius = float(sigma) * sqrt2
        areas.append(float(math.pi * radius**2))
        intensities.append(float(image[int(y), int(x)]))
        confidences.append(float(sigma / params.max_sigma))

    filtered_data = filter_detections_by_area(
        positions,
        areas,
        intensities,
        confidences,
        min_area=params.min_cell_area,
        max_area=params.max_cell_area,
    )

    return CellCountResult.from_measurements(
        slice_idx, method.value, *filtered_data, params.as_mapping()
    )


def run_single_channel_slices(
    image_stack: np.ndarray,
    *,
    detection_method: DetectionMethod,
    parameters: CellDetectionParams,
    prepare_slice: Callable[[np.ndarray], np.ndarray],
    detect_slice: Callable[..., CellCountResult],
    build_mask: Callable[[np.ndarray, CellCountResult], np.ndarray] | None = None,
) -> tuple[list[np.ndarray], list[CellCountResult], list[np.ndarray]]:
    """Run single-channel cell detection across all slices of a 3D `(Z, Y, X)` stack."""
    if image_stack.ndim != 3:
        raise ValueError(f"Expected 3D image stack, got {image_stack.ndim}D")

    logging.info(
        f"Processing {image_stack.shape[0]} slices with {detection_method.value} method"
    )
    processed_slices: list[np.ndarray] = []
    results: list[CellCountResult] = []
    segmentation_masks: list[np.ndarray] = []

    for z_idx in range(image_stack.shape[0]):
        slice_img = prepare_slice(image_stack[z_idx])
        processed_slices.append(slice_img)
        result = detect_slice(slice_img, z_idx, detection_method, parameters)
        results.append(result)
        if build_mask is not None:
            segmentation_masks.append(build_mask(slice_img, result))

    return processed_slices, results, segmentation_masks


def run_multi_channel_colocalization(
    image_stack: np.ndarray,
    chan_1: int,
    chan_2: int,
    *,
    chan_1_method: DetectionMethod,
    chan_1_params: CellDetectionParams,
    chan_1_prepare: Callable[[np.ndarray], np.ndarray],
    chan_2_method: DetectionMethod,
    chan_2_params: CellDetectionParams,
    chan_2_prepare: Callable[[np.ndarray], np.ndarray],
    detect_slice: Callable[..., CellCountResult],
    colocalization_method: ColocalizationMethod,
    max_distance: float,
    min_overlap_area: float,
    intensity_threshold: float,
    return_colocalization_map: bool,
    stack_fn: Callable[[list[np.ndarray]], np.ndarray],
    xp=np,
) -> tuple[np.ndarray, list[MultiChannelResult]]:
    """Run two-channel cell detection and colocalization analysis on a 3D stack."""
    if image_stack.ndim != 3:
        raise ValueError(f"Expected 3D image stack, got {image_stack.ndim}D")
    if chan_1 >= image_stack.shape[0] or chan_2 >= image_stack.shape[0]:
        raise ValueError(
            f"Channel indices {chan_1}, {chan_2} exceed stack size {image_stack.shape[0]}"
        )
    if chan_1 == chan_2:
        raise ValueError("Channel 1 and Channel 2 must be different")

    channel_results = [
        detect_slice(prepare(image_stack[channel_idx]), 0, method, params)
        for channel_idx, method, params, prepare in (
            (chan_1, chan_1_method, chan_1_params, chan_1_prepare),
            (chan_2, chan_2_method, chan_2_params, chan_2_prepare),
        )
    ]

    coloc_result = colocalization_method.analyze(
        channel_results[0],
        channel_results[1],
        max_distance,
        min_overlap_area,
        intensity_threshold,
    )
    output_stack = image_stack.copy()
    if return_colocalization_map:
        coloc_map = create_colocalization_map(
            image_stack[chan_1], image_stack[chan_2], coloc_result, xp=xp
        )
        output_stack = stack_fn([image_stack[chan_1], image_stack[chan_2], coloc_map])

    return output_stack, [coloc_result]


def build_region_detections(
    region_rows,
    *,
    image_max: float,
    params: CellDetectionParams,
    use_intensity_confidence: bool,
) -> tuple[
    list[tuple[float, float]],
    list[float],
    list[float],
    list[float],
    list[np.ndarray],
]:
    """Filter (label, y, x, area, mean_intensity) tuples by cell area bounds."""
    positions: list[tuple[float, float]] = []
    areas: list[float] = []
    intensities: list[float] = []
    confidences: list[float] = []
    valid_labels: list[np.ndarray] = []
    for lbl, y_val, x_val, area, mean_int in region_rows:
        if params.min_cell_area <= area <= params.max_cell_area:
            mean_intensity = float(mean_int)
            positions.append((float(x_val), float(y_val)))
            areas.append(float(area))
            intensities.append(mean_intensity)
            confidences.append(
                float(mean_intensity / image_max)
                if use_intensity_confidence
                else min(1.0, float(area) / params.max_cell_area)
            )
            valid_labels.append(lbl)
    return positions, areas, intensities, confidences, valid_labels


def draw_circular_cell_markers(
    canvas,
    positions: list[tuple[float, float]],
    max_sigma: float,
    cell_areas: list[float] | None,
    *,
    xp,
    label_value: Callable[[int], int | np.ndarray],
):
    """Paint circular cell markers onto ``canvas`` using NumPy or CuPy ``xp``."""
    rr, cc = xp.ogrid[: canvas.shape[0], : canvas.shape[1]]
    for idx, (x, y) in enumerate(positions):
        radius = (
            xp.sqrt(cell_areas[idx] / xp.pi)
            if cell_areas and idx < len(cell_areas)
            else max_sigma * 2
        )
        canvas[(rr - y) ** 2 + (cc - x) ** 2 <= radius**2] = label_value(idx)
    return canvas


_CellParamsT = TypeVar('_CellParamsT', bound=CellDetectionParams)


class CellCountingBackend(ABC, Generic[_CellParamsT]):
    """Shared execution and public-callable builder for cell counting backends."""

    params_type: ClassVar[type[CellDetectionParams]] = CellDetectionParams
    xp: ClassVar[_XpNamespace] = cast(_XpNamespace, np)

    @classmethod
    def stack_arrays(cls, arrays: list[np.ndarray]) -> np.ndarray:
        return cls.xp.stack(arrays, axis=0)

    def extra_multi_channel_options(self) -> dict[str, object]:
        return {}

    def normalize_slice(self, slice_img: np.ndarray) -> np.ndarray:
        return slice_img.astype(self.xp.float64)

    def prepare_slice_fn(
        self,
        *,
        enable_preprocessing: bool,
        gaussian_sigma: float,
        median_disk_size: int,
    ) -> Callable[[np.ndarray], np.ndarray]:
        if enable_preprocessing:
            return lambda s: self.preprocess_image(
                self.normalize_slice(s), gaussian_sigma, median_disk_size
            )
        return self.normalize_slice

    def detect_slice(
        self,
        image: np.ndarray,
        slice_idx: int,
        method: DetectionMethod,
        params: _CellParamsT,
    ) -> CellCountResult:
        return method.detect(self, image, slice_idx, params)

    @abstractmethod
    def preprocess_image(
        self, image: np.ndarray, gaussian_sigma: float, median_disk_size: int
    ) -> np.ndarray: ...

    @abstractmethod
    def detect_blob_log(
        self, image: np.ndarray, slice_idx: int, params: _CellParamsT
    ) -> CellCountResult: ...

    @abstractmethod
    def detect_blob_dog(
        self, image: np.ndarray, slice_idx: int, params: _CellParamsT
    ) -> CellCountResult: ...

    @abstractmethod
    def detect_blob_doh(
        self, image: np.ndarray, slice_idx: int, params: _CellParamsT
    ) -> CellCountResult: ...

    @abstractmethod
    def detect_watershed(
        self, image: np.ndarray, slice_idx: int, params: _CellParamsT
    ) -> CellCountResult: ...

    @abstractmethod
    def detect_threshold(
        self, image: np.ndarray, slice_idx: int, params: _CellParamsT
    ) -> CellCountResult: ...

    @abstractmethod
    def create_segmentation_visualization(
        self,
        image: np.ndarray,
        positions: list[tuple[float, float]],
        max_sigma: float,
        cell_areas: list[float] | None = None,
        binary_mask: np.ndarray | None = None,
    ) -> np.ndarray: ...

    def build_optional_mask_single_channel_counter(
        self,
        *,
        module_name: str,
    ) -> Callable[..., tuple[np.ndarray, list[CellCountResult], list[np.ndarray]]]:
        """Build the GPU single-channel counter with optional segmentation masks."""
        backend = self

        def count_cells_single_channel(
            image_stack: np.ndarray,
            detection_method: DetectionMethod = DetectionMethod.BLOB_LOG,
            min_sigma: float = 1.0,
            max_sigma: float = 10.0,
            num_sigma: int = 10,
            threshold: float = 0.1,
            overlap: float = 0.5,
            watershed_footprint_size: int = 3,
            watershed_min_distance: int = 5,
            watershed_threshold_method: ThresholdMethod = ThresholdMethod.OTSU,
            enable_preprocessing: bool = True,
            gaussian_sigma: float = 1.0,
            median_disk_size: int = 1,
            min_cell_area: int = 10,
            max_cell_area: int = 1000,
            remove_border_cells: bool = True,
            return_segmentation_mask: bool = False,
        ) -> tuple[np.ndarray, list[CellCountResult], list[np.ndarray]]:
            """Count cells in single-channel image stack using various detection methods."""
            parameters = backend.params_type.from_options(
                detection_method=detection_method,
                min_sigma=min_sigma,
                max_sigma=max_sigma,
                num_sigma=num_sigma,
                threshold=threshold,
                overlap=overlap,
                watershed_footprint_size=watershed_footprint_size,
                watershed_min_distance=watershed_min_distance,
                watershed_threshold_method=watershed_threshold_method,
                gaussian_sigma=gaussian_sigma,
                median_disk_size=median_disk_size,
                min_cell_area=min_cell_area,
                max_cell_area=max_cell_area,
                remove_border_cells=remove_border_cells,
            )
            _, results, segmentation_masks = run_single_channel_slices(
                image_stack,
                detection_method=detection_method,
                parameters=parameters,
                prepare_slice=backend.prepare_slice_fn(
                    enable_preprocessing=enable_preprocessing,
                    gaussian_sigma=gaussian_sigma,
                    median_disk_size=median_disk_size,
                ),
                detect_slice=backend.detect_slice,
                build_mask=(
                    (
                        lambda slice_img, result: backend.create_segmentation_visualization(
                            slice_img,
                            result.cell_positions,
                            max_sigma,
                            result.cell_areas,
                            result.binary_mask,
                        )
                    )
                    if return_segmentation_mask
                    else None
                ),
            )
            return image_stack, results, segmentation_masks

        count_cells_single_channel.__module__ = module_name
        count_cells_single_channel.__qualname__ = "count_cells_single_channel"
        return count_cells_single_channel

    def build_multi_channel_counter(
        self,
        *,
        module_name: str,
        memory_decorator: Callable[..., Callable[..., tuple[np.ndarray, list[MultiChannelResult]]]],
    ) -> Callable[..., tuple[np.ndarray, list[MultiChannelResult]]]:
        """Build the decorated multi-channel cell counter and colocalization entry point."""
        backend = self

        def count_cells_multi_channel(
            image_stack: np.ndarray,
            chan_1: int,
            chan_2: int,
            chan_1_method: DetectionMethod = DetectionMethod.BLOB_LOG,
            chan_1_min_sigma: float = 1.0,
            chan_1_max_sigma: float = 10.0,
            chan_1_num_sigma: int = 10,
            chan_1_threshold: float = 0.1,
            chan_1_overlap: float = 0.5,
            chan_1_watershed_footprint_size: int = 3,
            chan_1_watershed_min_distance: int = 5,
            chan_1_watershed_threshold_method: ThresholdMethod = ThresholdMethod.OTSU,
            chan_1_enable_preprocessing: bool = True,
            chan_1_gaussian_sigma: float = 1.0,
            chan_1_median_disk_size: int = 1,
            chan_1_min_area: int = 10,
            chan_1_max_area: int = 1000,
            chan_1_remove_border_cells: bool = True,
            chan_2_method: DetectionMethod = DetectionMethod.BLOB_LOG,
            chan_2_min_sigma: float = 1.0,
            chan_2_max_sigma: float = 10.0,
            chan_2_num_sigma: int = 10,
            chan_2_threshold: float = 0.1,
            chan_2_overlap: float = 0.5,
            chan_2_watershed_footprint_size: int = 3,
            chan_2_watershed_min_distance: int = 5,
            chan_2_watershed_threshold_method: ThresholdMethod = ThresholdMethod.OTSU,
            chan_2_enable_preprocessing: bool = True,
            chan_2_gaussian_sigma: float = 1.0,
            chan_2_median_disk_size: int = 1,
            chan_2_min_area: int = 10,
            chan_2_max_area: int = 1000,
            chan_2_remove_border_cells: bool = True,
            colocalization_method: ColocalizationMethod = ColocalizationMethod.DISTANCE_BASED,
            max_distance: float = 5.0,
            min_overlap_area: float = 0.3,
            intensity_threshold: float = 0.5,
            return_colocalization_map: bool = False,
        ) -> tuple[np.ndarray, list[MultiChannelResult]]:
            """Count cells in multi-channel image stack with colocalization analysis."""
            extra = backend.extra_multi_channel_options()
            chan_1_params = backend.params_type.from_options(
                detection_method=chan_1_method,
                min_sigma=chan_1_min_sigma,
                max_sigma=chan_1_max_sigma,
                num_sigma=chan_1_num_sigma,
                threshold=chan_1_threshold,
                overlap=chan_1_overlap,
                watershed_footprint_size=chan_1_watershed_footprint_size,
                watershed_min_distance=chan_1_watershed_min_distance,
                watershed_threshold_method=chan_1_watershed_threshold_method,
                gaussian_sigma=chan_1_gaussian_sigma,
                median_disk_size=chan_1_median_disk_size,
                min_cell_area=chan_1_min_area,
                max_cell_area=chan_1_max_area,
                remove_border_cells=chan_1_remove_border_cells,
                **extra,
            )
            chan_2_params = backend.params_type.from_options(
                detection_method=chan_2_method,
                min_sigma=chan_2_min_sigma,
                max_sigma=chan_2_max_sigma,
                num_sigma=chan_2_num_sigma,
                threshold=chan_2_threshold,
                overlap=chan_2_overlap,
                watershed_footprint_size=chan_2_watershed_footprint_size,
                watershed_min_distance=chan_2_watershed_min_distance,
                watershed_threshold_method=chan_2_watershed_threshold_method,
                gaussian_sigma=chan_2_gaussian_sigma,
                median_disk_size=chan_2_median_disk_size,
                min_cell_area=chan_2_min_area,
                max_cell_area=chan_2_max_area,
                remove_border_cells=chan_2_remove_border_cells,
                **extra,
            )
            return run_multi_channel_colocalization(
                image_stack,
                chan_1,
                chan_2,
                chan_1_method=chan_1_method,
                chan_1_params=chan_1_params,
                chan_1_prepare=backend.prepare_slice_fn(
                    enable_preprocessing=chan_1_enable_preprocessing,
                    gaussian_sigma=chan_1_gaussian_sigma,
                    median_disk_size=chan_1_median_disk_size,
                ),
                chan_2_method=chan_2_method,
                chan_2_params=chan_2_params,
                chan_2_prepare=backend.prepare_slice_fn(
                    enable_preprocessing=chan_2_enable_preprocessing,
                    gaussian_sigma=chan_2_gaussian_sigma,
                    median_disk_size=chan_2_median_disk_size,
                ),
                detect_slice=backend.detect_slice,
                colocalization_method=colocalization_method,
                max_distance=max_distance,
                min_overlap_area=min_overlap_area,
                intensity_threshold=intensity_threshold,
                return_colocalization_map=return_colocalization_map,
                stack_fn=backend.stack_arrays,
                xp=backend.xp,
            )

        count_cells_multi_channel.__module__ = module_name
        count_cells_multi_channel.__qualname__ = "count_cells_multi_channel"
        return memory_decorator(
            artifact_outputs(MULTI_CHANNEL_ARTIFACT_OUTPUT)(count_cells_multi_channel)
        )


class SkimageLikeCellCountingBackend(CellCountingBackend[_CellParamsT], Generic[_CellParamsT]):
    """Shared scikit-image / CuCIM blob, threshold, mask-cleaning, and filter ops."""

    blob_log: ClassVar[Callable[..., np.ndarray]]
    blob_dog: ClassVar[Callable[..., np.ndarray]]
    blob_doh: ClassVar[Callable[..., np.ndarray]]
    gaussian: ClassVar[Callable[..., np.ndarray]]
    median: ClassVar[Callable[..., np.ndarray]]
    disk: ClassVar[Callable[..., np.ndarray]]
    remove_small_objects: ClassVar[Callable[..., np.ndarray]]
    clear_border: ClassVar[Callable[..., np.ndarray]]
    label: ClassVar[Callable[..., np.ndarray]]
    threshold_otsu: ClassVar[Callable[[np.ndarray], float]]
    threshold_li: ClassVar[Callable[[np.ndarray], float]]
    distance_transform_edt: ClassVar[Callable[..., np.ndarray]]
    peak_local_max: ClassVar[Callable[..., np.ndarray]]

    def watershed_markers(
        self,
        mask: np.ndarray,
        *,
        min_distance: int | None,
        footprint_size: int,
    ) -> tuple[np.ndarray, np.ndarray]:
        distance = self.distance_transform_edt(mask)
        local_maxima = self.peak_local_max(
            distance,
            min_distance=min_distance,
            footprint=self.xp.ones((footprint_size, footprint_size)),
        )
        local_maxima_mask = self.xp.zeros_like(distance, dtype=bool)
        if len(local_maxima) > 0:
            local_maxima_mask[local_maxima[:, 0], local_maxima[:, 1]] = True
        return distance, self.label(local_maxima_mask.astype(self.xp.uint8))

    @abstractmethod
    def finalize_region_detections(
        self,
        labels: np.ndarray,
        image: np.ndarray,
        slice_idx: int,
        method: DetectionMethod,
        params: _CellParamsT,
        *,
        use_intensity_confidence: bool,
    ) -> CellCountResult: ...

    def _log_preprocess(self, message: str) -> None:
        del message

    def preprocess_image(
        self, image: np.ndarray, gaussian_sigma: float, median_disk_size: int
    ) -> np.ndarray:
        if gaussian_sigma > 0:
            self._log_preprocess(f"Applying Gaussian blur with sigma={gaussian_sigma}")
            image = self.gaussian(image, sigma=gaussian_sigma, preserve_range=True)
        if median_disk_size > 0:
            self._log_preprocess(
                f"Applying median filter with disk size={median_disk_size}"
            )
            image = self.median(image, self.disk(median_disk_size))
        return image

    def clean_binary_mask(self, binary: np.ndarray, params: _CellParamsT) -> np.ndarray:
        cleaned = self.remove_small_objects(binary, min_size=params.min_cell_area)
        if params.remove_border_cells:
            cleaned = self.clear_border(cleaned)
        return cleaned

    def watershed_binary_mask(self, image: np.ndarray, params: _CellParamsT) -> np.ndarray:
        threshold_val = ThresholdMethod.resolve_threshold(
            self,
            image,
            params.watershed_threshold_method,
        )
        return self.clean_binary_mask(image > threshold_val, params)

    def detect_blob_log(
        self, image: np.ndarray, slice_idx: int, params: _CellParamsT
    ) -> CellCountResult:
        blobs = self.blob_log(
            image,
            min_sigma=params.min_sigma,
            max_sigma=params.max_sigma,
            num_sigma=params.num_sigma,
            threshold=params.threshold,
            overlap=params.overlap,
        )
        return finalize_blob_detections(
            image, blobs, slice_idx, DetectionMethod.BLOB_LOG, params
        )

    def detect_blob_dog(
        self, image: np.ndarray, slice_idx: int, params: _CellParamsT
    ) -> CellCountResult:
        blobs = self.blob_dog(
            image,
            min_sigma=params.min_sigma,
            max_sigma=params.max_sigma,
            threshold=params.threshold,
            overlap=params.overlap,
        )
        return finalize_blob_detections(
            image, blobs, slice_idx, DetectionMethod.BLOB_DOG, params
        )

    def detect_blob_doh(
        self, image: np.ndarray, slice_idx: int, params: _CellParamsT
    ) -> CellCountResult:
        blobs = self.blob_doh(
            image,
            min_sigma=params.min_sigma,
            max_sigma=params.max_sigma,
            num_sigma=params.num_sigma,
            threshold=params.threshold,
            overlap=params.overlap,
        )
        return finalize_blob_detections(
            image, blobs, slice_idx, DetectionMethod.BLOB_DOH, params
        )

    def detect_threshold(
        self, image: np.ndarray, slice_idx: int, params: _CellParamsT
    ) -> CellCountResult:
        binary = self.clean_binary_mask(image > params.threshold * image.max(), params)
        labels = self.label(binary)
        return self.finalize_region_detections(
            labels,
            image,
            slice_idx,
            DetectionMethod.THRESHOLD,
            params,
            use_intensity_confidence=True,
        )
