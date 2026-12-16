"""Shared model types for cell-counting analysis backends."""

from __future__ import annotations

import dataclasses
import logging
import math
from abc import ABC, abstractmethod
from dataclasses import dataclass
from enum import Enum
from typing import Any, Callable, ClassVar, Self

import numpy as np
from arraypipe.materialization.contracts import MaterializationSpec
from arraypipe.materialization.options import CsvOptions, JsonOptions
from metaclass_registry import AutoRegisterMeta

from metaclass_registry.strategies import EnumKeyedStrategyMixin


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

    BLOB_LOG = "blob_log"
    BLOB_DOG = "blob_dog"
    BLOB_DOH = "blob_doh"
    WATERSHED = "watershed"
    THRESHOLD = "threshold"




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

    def as_mapping(self) -> dict[str, Any]:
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
        **extra: Any,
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


def detect_cells_single_method(
    image: object,
    slice_idx: int,
    method: DetectionMethod,
    params: CellDetectionParams,
    *,
    methods: dict[DetectionMethod, DetectionMethodHandler],
) -> CellCountResult:
    try:
        detector = methods[method]
    except KeyError:
        raise ValueError(f"Unknown detection method: {method}")
    return detector(image, slice_idx, params)


def detection_method_catalog(
    *,
    blob_log: Callable[..., CellCountResult],
    blob_dog: Callable[..., CellCountResult],
    blob_doh: Callable[..., CellCountResult],
    watershed: Callable[..., CellCountResult],
    threshold: Callable[..., CellCountResult],
) -> dict[DetectionMethod, Callable[..., CellCountResult]]:
    """Build the detector catalog from the single detection enum authority."""
    return {
        DetectionMethod.BLOB_LOG: blob_log,
        DetectionMethod.BLOB_DOG: blob_dog,
        DetectionMethod.BLOB_DOH: blob_doh,
        DetectionMethod.WATERSHED: watershed,
        DetectionMethod.THRESHOLD: threshold,
    }


_OVERLAP_DISTANCE_THRESHOLD = 2.0
_INTENSITY_PAIRING_DISTANCE_THRESHOLD = 5.0


def _colocalization_empty_result(
    chan_1_result: CellCountResult,
    chan_2_result: CellCountResult,
    method: ColocalizationMethod,
) -> MultiChannelResult:
    return MultiChannelResult.from_channels(
        chan_1_result,
        chan_2_result,
        colocalization_method=method,
        colocalization_metrics={},
        overlap_positions=[],
    )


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


def _colocalization_distance_based(
    chan_1_result: CellCountResult,
    chan_2_result: CellCountResult,
    max_distance: float,
) -> MultiChannelResult:
    if not (chan_1_result.cell_positions and chan_2_result.cell_positions):
        return _colocalization_empty_result(
            chan_1_result, chan_2_result, ColocalizationMethod.DISTANCE_BASED
        )

    colocalized_pairs = _nearest_colocalization_pairs(
        chan_1_result.cell_positions,
        chan_2_result.cell_positions,
        max_distance,
    )
    pair_distances = [
        _point_distance(
            chan_1_result.cell_positions[first_index],
            chan_2_result.cell_positions[second_index],
        )
        for first_index, second_index in colocalized_pairs
    ]
    colocalization_metrics = {
        "average_colocalization_distance": (
            sum(pair_distances) / len(pair_distances) if pair_distances else 0.0
        ),
        "max_colocalization_distance": max(pair_distances) if pair_distances else 0.0,
        "distance_threshold_used": max_distance,
    }
    return MultiChannelResult.from_channels(
        chan_1_result,
        chan_2_result,
        colocalization_method=ColocalizationMethod.DISTANCE_BASED,
        colocalization_metrics=colocalization_metrics,
        overlap_positions=[
            _average_position(
                chan_1_result.cell_positions[first_index],
                chan_2_result.cell_positions[second_index],
            )
            for first_index, second_index in colocalized_pairs
        ],
    )


def _colocalization_overlap_based(
    chan_1_result: CellCountResult,
    chan_2_result: CellCountResult,
    min_overlap_area: float,
) -> MultiChannelResult:
    result = _colocalization_distance_based(
        chan_1_result, chan_2_result, _OVERLAP_DISTANCE_THRESHOLD
    )
    result.colocalization_method = ColocalizationMethod.OVERLAP_AREA
    result.colocalization_metrics["min_overlap_threshold"] = min_overlap_area
    result.colocalization_metrics["note"] = "Approximated using distance-based method"
    return result


def _colocalization_intensity_based(
    chan_1_result: CellCountResult,
    chan_2_result: CellCountResult,
    intensity_threshold: float,
) -> MultiChannelResult:
    if not (chan_1_result.cell_positions and chan_2_result.cell_positions):
        return _colocalization_empty_result(
            chan_1_result, chan_2_result, ColocalizationMethod.INTENSITY_CORRELATION
        )

    overlap_positions: list[tuple[float, float]] = []
    for first_index, first_position in enumerate(chan_1_result.cell_positions):
        for second_index, second_position in enumerate(chan_2_result.cell_positions):
            if (
                _point_distance(first_position, second_position)
                > _INTENSITY_PAIRING_DISTANCE_THRESHOLD
            ):
                continue
            if (
                chan_1_result.cell_intensities[first_index] >= intensity_threshold
                and chan_2_result.cell_intensities[second_index] >= intensity_threshold
            ):
                overlap_positions.append(
                    _average_position(first_position, second_position)
                )
                break

    return MultiChannelResult.from_channels(
        chan_1_result,
        chan_2_result,
        colocalization_method=ColocalizationMethod.INTENSITY_CORRELATION,
        colocalization_metrics={
            "intensity_threshold_used": intensity_threshold,
            "correlation_method": "threshold_based",
        },
        overlap_positions=overlap_positions,
    )


def _colocalization_manders(
    chan_1_result: CellCountResult,
    chan_2_result: CellCountResult,
    intensity_threshold: float,
) -> MultiChannelResult:
    if not (chan_1_result.cell_positions and chan_2_result.cell_positions):
        return _colocalization_empty_result(
            chan_1_result, chan_2_result, ColocalizationMethod.MANDERS_COEFFICIENTS
        )

    result = _colocalization_intensity_based(
        chan_1_result, chan_2_result, intensity_threshold
    )
    total_intensity_1 = sum(chan_1_result.cell_intensities)
    total_intensity_2 = sum(chan_2_result.cell_intensities)
    coloc_intensity_1 = (
        chan_1_result.cell_intensities[0]
        if chan_1_result.cell_intensities and chan_2_result.cell_positions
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


class ColocalizationMethod(Enum):
    """Methods for multi-channel colocalization analysis."""

    OVERLAP_AREA = (
        "overlap_area",
        lambda c1, c2, _max_dist, min_overlap, _thr: _colocalization_overlap_based(
            c1, c2, min_overlap
        ),
    )
    DISTANCE_BASED = (
        "distance_based",
        lambda c1, c2, max_dist, _min_overlap, _thr: _colocalization_distance_based(
            c1, c2, max_dist
        ),
    )
    INTENSITY_CORRELATION = (
        "intensity_correlation",
        lambda c1, c2, _max_dist, _min_overlap, thr: _colocalization_intensity_based(
            c1, c2, thr
        ),
    )
    MANDERS_COEFFICIENTS = (
        "manders_coefficients",
        lambda c1, c2, _max_dist, _min_overlap, thr: _colocalization_manders(
            c1, c2, thr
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

    OTSU = "otsu"
    LI = "li"
    MANUAL = "manual"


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
    parameters_used: dict[str, Any]


@dataclass(frozen=True, kw_only=True)
class CellCountResult(CellCountMeasurementFields):
    """Results for single-channel cell counting."""

    binary_mask: Any | None = None

    @classmethod
    def from_measurements(
        cls,
        slice_index: int,
        method: str,
        positions: list[tuple[float, float]],
        areas: list[float],
        intensities: list[float],
        confidences: list[float],
        parameters: dict[str, Any],
        binary_mask: Any | None = None,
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
    colocalization_metrics: dict[str, Any]
    overlap_positions: list[tuple[float, float]]

    @classmethod
    def from_channels(
        cls,
        chan_1_result: CellCountResult,
        chan_2_result: CellCountResult,
        *,
        colocalization_method: ColocalizationMethod,
        colocalization_metrics: dict[str, Any],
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


DetectionMethodHandler = Callable[..., CellCountResult]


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


@dataclass(frozen=True)
class WatershedThresholdBackend:
    """Backend-specific threshold primitives for watershed segmentation."""

    otsu: Callable[[Any], Any]
    li: Callable[[Any], Any]


class WatershedThresholdMethodStrategy(
    EnumKeyedStrategyMixin[ThresholdMethod],
    ABC,
    metaclass=AutoRegisterMeta,
):
    """Nominal watershed threshold method dispatcher shared by backends."""

    __registry_key__ = "method_value"
    __enum_member_attr__ = "method"

    method: ClassVar[ThresholdMethod]
    method_value: ClassVar[str | None] = None

    @classmethod
    def for_method_value(
        cls,
        method: str,
    ) -> WatershedThresholdMethodStrategy:
        try:
            return cls.for_enum_member(ThresholdMethod(method))
        except ValueError:
            return ManualWatershedThresholdMethodStrategy()

    @abstractmethod
    def threshold(
        self,
        backend: WatershedThresholdBackend,
        image: Any,
        raw_method: str,
    ) -> Any:
        """Return the threshold value for one watershed method."""


class OtsuWatershedThresholdMethodStrategy(WatershedThresholdMethodStrategy):
    method = ThresholdMethod.OTSU
    method_value = method.value

    def threshold(
        self,
        backend: WatershedThresholdBackend,
        image: Any,
        raw_method: str,
    ) -> Any:
        return backend.otsu(image)


class LiWatershedThresholdMethodStrategy(WatershedThresholdMethodStrategy):
    method = ThresholdMethod.LI
    method_value = method.value

    def threshold(
        self,
        backend: WatershedThresholdBackend,
        image: Any,
        raw_method: str,
    ) -> Any:
        return backend.li(image)


class ManualWatershedThresholdMethodStrategy(WatershedThresholdMethodStrategy):
    method = ThresholdMethod.MANUAL
    method_value = method.value

    def threshold(
        self,
        backend: WatershedThresholdBackend,
        image: Any,
        raw_method: str,
    ) -> float:
        return float(raw_method)


def finalize_blob_detections(
    image: Any,
    blobs: Any,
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
    image_stack: Any,
    *,
    detection_method: DetectionMethod,
    parameters: CellDetectionParams,
    prepare_slice: Callable[[Any], Any],
    detect_slice: Callable[[Any, int, DetectionMethod, Any], CellCountResult],
    build_mask: Callable[[Any, CellCountResult], Any] | None = None,
) -> tuple[list[Any], list[CellCountResult], list[Any]]:
    """Run single-channel cell detection across all slices of a 3D `(Z, Y, X)` stack."""
    if image_stack.ndim != 3:
        raise ValueError(f"Expected 3D image stack, got {image_stack.ndim}D")

    logging.info(
        f"Processing {image_stack.shape[0]} slices with {detection_method.value} method"
    )
    processed_slices: list[Any] = []
    results: list[CellCountResult] = []
    segmentation_masks: list[Any] = []

    for z_idx in range(image_stack.shape[0]):
        slice_img = prepare_slice(image_stack[z_idx])
        processed_slices.append(slice_img)
        result = detect_slice(slice_img, z_idx, detection_method, parameters)
        results.append(result)
        if build_mask is not None:
            segmentation_masks.append(build_mask(slice_img, result))

    return processed_slices, results, segmentation_masks


def run_multi_channel_colocalization(
    image_stack: Any,
    chan_1: int,
    chan_2: int,
    *,
    chan_1_method: DetectionMethod,
    chan_1_params: CellDetectionParams,
    chan_1_prepare: Callable[[Any], Any],
    chan_2_method: DetectionMethod,
    chan_2_params: CellDetectionParams,
    chan_2_prepare: Callable[[Any], Any],
    detect_slice: Callable[[Any, int, DetectionMethod, Any], CellCountResult],
    colocalization_method: ColocalizationMethod,
    max_distance: float,
    min_overlap_area: float,
    intensity_threshold: float,
    return_colocalization_map: bool,
    stack_fn: Callable[[list[Any]], Any],
    xp=np,
) -> tuple[Any, list[Any]]:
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
    list[Any],
]:
    """Filter (label, y, x, area, mean_intensity) tuples by cell area bounds."""
    positions: list[tuple[float, float]] = []
    areas: list[float] = []
    intensities: list[float] = []
    confidences: list[float] = []
    valid_labels: list[Any] = []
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
    label_value: Callable[[int], Any],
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
