"""Shared model types for cell-counting analysis backends."""

from __future__ import annotations

import dataclasses
import logging
import math
from abc import ABC, abstractmethod
from dataclasses import dataclass
from enum import Enum
from typing import Any, Callable, ClassVar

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
    ) -> CellDetectionParams:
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
        )


@dataclass(frozen=True, slots=True)
class CpuCellDetectionParams(CellDetectionParams):
    """Typed CPU single-channel cell detection parameters with eccentricity control."""

    watershed_max_eccentricity: float = 0.95

    @classmethod
    def from_cpu_options(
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
        watershed_max_eccentricity: float,
        gaussian_sigma: float,
        median_disk_size: int,
        min_cell_area: int,
        max_cell_area: int,
        remove_border_cells: bool,
    ) -> CpuCellDetectionParams:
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
            watershed_max_eccentricity=watershed_max_eccentricity,
            gaussian_sigma=gaussian_sigma,
            median_disk_size=median_disk_size,
            min_cell_area=min_cell_area,
            max_cell_area=max_cell_area,
            remove_border_cells=remove_border_cells,
        )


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


class ColocalizationMethod(Enum):
    """Methods for multi-channel colocalization analysis."""

    OVERLAP_AREA = (
        "overlap_area",
        lambda analysis, _max_distance, min_overlap_area, _intensity_threshold: analysis.overlap_based(
            min_overlap_area
        ),
    )
    DISTANCE_BASED = (
        "distance_based",
        lambda analysis, max_distance, _min_overlap_area, _intensity_threshold: analysis.distance_based(
            max_distance
        ),
    )
    INTENSITY_CORRELATION = (
        "intensity_correlation",
        lambda analysis, _max_distance, _min_overlap_area, intensity_threshold: analysis.intensity_based(
            intensity_threshold
        ),
    )
    MANDERS_COEFFICIENTS = (
        "manders_coefficients",
        lambda analysis, _max_distance, _min_overlap_area, intensity_threshold: analysis.manders(
            intensity_threshold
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
        analysis: object,
        max_distance: float,
        min_overlap_area: float,
        intensity_threshold: float,
    ) -> MultiChannelResult:
        return self._analyzer(
            analysis,
            max_distance,
            min_overlap_area,
            intensity_threshold,
        )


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


@dataclass(frozen=True)
class PositionsAreasMixin:
    """Shared positions, areas, intensities declarations."""

    __slots__ = ()

    positions: list[tuple[float, float]]
    areas: list[float]
    intensities: list[float]
    confidences: list[float]


@dataclass(frozen=True, slots=True)
class AreaFilterRequest(PositionsAreasMixin):
    """Parallel per-object measurements filtered by cell area bounds."""

    min_area: float
    max_area: float


@dataclass(frozen=True, slots=True)
class AreaFilterResult(PositionsAreasMixin):
    """Area-filtered measurement vectors for detected cell candidates."""

    def as_measurement_args(
        self,
    ) -> tuple[list[tuple[float, float]], list[float], list[float], list[float]]:
        return self.positions, self.areas, self.intensities, self.confidences


class AreaFilter:
    """Authoritative area gate shared by cell-counting detector backends."""

    def apply(self, request: AreaFilterRequest) -> AreaFilterResult:
        filtered_positions: list[tuple[float, float]] = []
        filtered_areas: list[float] = []
        filtered_intensities: list[float] = []
        filtered_confidences: list[float] = []

        for position, area, intensity, confidence in zip(
            request.positions,
            request.areas,
            request.intensities,
            request.confidences,
        ):
            if request.min_area <= area <= request.max_area:
                filtered_positions.append(position)
                filtered_areas.append(area)
                filtered_intensities.append(intensity)
                filtered_confidences.append(confidence)

        return AreaFilterResult(
            positions=filtered_positions,
            areas=filtered_areas,
            intensities=filtered_intensities,
            confidences=filtered_confidences,
        )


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

    filtered_data = (
        AreaFilter()
        .apply(
            AreaFilterRequest(
                positions=positions,
                areas=areas,
                intensities=intensities,
                confidences=confidences,
                min_area=params.min_cell_area,
                max_area=params.max_cell_area,
            )
        )
        .as_measurement_args()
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
    colocalization_method: Any,
    max_distance: float,
    min_overlap_area: float,
    intensity_threshold: float,
    return_colocalization_map: bool,
    analyze_colocalization_fn: Callable[..., Any],
    create_colocalization_map_fn: Callable[..., Any],
    stack_fn: Callable[[list[Any]], Any],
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

    coloc_result = analyze_colocalization_fn(
        channel_results[0],
        channel_results[1],
        colocalization_method,
        max_distance,
        min_overlap_area,
        intensity_threshold,
    )
    output_stack = image_stack.copy()
    if return_colocalization_map:
        coloc_map = create_colocalization_map_fn(
            image_stack[chan_1], image_stack[chan_2], coloc_result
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
