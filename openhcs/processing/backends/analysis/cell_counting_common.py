"""Shared model types for cell-counting analysis backends."""

from __future__ import annotations

import dataclasses
import math
from abc import ABC, abstractmethod
from dataclasses import dataclass
from enum import Enum
from typing import Any, Callable, ClassVar

from metaclass_registry import AutoRegisterMeta

from metaclass_registry.strategies import EnumKeyedStrategyMixin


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

    @classmethod
    def from_measurements(
        cls,
        positions: list[tuple[float, float]],
        areas: list[float],
        intensities: list[float],
        confidences: list[float],
        *,
        min_area: float,
        max_area: float,
    ) -> AreaFilterRequest:
        return cls(
            positions=positions,
            areas=areas,
            intensities=intensities,
            confidences=confidences,
            min_area=min_area,
            max_area=max_area,
        )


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
            AreaFilterRequest.from_measurements(
                positions,
                areas,
                intensities,
                confidences,
                min_area=params.min_cell_area,
                max_area=params.max_cell_area,
            )
        )
        .as_measurement_args()
    )

    return CellCountResult.from_measurements(
        slice_idx, method.value, *filtered_data, params.as_mapping()
    )
