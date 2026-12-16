"""
CPU-based cell counting and multi-channel colocalization analysis for OpenHCS.

This module provides comprehensive cell counting capabilities using scikit-image,
supporting both single-channel and multi-channel analysis with various detection
methods and colocalization metrics.
"""

from __future__ import annotations

import logging
from dataclasses import dataclass
from typing import Any, Optional

import numpy as np
from arraypipe.artifacts.payload_kinds import (
    MeasurementsArtifactType,
    ObjectLabelsArtifactType,
)
from arraypipe.artifacts.payload_relations import ArtifactMeasurementSubjectRelation
from arraypipe.artifacts.specs import ArtifactSpec
from arraypipe.materialization.contracts import MaterializationSpec
from arraypipe.materialization.options import CsvOptions
from arraypipe.measurements.measurement_row_materialization import (
    DataclassMeasurementColumnarRows,
)
from arraypipe.memory import numpy as numpy_func
from arraypipe.pipeline.function_contracts import artifact_outputs
from scipy import ndimage
from skimage.feature import blob_dog, blob_doh, blob_log, peak_local_max
from skimage.filters import gaussian, median, threshold_li, threshold_otsu
from skimage.measure import label, regionprops, regionprops_table
from skimage.morphology import disk, remove_small_objects
from skimage.segmentation import clear_border, watershed

from openhcs.domains.microscopy.roi.options import ROIOptions
from openhcs.processing.backends.analysis.cell_counting_common import (
    CellCountMeasurementFields,
    CellCountResult,
    CpuCellDetectionParams,
    DetectionMethod,
    SkimageLikeCellCountingBackend,
    ThresholdMethod,
    build_region_detections,
    draw_circular_cell_markers,
    run_single_channel_slices,
)

logger = logging.getLogger(__name__)

_LABEL_CENTROID_AREA_MEAN_INTENSITY_ROSTER: tuple[str, ...] = (
    "label",
    "centroid",
    "area",
    "mean_intensity",
)
_REGIONPROPS_TABLE_COLUMNS: tuple[str, ...] = (
    "label",
    "centroid-0",
    "centroid-1",
    "area",
    "mean_intensity",
)
DEFAULT_WATERSHED_MAX_ECCENTRICITY = 0.95


@dataclass(frozen=True)
class CellCountMeasurementRow(CellCountMeasurementFields):
    """Serializable per-plane measurements without the label-array payload."""

    @classmethod
    def from_result(cls, result: CellCountResult) -> CellCountMeasurementRow:
        return cls(
            slice_index=result.slice_index,
            method=result.method,
            cell_count=result.cell_count,
            cell_positions=result.cell_positions,
            cell_areas=result.cell_areas,
            cell_intensities=result.cell_intensities,
            detection_confidence=result.detection_confidence,
            parameters_used=result.parameters_used,
        )


class CpuCellCountingBackend(SkimageLikeCellCountingBackend):
    """scikit-image CPU cell counting backend with shape-aware watershed."""

    params_type = CpuCellDetectionParams
    blob_log = staticmethod(blob_log)
    blob_dog = staticmethod(blob_dog)
    blob_doh = staticmethod(blob_doh)
    gaussian = staticmethod(gaussian)
    median = staticmethod(median)
    disk = staticmethod(disk)
    remove_small_objects = staticmethod(remove_small_objects)
    clear_border = staticmethod(clear_border)
    label = staticmethod(label)
    threshold_otsu = staticmethod(threshold_otsu)
    threshold_li = staticmethod(threshold_li)

    def _log_preprocess(self, message: str) -> None:
        logger.info(message)

    def extra_multi_channel_options(self) -> dict[str, Any]:
        return {"watershed_max_eccentricity": DEFAULT_WATERSHED_MAX_ECCENTRICITY}

    def finalize_region_detections(
        self,
        labels: np.ndarray,
        image: np.ndarray,
        slice_idx: int,
        method: DetectionMethod,
        params: CpuCellDetectionParams,
        *,
        use_intensity_confidence: bool,
    ) -> CellCountResult:
        props = regionprops_table(
            labels,
            intensity_image=image,
            properties=_LABEL_CENTROID_AREA_MEAN_INTENSITY_ROSTER,
        )
        label_col, y_col, x_col, area_col, intensity_col = (
            props[key] for key in _REGIONPROPS_TABLE_COLUMNS
        )
        positions, areas, intensities, confidences, valid_labels = build_region_detections(
            zip(label_col, y_col, x_col, area_col, intensity_col, strict=True),
            image_max=float(image.max()) if use_intensity_confidence else 1.0,
            params=params,
            use_intensity_confidence=use_intensity_confidence,
        )
        filtered_labeled_mask = np.where(np.isin(labels, valid_labels), labels, 0)
        return CellCountResult.from_measurements(
            slice_idx,
            method.value,
            positions,
            areas,
            intensities,
            confidences,
            params.as_mapping(),
            binary_mask=filtered_labeled_mask,
        )

    def detect_watershed(
        self,
        image: np.ndarray,
        slice_idx: int,
        params: CpuCellDetectionParams,
    ) -> CellCountResult:
        """Detect cells using shape-aware watershed segmentation.

        Only applies watershed splitting to round objects (low eccentricity).
        Elongated objects (high eccentricity) are kept as single cells.
        """
        binary = self.watershed_binary_mask(image, params)
        initial_labels = label(binary)
        num_objects = initial_labels.max()

        if num_objects > 500:
            logger.info(
                f"Dense culture detected ({num_objects} objects), using fast watershed without shape analysis"
            )
            round_mask = binary
            elongated_labels = np.zeros_like(initial_labels)
            next_elongated_label = 1
            initial_regions = []
        else:
            initial_regions = regionprops(initial_labels)
            max_eccentricity = params.watershed_max_eccentricity
            round_mask = np.zeros_like(binary, dtype=bool)
            elongated_labels = np.zeros_like(initial_labels)
            next_elongated_label = 1
            for region in initial_regions:
                if region.eccentricity < max_eccentricity:
                    round_mask[initial_labels == region.label] = True
                else:
                    elongated_labels[initial_labels == region.label] = next_elongated_label
                    next_elongated_label += 1

        if np.any(round_mask):
            min_distance = params.watershed_min_distance
            if min_distance is None:
                if num_objects > 500:
                    total_area = np.sum(round_mask)
                    avg_area = total_area / num_objects if num_objects > 0 else 100
                    min_distance = max(int(np.sqrt(avg_area / np.pi) * 1.5), 5)
                else:
                    round_regions = [
                        r
                        for r in initial_regions
                        if r.eccentricity < params.watershed_max_eccentricity
                    ]
                    if round_regions:
                        median_area = np.median([r.area for r in round_regions])
                        min_distance = max(int(np.sqrt(median_area / np.pi) * 1.5), 5)
                    else:
                        min_distance = 10

            distance = ndimage.distance_transform_edt(round_mask)
            local_maxima = peak_local_max(
                distance,
                min_distance=min_distance,
                footprint=np.ones(
                    (params.watershed_footprint_size, params.watershed_footprint_size)
                ),
            )
            local_maxima_mask = np.zeros_like(distance, dtype=bool)
            if len(local_maxima) > 0:
                local_maxima_mask[local_maxima[:, 0], local_maxima[:, 1]] = True
            markers = label(local_maxima_mask.astype(np.uint8))
            watershed_labels = watershed(-distance, markers, mask=round_mask)
            if next_elongated_label > 1:
                watershed_labels = np.where(
                    watershed_labels > 0,
                    watershed_labels + next_elongated_label - 1,
                    0,
                )
            combined_labels = np.where(
                elongated_labels > 0, elongated_labels, watershed_labels
            )
        else:
            combined_labels = elongated_labels

        return self.finalize_region_detections(
            combined_labels,
            image,
            slice_idx,
            DetectionMethod.WATERSHED,
            params,
            use_intensity_confidence=False,
        )

    def create_segmentation_visualization(
        self,
        image: np.ndarray,
        positions: list[tuple[float, float]],
        max_sigma: float,
        cell_areas: list[float] | None = None,
        binary_mask: np.ndarray | None = None,
    ) -> np.ndarray:
        """Create labeled segmentation mask from binary mask or positions."""
        if binary_mask is not None:
            return binary_mask.astype(np.uint16)
        return draw_circular_cell_markers(
            np.zeros(image.shape, dtype=np.int32),
            positions,
            max_sigma,
            cell_areas,
            xp=np,
            label_value=lambda idx: idx + 1,
        )


_BACKEND = CpuCellCountingBackend()


@numpy_func
@artifact_outputs(
    ArtifactSpec(
        name="cell_counts",
        artifact_type=MeasurementsArtifactType,
        materialization=MaterializationSpec(CsvOptions(filename_suffix="_details.csv")),
        relations=(ArtifactMeasurementSubjectRelation(),),
    ),
    ArtifactSpec(
        name="segmentation_masks",
        artifact_type=ObjectLabelsArtifactType,
        materialization=MaterializationSpec(ROIOptions()),
    ),
)
def count_cells_single_channel(
    image_stack: np.ndarray,
    detection_method: DetectionMethod = DetectionMethod.BLOB_LOG,
    min_sigma: float = 1.0,
    max_sigma: float = 10.0,
    num_sigma: int = 10,
    threshold: float = 0.1,
    overlap: float = 0.5,
    watershed_footprint_size: int = 3,
    watershed_min_distance: Optional[int] = None,
    watershed_threshold_method: ThresholdMethod = ThresholdMethod.OTSU,
    watershed_max_eccentricity: float = DEFAULT_WATERSHED_MAX_ECCENTRICITY,
    enable_preprocessing: bool = True,
    gaussian_sigma: float = 1.0,
    median_disk_size: int = 1,
    min_cell_area: int = 10,
    max_cell_area: int = 1000,
    remove_border_cells: bool = True,
) -> tuple[np.ndarray, DataclassMeasurementColumnarRows, np.ndarray]:
    """Count cells in single-channel image stack using various detection methods."""
    parameters = CpuCellDetectionParams.from_options(
        detection_method=detection_method,
        min_sigma=min_sigma,
        max_sigma=max_sigma,
        num_sigma=num_sigma,
        threshold=threshold,
        overlap=overlap,
        watershed_footprint_size=watershed_footprint_size,
        watershed_min_distance=watershed_min_distance,
        watershed_threshold_method=watershed_threshold_method,
        watershed_max_eccentricity=watershed_max_eccentricity,
        gaussian_sigma=gaussian_sigma,
        median_disk_size=median_disk_size,
        min_cell_area=min_cell_area,
        max_cell_area=max_cell_area,
        remove_border_cells=remove_border_cells,
    )
    processed_slices, results, segmentation_masks = run_single_channel_slices(
        image_stack,
        detection_method=detection_method,
        parameters=parameters,
        prepare_slice=_BACKEND.prepare_slice_fn(
            enable_preprocessing=enable_preprocessing,
            gaussian_sigma=gaussian_sigma,
            median_disk_size=median_disk_size,
        ),
        detect_slice=_BACKEND.detect_slice,
        build_mask=lambda slice_img, result: _BACKEND.create_segmentation_visualization(
            slice_img,
            result.cell_positions,
            max_sigma,
            result.cell_areas,
            result.binary_mask,
        ),
    )
    output_stack = (
        np.stack(processed_slices)
        if processed_slices
        else np.zeros_like(image_stack, dtype=np.float64)
    )
    return (
        output_stack,
        DataclassMeasurementColumnarRows(
            tuple(CellCountMeasurementRow.from_result(result) for result in results),
            row_type=CellCountMeasurementRow,
        ),
        np.stack(segmentation_masks),
    )


count_cells_multi_channel = _BACKEND.build_multi_channel_counter(
    module_name=__name__,
    memory_decorator=numpy_func,
)
