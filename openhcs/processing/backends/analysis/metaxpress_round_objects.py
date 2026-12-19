"""MetaXpress round-object segmentation and dual-channel cell counting."""

from dataclasses import dataclass
from enum import Enum

import numpy as np
from arraypipe.array_artifacts.payload_kinds import (
    MeasurementsArtifactType,
    ObjectLabelsArtifactType,
)
from arraypipe.array_artifacts.payload_relations import (
    ArtifactMeasurementSubjectRelation,
    ObjectMeasurementSubjectRelation,
)
from arraypipe.artifacts.specs import ArtifactSpec
from arraypipe.materialization.contracts import MaterializationSpec
from arraypipe.materialization.options import CsvOptions
from arraypipe.measurements.measurement_row_materialization import DataclassMeasurementColumnarRows
from arraypipe.memory import numpy
from arraypipe.callable.function_contracts import artifact_inputs, artifact_outputs
from skimage.segmentation import expand_labels

from openhcs.domains.microscopy.roi.options import ROIOptions
from openhcs.processing.backends.analysis.binary_component_segmentation import _relabel_by_keep_mask
from openhcs.processing.backends.analysis.metaxpress_round_object_stages import (
    MetaXpressWavelengthSettings,
    round_object_segmentation_stages,
    segment_metaxpress_round_objects,
)
from openhcs.processing.backends.analysis.metaxpress_utils import HiddenPixelSize


class StainedArea(str, Enum):
    """MetaXpress-style cellular compartment used to score W2 staining."""

    NUCLEUS = "nucleus"
    NUCLEUS_AND_CYTOPLASM = "nucleus and cytoplasm"


@dataclass(frozen=True)
class MetaXpressW2Settings(MetaXpressWavelengthSettings):
    """MetaXpress-style W2 settings, including the scored cellular area."""

    channel_index: int = 1
    stained_area: StainedArea = StainedArea.NUCLEUS
    """Score W2 staining in nuclei or in expanded nucleus-plus-cytoplasm areas."""

    def validate(self, name: str = "w2") -> None:
        super().validate(name)
        StainedArea(self.stained_area)


@dataclass(frozen=True)
class DualChannelCountResult:
    """MetaXpress-style W1 cell count and W2 positive/negative scoring summary."""

    w1_channel_index: int
    w2_channel_index: int
    total_cell_count: int
    w2_positive_cell_count: int
    w2_negative_cell_count: int
    w2_positive_percent: float
    w2_stained_area: str
    minimum_stained_area: float
    all_w2_mean_stained_area: float
    positive_w2_mean_stained_area: float


@dataclass(frozen=True)
class DualChannelCellResult:
    """W2 scoring measurements keyed by the W1 nucleus label."""

    object_label: int
    w2_positive: bool
    w2_stained_area_um2: float


DUAL_CHANNEL_COUNTS_OUTPUT = ArtifactSpec.output(
    "dual_channel_counts",
    MeasurementsArtifactType,
    materialization=MaterializationSpec(CsvOptions()),
    relations=(ArtifactMeasurementSubjectRelation(),),
)


W1_NUCLEI_OUTPUT = ArtifactSpec.output(
    "w1_nuclei",
    ObjectLabelsArtifactType,
    materialization=MaterializationSpec(ROIOptions()),
)


W2_STAIN_OUTPUT = ArtifactSpec.output(
    "w2_stain",
    ObjectLabelsArtifactType,
    materialization=MaterializationSpec(ROIOptions()),
)


DUAL_CHANNEL_CELLS_OUTPUT = ArtifactSpec.output(
    "dual_channel_cells",
    MeasurementsArtifactType,
    materialization=MaterializationSpec(CsvOptions(filename_suffix="_cells.csv")),
    relations=(
        ObjectMeasurementSubjectRelation(
            source=W1_NUCLEI_OUTPUT.ref(),
            id_field="object_label",
        ),
    ),
)


@numpy
@artifact_outputs(
    DUAL_CHANNEL_COUNTS_OUTPUT,
    DUAL_CHANNEL_CELLS_OUTPUT,
    W1_NUCLEI_OUTPUT,
    W2_STAIN_OUTPUT,
)
@artifact_inputs("pixel_size")
def count_cells_simple_dual_channel(
    image,
    w1: MetaXpressWavelengthSettings = MetaXpressWavelengthSettings(
        channel_index=0,
    ),
    w2: MetaXpressW2Settings = MetaXpressW2Settings(
        channel_index=1,
    ),
    minimum_stained_area: float = 10.0,
    pixel_size: HiddenPixelSize = HiddenPixelSize(1.0),
) -> tuple[
    np.ndarray,
    DataclassMeasurementColumnarRows,
    DataclassMeasurementColumnarRows,
    np.ndarray,
    np.ndarray,
]:
    """Count W1 nuclei and score W2-positive cells like MetaXpress MWCS.

    W1 is the required all-nuclei wavelength and therefore defines total cell
    count. W2 is an additional stain scored within each W1 cell's selected
    compartment. A cell is W2-positive when its detected stained area is at
    least ``minimum_stained_area``.

    Widths and stained areas are expressed in micrometers and square
    micrometers. OpenHCS injects the plate pixel size at compilation; direct
    calls use the 1.0 micrometer-per-pixel default. Detection uses adaptive
    local-background subtraction. Object-size filters, background window,
    watershed trigger, seed spacing, and seed footprint are all derived from
    the W1/W2 width settings rather than exposed as separate controls.

    Args:
        image: Input stack with shape ``(C, Y, X)``. The input is returned
            unchanged as the primary output.
        w1: W1 nucleus channel, approximate short-axis width range, and minimum
            intensity above local background.
        w2: W2 stain channel with the same detection controls plus the cellular
            compartment to score: nucleus or nucleus and cytoplasm.
        minimum_stained_area: Minimum W2 stained area in square micrometers for
            a W1 cell to be scored W2-positive.
        pixel_size: Plate pixel size in micrometers per pixel. This is injected
            from microscope metadata and hidden from the function editor.

    Returns:
        Tuple:
          - ``image`` unchanged.
          - A one-element list containing MetaXpress-style positive/negative W2
            scoring and stained-area summary fields.
          - Independently aligned W1 nucleus and W2 stain-object ROI masks. W1
            ROI metadata includes each cell's W2-positive classification and
            stained area.

    Raises:
        ValueError: If the stack, wavelength settings, pixel size, or minimum
            stained area is invalid.
    """
    if image.ndim != 3:
        raise ValueError(f"Expected 3D channel stack, got {image.ndim}D")
    w1.validate("w1")
    w2.validate("w2")
    if w1.channel_index == w2.channel_index:
        raise ValueError("w1.channel_index and w2.channel_index must be different")
    if not 0 <= w1.channel_index < image.shape[0]:
        raise ValueError("w1.channel_index is outside the input stack")
    if not 0 <= w2.channel_index < image.shape[0]:
        raise ValueError("w2.channel_index is outside the input stack")
    if minimum_stained_area < 0:
        raise ValueError("minimum_stained_area must be >= 0")

    pixel_size_um = float(pixel_size)
    if not np.isfinite(pixel_size_um) or pixel_size_um <= 0:
        raise ValueError("pixel_size must be a finite value > 0")

    w1_labels = segment_metaxpress_round_objects(
        image[w1.channel_index],
        w1,
        pixel_size_um,
    )
    w2_labels = segment_metaxpress_round_objects(
        image[w2.channel_index],
        w2,
        pixel_size_um,
    )
    compartments = _build_w2_compartments(
        w1_labels,
        w1,
        w2,
        pixel_size_um,
    )
    stained_areas = _measure_stained_area_by_cell(
        compartments,
        w2_labels > 0,
        int(w1_labels.max()),
        pixel_size_um,
    )
    positive_cells = stained_areas >= float(minimum_stained_area)
    if positive_cells.size:
        positive_cells[0] = False

    total_cell_count = int(w1_labels.max())
    positive_count = int(np.count_nonzero(positive_cells))
    negative_count = total_cell_count - positive_count
    cell_areas = stained_areas[1:]
    positive_areas = stained_areas[positive_cells]

    result = DualChannelCountResult(
        w1_channel_index=int(w1.channel_index),
        w2_channel_index=int(w2.channel_index),
        total_cell_count=total_cell_count,
        w2_positive_cell_count=positive_count,
        w2_negative_cell_count=negative_count,
        w2_positive_percent=(
            100.0 * positive_count / total_cell_count if total_cell_count else 0.0
        ),
        w2_stained_area=StainedArea(w2.stained_area).value,
        minimum_stained_area=float(minimum_stained_area),
        all_w2_mean_stained_area=(
            float(np.mean(cell_areas)) if cell_areas.size else 0.0
        ),
        positive_w2_mean_stained_area=(
            float(np.mean(positive_areas)) if positive_areas.size else 0.0
        ),
    )

    cell_results = tuple(
        DualChannelCellResult(
            object_label=label,
            w2_positive=bool(positive_cells[label]),
            w2_stained_area_um2=float(stained_areas[label]),
        )
        for label in range(1, total_cell_count + 1)
    )
    w1_label_stack = np.zeros(image.shape, dtype=np.int32)
    w1_label_stack[w1.channel_index] = w1_labels
    w2_label_stack = np.zeros(image.shape, dtype=np.int32)
    w2_label_stack[w2.channel_index] = w2_labels

    return (
        image,
        DataclassMeasurementColumnarRows(
            (result,),
            row_type=DualChannelCountResult,
        ),
        DataclassMeasurementColumnarRows(
            cell_results,
            row_type=DualChannelCellResult,
        ),
        w1_label_stack,
        w2_label_stack,
    )


@dataclass(frozen=True)
class RoundObjectWidthResult:
    """Width-gate evidence keyed to an object before final label filtering."""

    object_label: int
    accepted_label: int
    source_component_label: int
    source_component_output_count: int
    split_from_source_component: bool
    area_pixels: int
    centroid_row_px: float
    centroid_column_px: float
    peak_intensity_above_local_background: float
    mean_intensity_above_local_background: float
    core_support_threshold: float
    weak_core_candidate: bool
    rejected_as_adjacent_satellite: bool
    major_axis_um: float
    minor_axis_um: float
    minimum_width_um: float
    maximum_width_um: float


ROUND_OBJECT_PREFILTER_OUTPUT = ArtifactSpec.output(
    "round_object_prefilter",
    ObjectLabelsArtifactType,
    materialization=MaterializationSpec(ROIOptions()),
)


ROUND_OBJECT_ACCEPTED_OUTPUT = ArtifactSpec.output(
    "round_object_accepted",
    ObjectLabelsArtifactType,
    materialization=MaterializationSpec(ROIOptions()),
)


ROUND_OBJECT_WEAK_CORE_OUTPUT = ArtifactSpec.output(
    "round_object_weak_core_candidates",
    ObjectLabelsArtifactType,
    materialization=MaterializationSpec(ROIOptions()),
)


ROUND_OBJECT_ADJACENT_SATELLITE_OUTPUT = ArtifactSpec.output(
    "round_object_adjacent_satellite_candidates",
    ObjectLabelsArtifactType,
    materialization=MaterializationSpec(ROIOptions()),
)


ROUND_OBJECT_WIDTHS_OUTPUT = ArtifactSpec.output(
    "round_object_widths",
    MeasurementsArtifactType,
    materialization=MaterializationSpec(CsvOptions()),
    relations=(
        ObjectMeasurementSubjectRelation(
            source=ROUND_OBJECT_PREFILTER_OUTPUT.ref(),
            id_field="object_label",
        ),
    ),
)


@numpy
@artifact_inputs("pixel_size")
@artifact_outputs(
    ROUND_OBJECT_WIDTHS_OUTPUT,
    ROUND_OBJECT_PREFILTER_OUTPUT,
    ROUND_OBJECT_ACCEPTED_OUTPUT,
    ROUND_OBJECT_WEAK_CORE_OUTPUT,
    ROUND_OBJECT_ADJACENT_SATELLITE_OUTPUT,
)
def inspect_metaxpress_round_objects(
    image: np.ndarray,
    settings: MetaXpressWavelengthSettings = MetaXpressWavelengthSettings(),
    pixel_size: HiddenPixelSize = HiddenPixelSize(1.0),
) -> tuple[
    np.ndarray,
    DataclassMeasurementColumnarRows,
    np.ndarray,
    np.ndarray,
    np.ndarray,
    np.ndarray,
]:
    """Diagnose round-object admission stages without changing the detector.

    Input is a CHANNEL,Y,X stack. Only the selected channel is analysed; the
    main image is returned unchanged. Prefilter and accepted object labels share
    the input channel axis, with other channels empty. The typed outputs are the
    per-object ``round_object_widths`` measurements plus
    ``round_object_prefilter``, ``round_object_accepted``,
    ``round_object_weak_core_candidates``, and
    ``round_object_adjacent_satellite_candidates`` labels. Source-component
    lineage distinguishes separate threshold-stage components from watershed
    splits. Inspect every diagnostic beside raw stain morphology; acceptance is
    not proof that an object is a biological nucleus or cell.

    Args:
        image: Input stack with shape ``(C, Y, X)``. The selected channel is
            inspected and the complete stack is returned unchanged.
        settings: Channel selection, expected object-width range, and minimum
            intensity above local background used by the shared detector.
        pixel_size: Plate pixel size in micrometers per pixel. OpenHCS injects
            this value from source metadata and hides it from the editor.
    """
    settings.validate("settings")
    if image.ndim != 3 or not 0 <= settings.channel_index < image.shape[0]:
        raise ValueError("Expected CHANNEL,Y,X with the selected channel present")
    pixel_size_um = float(pixel_size)
    if not np.isfinite(pixel_size_um) or pixel_size_um <= 0:
        raise ValueError("Pixel size must be finite and positive")
    stages = round_object_segmentation_stages(
        image[settings.channel_index], settings, pixel_size_um
    )
    prefilter = np.zeros(image.shape, dtype=np.int32)
    prefilter[settings.channel_index] = stages.prefilter_labels
    accepted = np.zeros(image.shape, dtype=np.int32)
    accepted[settings.channel_index] = stages.accepted_labels
    core_support_threshold = 2.0 * settings.intensity_above_local_background
    weak_core_mask = stages.width_keep_mask & (
        stages.peak_response_by_label < core_support_threshold
    )
    weak_core = np.zeros(image.shape, dtype=np.int32)
    weak_core[settings.channel_index] = _relabel_by_keep_mask(
        stages.prefilter_labels,
        weak_core_mask,
    )
    adjacent_satellites = np.zeros(image.shape, dtype=np.int32)
    adjacent_satellites[settings.channel_index] = _relabel_by_keep_mask(
        stages.prefilter_labels,
        stages.adjacent_satellite_mask,
    )
    accepted_ids = np.cumsum(stages.keep_mask) * stages.keep_mask
    source_output_counts = np.bincount(stages.source_component_by_label[1:])
    rows = tuple(
        RoundObjectWidthResult(
            object_label=int(label),
            accepted_label=int(accepted_ids[label]),
            source_component_label=int(stages.source_component_by_label[label]),
            source_component_output_count=int(
                source_output_counts[stages.source_component_by_label[label]]
            ),
            split_from_source_component=bool(
                source_output_counts[stages.source_component_by_label[label]] > 1
            ),
            area_pixels=int(stages.shape_statistics.counts[label]),
            centroid_row_px=float(stages.shape_statistics.centroid_rows_px[label]),
            centroid_column_px=float(
                stages.shape_statistics.centroid_columns_px[label]
            ),
            peak_intensity_above_local_background=float(
                stages.peak_response_by_label[label]
            ),
            mean_intensity_above_local_background=float(
                stages.mean_response_by_label[label]
            ),
            core_support_threshold=float(core_support_threshold),
            weak_core_candidate=bool(weak_core_mask[label]),
            rejected_as_adjacent_satellite=bool(stages.adjacent_satellite_mask[label]),
            major_axis_um=float(
                stages.shape_statistics.major_axis_lengths_px[label] * pixel_size_um
            ),
            minor_axis_um=float(
                stages.shape_statistics.minor_axis_lengths_px[label] * pixel_size_um
            ),
            minimum_width_um=settings.approx_min_width,
            maximum_width_um=settings.approx_max_width,
        )
        for label in np.flatnonzero(stages.shape_statistics.counts[1:]) + 1
    )
    return (
        image,
        DataclassMeasurementColumnarRows(rows, row_type=RoundObjectWidthResult),
        prefilter,
        accepted,
        weak_core,
        adjacent_satellites,
    )


def _build_w2_compartments(
    w1_labels: np.ndarray,
    w1: MetaXpressWavelengthSettings,
    w2: MetaXpressW2Settings,
    pixel_size_um: float,
) -> np.ndarray:
    """Build non-overlapping W1-cell compartments used for W2 scoring."""

    stained_area = StainedArea(w2.stained_area)
    if stained_area == StainedArea.NUCLEUS:
        return w1_labels.astype(np.int32, copy=False)

    expansion_um = max(
        0.0,
        (w2.approx_max_width - w1.approx_max_width) / 2.0,
    )
    expansion_px = expansion_um / pixel_size_um
    return expand_labels(w1_labels, distance=expansion_px).astype(
        np.int32,
        copy=False,
    )


def _measure_stained_area_by_cell(
    compartments: np.ndarray,
    stained_mask: np.ndarray,
    cell_count: int,
    pixel_size_um: float,
) -> np.ndarray:
    """Measure W2 stained area in square micrometers for every W1 cell."""

    stained_cell_labels = compartments[stained_mask & (compartments > 0)]
    stained_pixels = np.bincount(
        stained_cell_labels,
        minlength=cell_count + 1,
    ).astype(float, copy=False)
    return stained_pixels * pixel_size_um**2
