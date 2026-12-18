"""
Simple cell counting using thresholding and connected component labeling.

This module provides a compact NumPy/scikit-image cell counter intended for
basic bright- or dark-object workflows, plus MetaXpress-style W1 cell counting
and W2 stained-area scoring. The implementations share connected-component and
watershed infrastructure while exposing controls appropriate to each workflow.
"""


from arraypipe.array_artifacts.payload_kinds import (
    MeasurementsArtifactType,
    ObjectLabelsArtifactType,
)
from arraypipe.array_artifacts.payload_relations import ArtifactMeasurementSubjectRelation
from arraypipe.artifacts.specs import ArtifactSpec
from arraypipe.materialization.contracts import MaterializationSpec
from arraypipe.materialization.options import CsvOptions
from arraypipe.measurements.measurement_row_materialization import DataclassMeasurementColumnarRows
from arraypipe.memory import numpy
from arraypipe.callable.function_contracts import artifact_outputs


from dataclasses import dataclass
from enum import Enum
import math
import sys
from typing import Optional

import numpy as np
from skimage.filters import threshold_otsu, threshold_li, threshold_yen
from skimage.measure import regionprops

from openhcs.domains.microscopy.roi.options import ROIOptions
from openhcs.processing.backends.analysis.binary_component_segmentation import (
    _label_binary_components,
    _relabel_by_keep_mask,
)
from openhcs.processing.backends.analysis.cell_counting_common import SliceCellCountFields
from openhcs.processing.backends.analysis.metaxpress_round_object_stages import MetaXpressWavelengthSettings
from openhcs.processing.backends.analysis.metaxpress_round_objects import (
    DualChannelCellResult,
    DualChannelCountResult,
    MetaXpressW2Settings,
    StainedArea,
)


class ThresholdMethod(str, Enum):
    """Thresholding methods for cell detection."""

    OTSU = "otsu"
    LI = "li"
    YEN = "yen"
    PERCENTILE = "percentile"
    MANUAL = "manual"


class Foreground(str, Enum):
    """Foreground type for thresholding."""

    BRIGHT = "bright"
    DARK = "dark"

    def threshold_mask(self, slice_data: np.ndarray, threshold_value: float) -> np.ndarray:
        if self is Foreground.BRIGHT:
            return slice_data > threshold_value
        return slice_data < threshold_value


@dataclass(frozen=True)
class SimpleCellSegmentationConfig:
    """Canonical settings for one channel of simple cell segmentation."""

    threshold_method: ThresholdMethod = ThresholdMethod.OTSU
    """Thresholding strategy used to create the foreground mask."""

    threshold: float = 0.5
    """Manual threshold used when ``threshold_method`` is ``MANUAL``."""

    threshold_percentile: float = 99.0
    """Percentile used when ``threshold_method`` is ``PERCENTILE``."""

    foreground: Foreground = Foreground.BRIGHT
    """Whether objects are brighter or darker than the background."""

    min_size: int = 20
    """Minimum accepted object area in pixels."""

    max_size: int = 100000
    """Maximum accepted object area in pixels."""

    max_eccentricity: float = 1.0
    """Maximum accepted object eccentricity; ``1.0`` disables this filter."""

    watershed_large_objects: bool = False
    """Whether to split oversized connected components before filtering."""

    watershed_min_size: Optional[int] = None
    """Optional lower area threshold for watershed attempts."""

    watershed_max_size: Optional[int] = None
    """Optional upper area threshold for watershed attempts."""

    watershed_min_distance: int = 5
    """Minimum spacing between watershed seed points."""

    watershed_footprint_size: int = 3
    """Square footprint side length used to find watershed seeds."""

    def validate(self) -> None:
        """Validate the complete settings block for one channel."""

        if self.min_size < 0:
            raise ValueError("min_size must be >= 0")
        if self.max_size < self.min_size:
            raise ValueError("max_size must be >= min_size")
        if not 0.0 <= self.max_eccentricity <= 1.0:
            raise ValueError("max_eccentricity must be in [0.0, 1.0]")
        if not 0.0 <= self.threshold_percentile <= 100.0:
            raise ValueError("threshold_percentile must be in [0.0, 100.0]")
        if self.watershed_min_size is not None and self.watershed_min_size < 1:
            raise ValueError("watershed_min_size must be >= 1 when set")

        split_size = (
            self.max_size
            if self.watershed_min_size is None
            else self.watershed_min_size
        )
        if (
            self.watershed_max_size is not None
            and self.watershed_max_size <= split_size
        ):
            raise ValueError(
                "watershed_max_size must be greater than the watershed split "
                "threshold when set"
            )
        if self.watershed_min_distance < 1:
            raise ValueError("watershed_min_distance must be >= 1")
        if self.watershed_footprint_size < 1:
            raise ValueError("watershed_footprint_size must be >= 1")

    def for_settings_segment_simple_slice(self):
        """Handle settings presence for _segment_simple_slice."""
        return self.max_size if self.watershed_min_size is None else self.watershed_min_size

    def effective_watershed_max_size(self) -> int | float:
        """Upper area cap for watershed splitting, unbounded when unset."""
        return (
            math.inf
            if self.watershed_max_size is None
            else self.watershed_max_size
        )


@dataclass(frozen=True, kw_only=True)
class SimpleCellCountResult(SliceCellCountFields):
    """Canonical result schema for simple single-channel counting."""


# Make the Enums importable/stable for multiprocessing/ZMQ pickling
_count_cells_simple = sys.modules[__name__]

ThresholdMethod.__module__ = _count_cells_simple.__name__
setattr(_count_cells_simple, ThresholdMethod.__name__, ThresholdMethod)

Foreground.__module__ = _count_cells_simple.__name__
setattr(_count_cells_simple, Foreground.__name__, Foreground)

SimpleCellSegmentationConfig.__module__ = _count_cells_simple.__name__
setattr(
    _count_cells_simple,
    SimpleCellSegmentationConfig.__name__,
    SimpleCellSegmentationConfig,
)

StainedArea.__module__ = _count_cells_simple.__name__
setattr(_count_cells_simple, StainedArea.__name__, StainedArea)

MetaXpressWavelengthSettings.__module__ = _count_cells_simple.__name__
setattr(
    _count_cells_simple,
    MetaXpressWavelengthSettings.__name__,
    MetaXpressWavelengthSettings,
)

MetaXpressW2Settings.__module__ = _count_cells_simple.__name__
setattr(_count_cells_simple, MetaXpressW2Settings.__name__, MetaXpressW2Settings)

SimpleCellCountResult.__module__ = _count_cells_simple.__name__
setattr(_count_cells_simple, SimpleCellCountResult.__name__, SimpleCellCountResult)

DualChannelCountResult.__module__ = _count_cells_simple.__name__
setattr(_count_cells_simple, DualChannelCountResult.__name__, DualChannelCountResult)

DualChannelCellResult.__module__ = _count_cells_simple.__name__
setattr(_count_cells_simple, DualChannelCellResult.__name__, DualChannelCellResult)


@numpy
@artifact_outputs(
    ArtifactSpec(
        name="cell_counts",
        artifact_type=MeasurementsArtifactType,
        materialization=MaterializationSpec(CsvOptions()),
        relations=(ArtifactMeasurementSubjectRelation(),),
    ),
    ArtifactSpec(
        name="segmentation_masks",
        artifact_type=ObjectLabelsArtifactType,
        materialization=MaterializationSpec(ROIOptions()),
    ),
)
def count_cells_simple(
    image,
    segmentation_settings: SimpleCellSegmentationConfig = (
        SimpleCellSegmentationConfig()
    ),
) -> tuple[np.ndarray, DataclassMeasurementColumnarRows, np.ndarray]:
    """
    Count thresholded objects in a 3D image stack with optional shape cleanup.

    The function processes each 2D plane of ``image`` independently. For every
    slice it computes a threshold, builds a binary foreground mask, labels
    connected components, optionally applies distance-transform watershed only
    to components larger than ``max_size``, and then applies the final object
    acceptance filters. The reported count and ROI mask therefore describe the
    final accepted connected components after all splitting and filtering.

    Filtering order is intentional:

    1. ``min_size`` is used only in the final acceptance pass.
    2. If ``watershed_large_objects`` is enabled, raw connected components
       whose area is greater than ``watershed_min_size`` are eligible for
       splitting. If ``watershed_min_size`` is ``None``, ``max_size`` is used
       as the split trigger for backward compatibility. When
       ``watershed_max_size`` is set, only components with
       ``watershed_min_size < area <= watershed_max_size`` are split.
    3. ``min_size``, ``max_size``, and ``max_eccentricity`` are then applied to
       the resulting candidate regions.

    This means a large merged component can be split into multiple accepted
    cells, as long as each watershed fragment lands within the size and shape
    limits. If watershed cannot find at least two seeds for a large object, that
    object remains a single candidate and is usually rejected by ``max_size``.

    Args:
        image: Input 3D image stack with shape ``(Z, Y, X)``. OpenHCS also uses
            this shape for logical single-plane data, so a single 2D image
            should be supplied as ``image[None, :, :]``. The input image is
            returned unchanged as the primary output.
        segmentation_settings: Complete threshold, foreground, size, shape, and
            watershed settings for every independently processed image plane.

    Returns:
        Tuple:
          - ``image`` unchanged, preserving OpenHCS primary-output semantics.
          - A list of per-slice dictionaries with ``slice_index`` and
            ``cell_count`` fields. The count is the number of accepted labels
            after optional splitting and all filters.
          - A list of labeled ``int32`` segmentation masks, one per input
            slice. Background is ``0``. Accepted objects are relabeled
            sequentially from ``1`` within each slice.

    Raises:
        ValueError: If size limits, eccentricity limits, or watershed seed
            parameters are outside their supported ranges.
    """
    segmentation_settings.validate()

    results = []
    masks = []

    for i, slice_data in enumerate(image):
        labeled_filtered = _segment_simple_slice(
            slice_data,
            segmentation_settings,
        )
        final_count = int(labeled_filtered.max())

        results.append(SimpleCellCountResult(slice_index=i, cell_count=final_count))

        masks.append(labeled_filtered.astype(np.int32, copy=False))

    return (
        image,
        DataclassMeasurementColumnarRows(
            tuple(results),
            row_type=SimpleCellCountResult,
        ),
        np.stack(masks),
    )


def _segment_simple_slice(
    slice_data: np.ndarray,
    settings: SimpleCellSegmentationConfig,
) -> np.ndarray:
    """Segment one 2D plane with the simple counter's canonical logic."""
    foreground = Foreground(settings.foreground)
    threshold_value = _compute_threshold(
        slice_data,
        settings,
    )

    binary = foreground.threshold_mask(slice_data, threshold_value)

    labeled = _label_binary_components(
        binary,
        watershed_large_objects=settings.watershed_large_objects,
        watershed_split_size=(
            settings.for_settings_segment_simple_slice()
        ),
        watershed_max_size=settings.effective_watershed_max_size(),
        watershed_min_distance=settings.watershed_min_distance,
        watershed_footprint_size=settings.watershed_footprint_size,
    )

    if labeled.max() == 0:
        return np.zeros_like(labeled, dtype=np.int32)

    if settings.max_eccentricity == 1.0:
        return _filter_labels_by_area(
            labeled,
            min_size=settings.min_size,
            max_size=settings.max_size,
        )

    keep_mask = np.zeros(int(labeled.max()) + 1, dtype=bool)
    for region in regionprops(labeled):
        if (
            settings.min_size <= region.area <= settings.max_size
            and region.eccentricity <= settings.max_eccentricity
        ):
            keep_mask[region.label] = True

    return _relabel_by_keep_mask(labeled, keep_mask)


def _filter_labels_by_area(
    labeled: np.ndarray,
    *,
    min_size: int,
    max_size: int,
) -> np.ndarray:
    """Filter labels by pixel area and relabel accepted objects densely."""
    counts = np.bincount(labeled.ravel())
    keep_mask = (counts >= min_size) & (counts <= max_size)
    return _relabel_by_keep_mask(labeled, keep_mask)


def _compute_threshold(
    slice_data: np.ndarray,
    settings: SimpleCellSegmentationConfig,
) -> float:
    """Compute one threshold in the native intensity scale of a 2D plane."""
    threshold_method = ThresholdMethod(settings.threshold_method)
    if threshold_method == ThresholdMethod.OTSU:
        return float(threshold_otsu(slice_data))
    if threshold_method == ThresholdMethod.LI:
        return float(threshold_li(slice_data))
    if threshold_method == ThresholdMethod.YEN:
        return float(threshold_yen(slice_data))
    if threshold_method == ThresholdMethod.PERCENTILE:
        return float(np.percentile(slice_data, settings.threshold_percentile))
    if threshold_method == ThresholdMethod.MANUAL:
        threshold_value = float(settings.threshold)
        if 0.0 <= threshold_value <= 1.0:
            max_val = float(np.max(slice_data))
            if max_val > 1.0:
                threshold_value *= max_val
        return threshold_value
    raise ValueError(f"Unknown threshold_method: {threshold_method!r}")
