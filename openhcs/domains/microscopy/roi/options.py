"""ROI archive, point-ROI, spatial-graph ROI and SWC writer options."""

from __future__ import annotations

from dataclasses import dataclass

from arraypipe.measurements.runtime_measurements import RuntimeMeasurementFeature

from openhcs.core.materialization.options import SourceOptions


@dataclass(frozen=True)
class ROIOptions(SourceOptions):
    """ROI ZIP writer options."""

    min_area: int = 10
    extract_contours: bool = True
    roi_suffix: str = "_rois.roi.zip"
    summary_suffix: str = "_segmentation_summary.txt"

    @property
    def primary_output_suffix(self) -> str:
        return self.roi_suffix


@dataclass(frozen=True, kw_only=True)
class PointROIOptions(SourceOptions):
    """Persist typed 3D object-location measurements as point ROIs."""

    z_feature: RuntimeMeasurementFeature
    y_feature: RuntimeMeasurementFeature
    x_feature: RuntimeMeasurementFeature
    filename_suffix: str = "_points.roi.zip"

    def __post_init__(self) -> None:
        features = (self.z_feature, self.y_feature, self.x_feature)
        if not all(
            True for feature in features
        ):
            raise TypeError(
                "PointROIOptions coordinates require runtime measurement features."
            )
        if len({feature.measurement_row_field_name for feature in features}) != 3:
            raise ValueError("PointROIOptions coordinates require distinct row fields.")


@dataclass(frozen=True)
class SWCOptions(SourceOptions):
    """SWC writer options for a rooted neuronal morphology forest."""

    filename_suffix: str = ".swc"
    root_type: int = 1
    process_type: int = 2

    def __post_init__(self) -> None:
        if self.root_type < 0 or self.process_type < 0:
            raise ValueError("SWC node type codes must be nonnegative integers.")


@dataclass(frozen=True)
class SpatialGraphROIOptions(SourceOptions):
    """Polyline ROI ZIP writer options for spatial graph edges."""

    graph_suffix: str = ".graph.roi.zip"

    @property
    def primary_output_suffix(self) -> str:
        return self.graph_suffix
