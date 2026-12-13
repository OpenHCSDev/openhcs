from __future__ import annotations

from dataclasses import dataclass, field, replace
from enum import Enum
from typing import ClassVar

import numpy as np
from arraypipe.artifacts.payload_relations import (
    ImageOutputObjectRelation,
    ImageOutputSourceRelation,
)
from arraypipe.callable.callable_declarations import KeywordRuntimeParameter
from arraypipe.measurements.runtime_measurements import RuntimeMeasurementFeature
from arraypipe.object_labels.runtime_object_labels import ObjectLabelValue
from arraypipe.payload.runtime_plane_projection import RuntimeSliceIndexedValue
from metaclass_registry.strategies import enum_member_with_payload

from openhcs.interop.cellprofiler.cellprofiler_literals import CellProfilerLiteralEnumMixin
from openhcs.interop.cellprofiler.parser_models import ModuleBlock, ModuleSetting
from openhcs.interop.cellprofiler.runtime.object_measurement_missing_value_policies import MissingObjectMeasurementValuePolicy
from openhcs.interop.cellprofiler.runtime.object_measurement_row_policies import (
    DeclaredDomainCompactMeasuredObjectMeasurementRowPolicy,
)
from openhcs.interop.cellprofiler.settings_binder import (
    coerce_cellprofiler_enum,
)
from openhcs.processing.backends.cellprofiler.shared.field_mixins import (
    SourceOutputImageNamesFieldsMixin,
)


class IntensityDistributionHeatmapMeasurement(Enum):
    """CellProfiler heatmap value families."""

    FRACTION_AT_DISTANCE = "Fraction at Distance"
    MEAN_FRACTION = "Mean Fraction"
    RADIAL_CV = "Radial CV"

    def extract_values(self, radial_arrays, object_values, bin_values):
        if self is IntensityDistributionHeatmapMeasurement.FRACTION_AT_DISTANCE:
            return radial_arrays.fraction_at_distance[object_values, bin_values]
        if self is IntensityDistributionHeatmapMeasurement.MEAN_FRACTION:
            return radial_arrays.mean_pixel_fraction[object_values, bin_values]
        if self is IntensityDistributionHeatmapMeasurement.RADIAL_CV:
            return radial_arrays.radial_cv_by_bin[bin_values, object_values]
        raise ValueError(
            "Unsupported intensity-distribution heatmap measurement "
            f"{self!r}."
        )


@dataclass(frozen=True, kw_only=True)
class BinCountWantsScaledMixin:
    """Shared bin_count, wants_scaled, maximum_radius declarations."""

    bin_count: int
    wants_scaled: bool
    maximum_radius: int


@dataclass(frozen=True, kw_only=True)
class IntensityDistributionBinGroup(BinCountWantsScaledMixin):
    """One radial bin configuration selected by heatmap rows."""


@dataclass(frozen=True, kw_only=True)
class IntensityDistributionHeatmapFields:
    """Shared measurement and colormap fields for intensity-distribution heatmaps."""

    __slots__ = ()

    measurement: IntensityDistributionHeatmapMeasurement
    colormap: str


@dataclass(frozen=True, kw_only=True)
class IntensityDistributionHeatmapGroup(
    SourceOutputImageNamesFieldsMixin,
    IntensityDistributionHeatmapFields,
):
    """One serialized heatmap group, including its conditional image output."""

    object_name: str
    intensity_distribution_bin_group: IntensityDistributionBinGroup
    save_display: bool

    def __post_init__(self) -> None:
        for field_name, value in (
            ("source_image_name", self.source_image_name),
            ("object_name", self.object_name),
            ("output_image_name", self.output_image_name),
        ):
            if not value.strip() or value != value.strip():
                raise ValueError(
                    f"IntensityDistributionHeatmapGroup.{field_name} must be a "
                    "normalized non-empty string."
                )
        if self.intensity_distribution_bin_group.bin_count <= 0:
            raise ValueError(
                "Intensity-distribution heatmap bin_count must be positive."
            )

    @classmethod
    def coerce_tuple(cls, raw: object) -> tuple[IntensityDistributionHeatmapGroup, ...]:
        """Validate a sequence of serialized heatmap groups."""
        if not isinstance(raw, (tuple, list)) or any(
            not isinstance(group, cls) for group in raw
        ):
            raise TypeError(
                "MeasureObjectIntensityDistribution heatmap_groups must contain "
                "only IntensityDistributionHeatmapGroup values."
            )
        return tuple(raw)


class IntensityDistributionSettingSchema(Enum):
    """Exact repeating-group count layout for one CellProfiler revision."""

    def __new__(
        cls,
        revision: int,
        bin_group_count_index: int,
        heatmap_group_count_index: int,
        records_image_group_count: bool,
    ) -> IntensityDistributionSettingSchema:
        member = object.__new__(cls)
        member._value_ = revision
        member.bin_group_count_index = bin_group_count_index
        member.heatmap_group_count_index = heatmap_group_count_index
        member.records_image_group_count = records_image_group_count
        return member

    REVISION_5 = (5, 2, 3, True)
    REVISION_6 = (6, 1, 2, False)

    @classmethod
    def imported_module(
        cls, module: ModuleBlock
    ) -> IntensityDistributionSettingSchema | None:
        """Return the exact serialized schema for an imported module."""
        revision = module.variable_revision_number
        return None if revision is None else cls(revision)

    def declared_bin_group_count(self, hidden_counts: tuple[str, ...]) -> int:
        return int(float(hidden_counts[self.bin_group_count_index]))

    def declared_heatmap_group_count(self, hidden_counts: tuple[str, ...]) -> int:
        return int(float(hidden_counts[self.heatmap_group_count_index]))

    def hidden_count_records(
        self,
        *,
        image_count: int,
        object_count: int,
        bin_count: int,
        heatmap_count: int,
    ) -> tuple[ModuleSetting, ...]:
        counts = (
            (image_count, object_count, bin_count, heatmap_count)
            if self.records_image_group_count
            else (object_count, bin_count, heatmap_count)
        )
        return tuple(ModuleSetting("Hidden", str(count)) for count in counts)


@dataclass(frozen=True, kw_only=True)
class IntensityDistributionHeatmapSourceRelation(
    IntensityDistributionHeatmapFields,
    IntensityDistributionBinGroup,
    ImageOutputSourceRelation,
):
    """Declare the exact source and rendering semantics for one heatmap."""

    relation_key: ClassVar[str] = "intensity_distribution_heatmap_source"


class IntensityDistributionHeatmapObjectRelation(ImageOutputObjectRelation):
    """Declare the exact object-label domain rendered by one heatmap."""

    relation_key: ClassVar[str] = "intensity_distribution_heatmap_object"


@dataclass(slots=True)
class _HeatmapRelationCollector:
    sources: list[IntensityDistributionHeatmapSourceRelation] = field(default_factory=list)
    objects: list[IntensityDistributionHeatmapObjectRelation] = field(default_factory=list)


@dataclass(frozen=True)
class IntensityDistributionHeatmapRuntimeOutput(RuntimeSliceIndexedValue):
    """Runtime heatmap request in compiled image-output order."""

    group: IntensityDistributionHeatmapGroup
    object_labels: ObjectLabelValue

    def project_runtime_slice(
        self, slice_index: int
    ) -> IntensityDistributionHeatmapRuntimeOutput:
        """Project the heatmap object-label domain through its declared axis."""
        return replace(
            self, object_labels=self.object_labels.for_runtime_slice(slice_index)
        )


class _IntensityDistributionHeatmapOutputsRuntimeParameter(KeywordRuntimeParameter):
    """Runtime-bound heatmap requests reconstructed from output relations."""

    parameter_name = "heatmap_outputs"
    annotation_type = tuple[IntensityDistributionHeatmapRuntimeOutput, ...]
    parameter_default = ()


class IntensityDistributionCenterChoice(CellProfilerLiteralEnumMixin, Enum):
    """Nominal CP center choices for radial intensity distribution."""

    def __new__(
        cls, absorbed_value: str, *cellprofiler_literals: str
    ) -> IntensityDistributionCenterChoice:
        return enum_member_with_payload(
            cls,
            absorbed_value,
            payload_attribute="cellprofiler_literals",
            payload=(absorbed_value, *cellprofiler_literals),
        )

    SELF = ("self", "These objects")
    CENTERS_OF_OTHER = ("centers_of_other", "Centers of other objects")
    EDGES_OF_OTHER = ("edges_of_other", "Edges of other objects")


class IntensityDistributionZernikeMode(CellProfilerLiteralEnumMixin, Enum):
    """Nominal CP Zernike output modes for intensity distribution."""

    def __new__(
        cls, absorbed_value: str, *cellprofiler_literals: str
    ) -> IntensityDistributionZernikeMode:
        return enum_member_with_payload(
            cls,
            absorbed_value,
            payload_attribute="cellprofiler_literals",
            payload=(absorbed_value, *cellprofiler_literals),
        )

    NONE = ("none",)
    MAGNITUDES = ("magnitudes", "Magnitudes only")
    MAGNITUDES_AND_PHASE = ("magnitudes_and_phase", "Magnitudes and phase")


def parse_intensity_distribution_zernike_mode(value: str) -> str:
    """Return the absorbed-function Zernike mode literal for a CP setting."""
    return coerce_cellprofiler_enum(IntensityDistributionZernikeMode, value).value


def parse_intensity_distribution_center_choice(value: str) -> str:
    """Return the absorbed-function center-choice literal for a CP setting."""
    return coerce_cellprofiler_enum(IntensityDistributionCenterChoice, value).value


class MeasureObjectIntensityDistributionObjectMeasurementRowPolicy(
    DeclaredDomainCompactMeasuredObjectMeasurementRowPolicy,
):
    """Intensity-distribution rows export CP's compact object row identity."""

    missing_value_policy = (
        MissingObjectMeasurementValuePolicy.ZERO_WITHIN_POSITIVE_EXTENT
    )


@dataclass(frozen=True)
class IndexedRadialDistributionFeature:
    """Identity of one source-qualified radial feature and its bin."""

    feature: RuntimeMeasurementFeature
    source_image_name: str
    bin_index: int
    bin_count: int






CenterChoice = IntensityDistributionCenterChoice


ZernikeMode = IntensityDistributionZernikeMode


@dataclass(frozen=True)
class RadialDistributionArrays:
    """Dense per-object radial intensity-distribution arrays."""

    fraction_at_distance: np.ndarray
    mean_pixel_fraction: np.ndarray
    radial_cv_by_bin: np.ndarray
    object_has_pixels: np.ndarray
    n_bins: int

    @classmethod
    def empty(cls, *, bin_count: int, wants_scaled: bool) -> RadialDistributionArrays:
        n_bins = int(bin_count) if wants_scaled else int(bin_count) + 1
        return cls(
            fraction_at_distance=np.zeros((0, int(bin_count) + 1), dtype=float),
            mean_pixel_fraction=np.zeros((0, int(bin_count) + 1), dtype=float),
            radial_cv_by_bin=np.zeros((n_bins, 0), dtype=float),
            object_has_pixels=np.zeros(0, dtype=bool),
            n_bins=n_bins,
        )

    @classmethod
    def from_components(
        cls,
        *,
        fraction_at_distance: np.ndarray,
        mean_pixel_fraction: np.ndarray,
        radial_cv_by_bin: np.ndarray,
        object_has_pixels: np.ndarray,
        n_bins: int,
    ) -> RadialDistributionArrays:
        return cls(
            fraction_at_distance=fraction_at_distance,
            mean_pixel_fraction=mean_pixel_fraction,
            radial_cv_by_bin=radial_cv_by_bin,
            object_has_pixels=object_has_pixels,
            n_bins=n_bins,
        )






