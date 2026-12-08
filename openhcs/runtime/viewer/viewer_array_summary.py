"""Viewer array, shape, and source-spatial payload summaries."""

from __future__ import annotations

from abc import ABC
from dataclasses import dataclass

from pydantic import StrictInt
from python_introspect import JsonObject, JsonScalar
from zmqruntime.viewer_protocol import ViewerSourceSpatialDomainPayload

from openhcs.core.source.source_voxel_spacing import SourceVoxelSpacing
from openhcs.runtime.viewer.viewer_protocol import (
    VIEWER_FIELD_ABSENT,
    ViewerFieldAbsent,
    ViewerProjectionRecord,
)


@dataclass(frozen=True, kw_only=True)
class ViewerArrayStatistics(ViewerProjectionRecord):
    shape: tuple[StrictInt, ...] | ViewerFieldAbsent = VIEWER_FIELD_ABSENT
    dtype: str | ViewerFieldAbsent = VIEWER_FIELD_ABSENT
    size: StrictInt | ViewerFieldAbsent = VIEWER_FIELD_ABSENT
    nonzero_count: StrictInt | ViewerFieldAbsent = VIEWER_FIELD_ABSENT
    min: JsonScalar | ViewerFieldAbsent = VIEWER_FIELD_ABSENT
    max: JsonScalar | ViewerFieldAbsent = VIEWER_FIELD_ABSENT
    nonzero_min_coordinate: tuple[StrictInt, ...] | ViewerFieldAbsent = VIEWER_FIELD_ABSENT
    nonzero_max_coordinate: tuple[StrictInt, ...] | ViewerFieldAbsent = VIEWER_FIELD_ABSENT
    nonzero_example_coordinates: tuple[tuple[StrictInt, ...], ...] | ViewerFieldAbsent = VIEWER_FIELD_ABSENT
    nonzero_coordinate_omission_reason: str | ViewerFieldAbsent = VIEWER_FIELD_ABSENT

    @property
    def known_nonzero_count(self) -> int | None:
        return self.optional(self.nonzero_count)

    def require_positive_shape(self, *, rank: int) -> tuple[int, ...]:
        if self.shape is VIEWER_FIELD_ABSENT:
            raise ValueError("Array evidence requires an explicit shape.")
        if len(self.shape) != rank:
            raise ValueError(f"Array evidence requires exactly {rank} axes.")
        if min(self.shape, default=0) <= 0:
            raise ValueError("Array evidence requires positive axis extents.")
        return self.shape


@dataclass(frozen=True, kw_only=True)
class ViewerShapeCoordinateBounds(ViewerProjectionRecord):
    """The wire result of the original ShapeCoordinateBounds algorithm."""

    min_yx: tuple[float, float]
    max_yx: tuple[float, float]
    coordinate_count: StrictInt


@dataclass(frozen=True, kw_only=True)
class ViewerShapeStatistics(ViewerProjectionRecord):
    item_count: StrictInt | ViewerFieldAbsent = VIEWER_FIELD_ABSENT
    shape_payload_count: StrictInt | ViewerFieldAbsent = VIEWER_FIELD_ABSENT
    missing_source_spatial_shape_count: StrictInt | ViewerFieldAbsent = VIEWER_FIELD_ABSENT
    shape_coordinate_count: StrictInt | ViewerFieldAbsent = VIEWER_FIELD_ABSENT
    shape_out_of_source_bounds_count: StrictInt | ViewerFieldAbsent = VIEWER_FIELD_ABSENT
    shape_coordinate_bounds_yx: ViewerShapeCoordinateBounds | ViewerFieldAbsent = VIEWER_FIELD_ABSENT

    def returned_member_count(self, returned_count: int) -> int:
        return (returned_count if self.shape_payload_count is VIEWER_FIELD_ABSENT
                else self.shape_payload_count)

    def wire_overrides(self) -> JsonObject:
        overrides = super().wire_overrides()
        if self.shape_coordinate_bounds_yx is not VIEWER_FIELD_ABSENT:
            overrides["shape_coordinate_bounds_yx"] = self.shape_coordinate_bounds_yx.to_wire_mapping()
        return overrides


@dataclass(frozen=True, kw_only=True)
class ViewerSourceSpatialSummary(ViewerProjectionRecord):
    source_voxel_spacing: SourceVoxelSpacing | None | ViewerFieldAbsent = VIEWER_FIELD_ABSENT

    spatial_origin_yx: tuple[StrictInt, StrictInt] | None | ViewerFieldAbsent = VIEWER_FIELD_ABSENT
    source_spatial_shape_yx: tuple[StrictInt, StrictInt] | None | ViewerFieldAbsent = VIEWER_FIELD_ABSENT

    @property
    def voxel_spacing(self) -> SourceVoxelSpacing:
        """Retain declared calibration, with unspecified spacing for legacy records."""
        return self.optional(self.source_voxel_spacing) or SourceVoxelSpacing()

    @property
    def source_domain(self) -> ViewerSourceSpatialDomainPayload:
        return ViewerSourceSpatialDomainPayload(
            origin_yx=self.optional(self.spatial_origin_yx),
            source_shape_yx=self.optional(self.source_spatial_shape_yx),
        )

    def require_uncropped_source_shape(self) -> tuple[int, int]:
        domain = self.source_domain
        if domain.origin_yx != (0, 0):
            raise ValueError("Image record requires explicit uncropped pixel placement.")
        return domain.required_source_shape_yx(source_label="image record")


@dataclass(frozen=True, kw_only=True)
class ViewerArrayValueSummary(ViewerArrayStatistics):
    """The original bounded sampler's result, including explicit omission."""

    requested: bool | ViewerFieldAbsent = VIEWER_FIELD_ABSENT
    included: bool | ViewerFieldAbsent = VIEWER_FIELD_ABSENT
    omitted_reason: str | ViewerFieldAbsent = VIEWER_FIELD_ABSENT
    max_array_elements: StrictInt | ViewerFieldAbsent = VIEWER_FIELD_ABSENT
    slice_ranges: tuple[tuple[StrictInt, StrictInt], ...] | ViewerFieldAbsent = VIEWER_FIELD_ABSENT
    requested_slice_ranges: tuple[tuple[StrictInt, StrictInt], ...] | ViewerFieldAbsent = VIEWER_FIELD_ABSENT

    @property
    def protocol_supported(self) -> bool:
        return self.requested is not VIEWER_FIELD_ABSENT

    @property
    def sample_included(self) -> bool:
        return self.included is True

    @property
    def shape_element_count(self) -> int | None:
        shape = self.optional(self.shape)
        if not shape or any(value < 0 for value in shape):
            return None
        count = 1
        for value in shape:
            count *= value
        return count

    def format_rerun_elements(self, prefix: str) -> str:
        """Format the shape element count with ``prefix`` when known."""
        count = self.shape_element_count
        if count is None:
            return ""
        return f"{prefix}{count}"

    def presentation_omission(
        self, *, include_requested: bool | None
    ) -> ViewerArraySampleOmission:
        reason = self.optional(self.omitted_reason)
        if reason is None:
            return NoArraySampleOmission()
        if reason == "max_array_elements_exceeded":
            if include_requested is False and self.max_array_elements == 0:
                return ArrayValuesNotRequestedOmission()
            return MaxArrayElementsExceededOmission()
        return OtherArraySampleOmission(reason=reason)


class ViewerArraySampleOmission(ABC):
    """Nominal presentation omission state for sampled viewer arrays."""

    @property
    def reason_text(self) -> str:
        return ""

    def rerun_hint(self, summary: ViewerArrayValueSummary) -> str:
        del summary
        return ""


@dataclass(frozen=True, slots=True)
class NoArraySampleOmission(ViewerArraySampleOmission):
    """Array values were not omitted."""


@dataclass(frozen=True, slots=True)
class ArrayValuesNotRequestedOmission(ViewerArraySampleOmission):
    """Array values were omitted because the caller did not request them."""

    @property
    def reason_text(self) -> str:
        return " reason=array_values_not_requested"

    def rerun_hint(self, summary: ViewerArrayValueSummary) -> str:
        return " rerun_with=--include-array-values" + summary.format_rerun_elements(
            " --max-array-elements "
        )


@dataclass(frozen=True, slots=True)
class MaxArrayElementsExceededOmission(ViewerArraySampleOmission):
    """Array values exceeded the caller's element cap."""

    @property
    def reason_text(self) -> str:
        return " reason=max_array_elements_exceeded"

    def rerun_hint(self, summary: ViewerArrayValueSummary) -> str:
        return summary.format_rerun_elements(" rerun_max_elements=")


@dataclass(frozen=True, slots=True)
class OtherArraySampleOmission(ViewerArraySampleOmission):
    """Opaque omission reason reported by the viewer server."""

    reason: str

    @property
    def reason_text(self) -> str:
        return f" reason={self.reason}" if self.reason else ""
