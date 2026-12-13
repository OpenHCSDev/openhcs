from __future__ import annotations

from dataclasses import dataclass, replace
from typing import Annotated, ClassVar, NamedTuple

import numpy as np
from arraypipe.measurements.concatenated_columnar_rows import ConcatenatedColumnarRows
from arraypipe.measurements.measurement_row_materialization import DataclassMeasurementColumnarRows
from arraypipe.measurements.runtime_measurements import (
    MeasurementRowAxisField,
    MeasurementRowValueField,
)
from arraypipe.object_labels.object_label_storage import object_label_dense_array
from arraypipe.object_labels.runtime_object_labels import ObjectLabelValue
from arraypipe.object_labels.runtime_relationships import DirectedObjectRelationshipPayload
from arraypipe.payload.payload_axes import ColourSampleAxisSpec
from arraypipe.payload.runtime_array_values import RuntimeArrayData
from arraypipe.payload.runtime_output_matching import RuntimeOutputBundle

from openhcs.interop.cellprofiler.image_normalization import normalize_cellprofiler_image_payload
from openhcs.interop.cellprofiler.runtime.field_derived_measurement_features import MeasurementFeatureRecord
from openhcs.processing.backends.cellprofiler.segmentation.tracking_display import (
    TrackingDisplayMode,
    TrackingImageDisplayStrategy,
)

TrackingObjectFrameKey = tuple[int, int]


@dataclass(frozen=True, kw_only=True)
class TrackingMeasurementRecord(MeasurementFeatureRecord):
    """Shared TrackObjects measurement value-field, slice, and scale metadata."""

    measurement_value_field: ClassVar[MeasurementRowValueField] = (
        MeasurementRowValueField.MEASUREMENT_VALUE
    )
    slice_index: Annotated[int, MeasurementRowAxisField.SLICE_INDEX]
    scale: Annotated[int, MeasurementRowAxisField.SCALE]


@dataclass(frozen=True, kw_only=True)
class TrackingObjectLifetimeFields:
    """Shared integrated distance and lifetime fields for tracked objects."""

    __slots__ = ()
    integrated_distance: float
    lifetime: int


@dataclass(frozen=True, slots=True, kw_only=True)
class TrackingObjectMeasurement(
    TrackingObjectLifetimeFields,
    TrackingMeasurementRecord,
):
    """Raw TrackObjects measurements before CP row projection."""

    object_label: Annotated[int, MeasurementRowAxisField.OBJECT_LABEL]
    displacement: float
    distance_traveled: float
    final_age: float
    label: int
    linearity: float
    parent_image_number: int
    parent_object_number: int
    trajectory_x: float
    trajectory_y: float


@dataclass(frozen=True, slots=True, kw_only=True)
class TrackingImageMeasurement(TrackingMeasurementRecord):
    """Raw TrackObjects image-level count measurements."""

    new_object_count: int
    lost_object_count: int
    split_object_count: int
    merged_object_count: int


class TrackingFrameResult(NamedTuple):
    """Completed frame measurements and their shared label-centroid domain."""

    slice_index: int
    object_rows: list[TrackingObjectMeasurement]
    new_object_count: int
    lost_object_count: int
    split_count: int
    merge_count: int
    centers: tuple[np.ndarray, np.ndarray]


TrackingFrameResults = list[TrackingFrameResult]


@dataclass(frozen=True, slots=True)
class TrackObjectsResult(RuntimeOutputBundle):
    """Nominal TrackObjects result with its temporal CP relationship."""

    output_image: RuntimeArrayData
    parent_relationship: DirectedObjectRelationshipPayload
    tracking_measurements: ConcatenatedColumnarRows

    @classmethod
    def from_frames(
        cls,
        *,
        image: RuntimeArrayData,
        labels: ObjectLabelValue,
        frame_results: TrackingFrameResults,
        measurement_scale: int,
        parent_relationship: DirectedObjectRelationshipPayload,
        save_color_coded_image: bool,
        display_mode: TrackingDisplayMode,
    ) -> TrackObjectsResult:
        """Assemble the image and measurement ABI from completed tracking frames."""
        _apply_final_age_measurements(frame_results)
        object_measurements = []
        image_measurements = []
        for frame_result in frame_results:
            object_measurements.extend(frame_result.object_rows)
            image_measurements.append(
                TrackingImageMeasurement(
                    slice_index=frame_result.slice_index,
                    scale=measurement_scale,
                    new_object_count=frame_result.new_object_count,
                    lost_object_count=frame_result.lost_object_count,
                    split_object_count=frame_result.split_count,
                    merged_object_count=frame_result.merge_count,
                )
            )
        if np.asarray(image).ndim != 3:
            raise ValueError("TrackObjects requires a declared 3-D timepoint stack.")
        output_image = image
        if save_color_coded_image:
            display = TrackingImageDisplayStrategy.for_enum_member(display_mode)
            rendered = np.stack(
                tuple(
                    display.render_frame(
                        frame,
                        np.array(
                            [row.label for row in frame_result.object_rows],
                            dtype=np.int64,
                        ),
                        frame_result.centers,
                    )
                    for frame, frame_result in zip(
                        _label_frames(labels), frame_results, strict=True
                    )
                )
            )
            normalized = normalize_cellprofiler_image_payload(rendered)
            metadata = normalized.metadata.with_axis(ColourSampleAxisSpec(), -1).with_source_context_from(labels.metadata)
            output_image = metadata.payload_with(normalized.data, None)
        return cls(
            output_image=output_image,
            parent_relationship=parent_relationship,
            tracking_measurements=ConcatenatedColumnarRows(
                (
                    DataclassMeasurementColumnarRows(
                        tuple(object_measurements), row_type=TrackingObjectMeasurement
                    ),
                    DataclassMeasurementColumnarRows(
                        tuple(image_measurements), row_type=TrackingImageMeasurement
                    ),
                )
            ),
        )

    def as_runtime_tuple(
        self,
    ) -> tuple[
        RuntimeArrayData,
        DirectedObjectRelationshipPayload,
        ConcatenatedColumnarRows,
    ]:
        """Lower to the canonical image, relationship, and measurement ABI."""

        return (
            self.output_image,
            self.parent_relationship,
            self.tracking_measurements,
        )


def _label_frames(labels: ObjectLabelValue) -> np.ndarray:
    if not isinstance(labels, ObjectLabelValue):
        raise TypeError("TrackObjects requires a nominal ObjectLabelValue input.")
    plane_count = labels.declared_plane_count()
    if plane_count is None:
        raise ValueError(
            "TrackObjects requires object labels with a declared plane domain."
        )
    label_array = object_label_dense_array(labels, dtype=np.int32)
    if label_array.ndim != 3 or label_array.shape[0] != plane_count:
        raise ValueError(
            "TrackObjects requires one dense 2-D label plane per declared timepoint; "
            f"got shape {label_array.shape!r} for {plane_count} planes."
        )
    return label_array


@dataclass(frozen=True, kw_only=True)
class _TrackingObjectState(TrackingObjectLifetimeFields):
    origin: tuple[float, float]
    previous: tuple[float, float]


def _tracking_object_rows(
    centers: tuple[np.ndarray, np.ndarray],
    *,
    slice_index: int,
    measurement_scale: int,
    track_labels: np.ndarray,
    parent_object_numbers: np.ndarray,
    parent_image_numbers: np.ndarray,
    previous_object_states: dict[int, _TrackingObjectState],
) -> list[TrackingObjectMeasurement]:
    y_centers, x_centers = centers
    next_object_states: dict[int, _TrackingObjectState] = {}
    rows: list[TrackingObjectMeasurement] = []
    for object_index, track_label in enumerate(track_labels):
        object_number = object_index + 1
        track_id = int(track_label)
        y = float(y_centers[object_index])
        x = float(x_centers[object_index])
        parent_object_number = int(parent_object_numbers[object_index])
        previous_state = (
            previous_object_states.get(parent_object_number)
            if parent_object_number > 0
            else None
        )
        if previous_state is None:
            origin = (y, x)
            previous = (y, x)
            integrated_distance = 0.0
            lifetime = 1
        else:
            origin = previous_state.origin
            previous = previous_state.previous
            integrated_distance = previous_state.integrated_distance
            lifetime = previous_state.lifetime + 1
        trajectory_y = y - float(previous[0])
        trajectory_x = x - float(previous[1])
        distance_traveled = float(np.hypot(trajectory_y, trajectory_x))
        integrated_distance += distance_traveled
        displacement = float(np.hypot(y - float(origin[0]), x - float(origin[1])))
        linearity = (
            displacement / integrated_distance
            if integrated_distance > 0.0
            else float("nan")
        )
        next_object_states[object_number] = _TrackingObjectState(
            origin=origin,
            previous=(y, x),
            integrated_distance=integrated_distance,
            lifetime=lifetime,
        )
        rows.append(
            TrackingObjectMeasurement(
                slice_index=slice_index,
                object_label=object_number,
                scale=measurement_scale,
                displacement=displacement,
                distance_traveled=distance_traveled,
                final_age=float("nan"),
                integrated_distance=integrated_distance,
                label=track_id,
                lifetime=lifetime,
                linearity=linearity,
                parent_image_number=int(parent_image_numbers[object_index]),
                parent_object_number=int(parent_object_numbers[object_index]),
                trajectory_x=trajectory_x,
                trajectory_y=trajectory_y,
            )
        )
    previous_object_states.clear()
    previous_object_states.update(next_object_states)
    return rows


def _apply_final_age_measurements(frame_results: TrackingFrameResults) -> None:
    labels_by_frame: dict[int, set[int]] = {}
    object_values: dict[TrackingObjectFrameKey, tuple[int, int]] = {}
    final_age_slots: dict[
        TrackingObjectFrameKey, tuple[list[TrackingObjectMeasurement], int]
    ] = {}
    for frame_result in frame_results:
        slice_index = frame_result.slice_index
        for row_index, measurement in enumerate(frame_result.object_rows):
            object_label = measurement.object_label
            key = (slice_index, object_label)
            track_label = int(float(measurement.label))
            labels_by_frame.setdefault(slice_index, set()).add(track_label)
            object_values[key] = (track_label, int(measurement.lifetime))
            final_age_slots[key] = (frame_result.object_rows, row_index)
    last_slice_index = frame_results[-1].slice_index if frame_results else 0
    for (slice_index, object_label), (track_label, lifetime) in object_values.items():
        next_labels = labels_by_frame.get(slice_index + 1, set())
        if slice_index != last_slice_index and track_label in next_labels:
            continue
        rows, row_index = final_age_slots[slice_index, object_label]
        rows[row_index] = replace(rows[row_index], final_age=int(lifetime))
