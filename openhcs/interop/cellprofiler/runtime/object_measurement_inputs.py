from __future__ import annotations

from collections.abc import Hashable, Sequence
from dataclasses import dataclass

from openhcs.core.artifacts.specs import ArtifactSpec
from openhcs.core.callable.object_label_execution_modes import ObjectLabelInputExecutionMode
from openhcs.core.payload.aligned_image_execution_modes import ImagePayloadExecutionMode
from openhcs.core.payload.runtime_image_values import ImagePayload
from openhcs.core.payload.runtime_profile import RuntimeProfileTimer
from openhcs.core.payload.runtime_slice_projection import RuntimeSliceProjection
from openhcs.core.steps.function_runtime import RuntimeCallableArgument
from openhcs.interop.cellprofiler.runtime.adapter import CellProfilerRuntimeAdapter
from openhcs.interop.cellprofiler.runtime.measurement_image_requests import CellProfilerMeasurementImage
from openhcs.interop.cellprofiler.runtime.profile_fields import (
    dense_label_argument_stage_profile_fields,
    object_label_stage_profile_fields,
)
from openhcs.interop.cellprofiler.runtime.runtime_profile import (
    CellProfilerRuntimeProfileEvent,
    CellProfilerRuntimeProfileLogger,
)


def object_measurement_runtime_inputs(
    *,
    object_label_execution: type[ObjectLabelInputExecutionMode],
    measurement_image: CellProfilerMeasurementImage,
    object_spec: ArtifactSpec,
    label_payload: RuntimeCallableArgument,
    adapter: CellProfilerRuntimeAdapter,
) -> tuple[
    CellProfilerMeasurementImage,
    RuntimeCallableArgument,
    RuntimeCallableArgument,
    ImagePayloadExecutionMode,
    tuple[CellProfilerRuntimeProfileEvent, ...],
    float,
    float,
]:
    """Prepare image, labels, payload, and execution mode for object measurement."""
    profile_enabled = CellProfilerRuntimeProfileLogger.enabled()
    profile_events: list[CellProfilerRuntimeProfileEvent] = []
    label_payload_timer = RuntimeProfileTimer.start()
    prepared_labels = measurement_image.prepare_object_labels(
        label_payload,
        plane_projector=adapter,
    )
    if profile_enabled:
        profile_events.append(
            object_label_stage_event(
                "raw",
                measurement_image,
                object_spec,
                prepared_labels.source_projected_payload,
            )
        )
        profile_events.append(
            dense_label_stage_event(
                "measurement_image",
                measurement_image,
                object_spec,
                prepared_labels.source_projected_labels,
            )
        )
    label_payload_seconds = label_payload_timer.elapsed()

    label_align_timer = RuntimeProfileTimer.start()
    if profile_enabled:
        profile_events.append(
            dense_label_stage_event(
                "source_projected_labels",
                measurement_image,
                object_spec,
                prepared_labels.source_projected_labels,
            )
        )
    aligned_measurement_image = prepared_labels.aligned_source
    if not isinstance(aligned_measurement_image, CellProfilerMeasurementImage):
        raise TypeError(
            "CellProfiler object measurement preparation must preserve "
            "CellProfilerMeasurementImage, got "
            f"{type(aligned_measurement_image).__name__}."
        )
    measurement_labels = prepared_labels.measurement_labels
    if profile_enabled:
        profile_events.append(
            dense_label_stage_event(
                "final_labels",
                measurement_image,
                object_spec,
                measurement_labels,
            )
        )
    completion_label_payload = prepared_labels.completion_payload
    if profile_enabled:
        profile_events.append(
            object_label_stage_event(
                "completion_payload",
                measurement_image,
                object_spec,
                completion_label_payload,
            )
        )
    execution_policy = object_label_execution
    semantic_label_payload = execution_policy.semantic_label_payload(
        prepared_labels.source_projected_payload,
        completion_label_payload,
    )
    executable_labels = semantic_label_payload
    if profile_enabled:
        profile_events.append(
            dense_label_stage_event(
                "executable_labels",
                measurement_image,
                object_spec,
                executable_labels,
            )
        )
    label_align_seconds = label_align_timer.elapsed()
    execution_mode = execution_policy.image_execution_mode(
        semantic_label_payload,
        measurement_image.execution_mode,
        runtime_slice_count=len(
            RuntimeSliceProjection.alignment_slices(aligned_measurement_image.payload)
        ),
    )
    return (
        aligned_measurement_image,
        executable_labels,
        completion_label_payload,
        execution_mode,
        tuple(profile_events),
        label_payload_seconds,
        label_align_seconds,
    )


def object_measurement_batch_group_key(
    *,
    object_spec: ArtifactSpec,
    labels: RuntimeCallableArgument,
) -> tuple[Hashable, ...] | None:
    """Return a batch key only for labels with explicit object-label semantics."""
    return ImagePayload.of(labels).object_measurement_batch_group_key(object_spec)


def object_label_stage_event(
    stage: str,
    measurement_image: CellProfilerMeasurementImage,
    object_spec: ArtifactSpec,
    value: RuntimeCallableArgument,
) -> CellProfilerRuntimeProfileEvent:
    return CellProfilerRuntimeProfileEvent(
        "cp_per_object_label_stage",
        0.0,
        object_label_stage_profile_fields(
            stage,
            measurement_image,
            object_spec,
            value,
        ),
    )


def dense_label_stage_event(
    stage: str,
    measurement_image: CellProfilerMeasurementImage,
    object_spec: ArtifactSpec,
    value: RuntimeCallableArgument,
) -> CellProfilerRuntimeProfileEvent:
    return CellProfilerRuntimeProfileEvent(
        "cp_per_object_label_stage",
        0.0,
        dense_label_argument_stage_profile_fields(
            stage,
            measurement_image,
            object_spec,
            value,
        ),
    )


@dataclass(frozen=True, slots=True)
class CellProfilerRuntimeProfiler:
    """Module/function-scoped profile event writer."""

    module_name: str
    function_name: str

    def record(
        self, event: str, elapsed: float, **fields: RuntimeCallableArgument
    ) -> None:
        CellProfilerRuntimeProfileLogger.log_module_profile(
            event,
            elapsed,
            module=self.module_name,
            function=self.function_name,
            **fields,
        )

    def record_events(
        self,
        events: Sequence[CellProfilerRuntimeProfileEvent],
    ) -> None:
        for event in events:
            self.record(event.name, event.elapsed, **dict(event.fields))
