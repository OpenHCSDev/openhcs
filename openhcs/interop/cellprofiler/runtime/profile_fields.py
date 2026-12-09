"""CellProfiler runtime profile field projection."""

from __future__ import annotations

import numpy as np

from openhcs.core.object_labels.object_label_storage import ObjectLabelStorageStrategy
from openhcs.core.payload.runtime_profile import RuntimeProfileFieldValue
from arraybridge import ArrayGeometry
from openhcs.core.artifacts.specs import ArtifactSpec
from openhcs.core.object_labels.runtime_object_labels import ObjectLabelValue
from openhcs.core.payload.runtime_array_values import runtime_array_operand
from openhcs.core.payload.runtime_image_values import as_runtime_value
from openhcs.core.steps.function_runtime import (
    RuntimeCallableArgument,
)
from openhcs.interop.cellprofiler.runtime.measurement_image_requests import CellProfilerMeasurementImage


def object_label_stage_profile_fields(
    stage: str,
    measurement_image: CellProfilerMeasurementImage,
    object_spec: ArtifactSpec,
    value: ObjectLabelValue,
) -> tuple[tuple[str, RuntimeProfileFieldValue], ...]:
    """Return structured profile fields for object-label values."""
    label_data = value.labels
    domain = value.domain
    return (
        ("stage", stage),
        ("object", object_spec.name),
        ("source_image_name", measurement_image.source_image_name),
        ("reference_domain", measurement_image.reference_domain.name),
        ("value_type", type(value).__name__),
        ("data_type", type(label_data).__name__),
        ("data_shape", _shape_for(label_data)),
        ("domain_scope", domain.scope),
        ("plane_axis", value.plane_axis),
        ("representation", value.representation),
        ("spatial_origin_yx", value.spatial_origin_yx),
        ("source_spatial_shape_yx", value.source_spatial_shape_yx),
        ("source_image_names", value.source_image_names),
        (
            "declared_domain_lengths",
            tuple(len(object_ids) for object_ids in domain.declared_object_id_domains),
        ),
        ("declared_object_count", domain.declared_object_count),
        ("declared_object_ids_count", len(domain.declared_object_ids)),
    )


def dense_label_argument_stage_profile_fields(
    stage: str,
    measurement_image: CellProfilerMeasurementImage,
    object_spec: ArtifactSpec,
    value: RuntimeCallableArgument,
) -> tuple[tuple[str, RuntimeProfileFieldValue], ...]:
    """Return structured profile fields for dense label arrays."""
    data = runtime_array_operand(value)
    return (
        ("stage", stage),
        ("object", object_spec.name),
        ("source_image_name", measurement_image.source_image_name),
        ("reference_domain", measurement_image.reference_domain.name),
        ("value_type", type(value).__name__),
        ("data_type", type(data).__name__),
        ("data_shape", _shape_for(data)),
    )


def _shape_for(value: object) -> tuple[int, ...] | None:
    geometry = ArrayGeometry.from_value(value)
    return None if geometry is None or geometry.ndim == 0 else geometry.shape


def cellprofiler_profile_payload_fields(
    prefix: str,
    value: RuntimeCallableArgument,
) -> dict[str, RuntimeProfileFieldValue]:
    """Return cheap payload shape/size fields for CellProfiler runtime profiling."""
    return as_runtime_value(value).profile_payload_fields(prefix)


def object_label_artifact_profile_fields(
    value: ObjectLabelValue,
) -> dict[str, RuntimeProfileFieldValue]:
    """Return object-label artifact fields for runtime adapter profiling."""
    source_component_metadata = None
    source_component_metadata = value.for_value_object_label_artifact_profile_fields(source_component_metadata)
    domain = value.domain
    return {
        "label_shape": ObjectLabelStorageStrategy.for_value(value).label_shape(value),
        "declared_object_count": domain.declared_object_count,
        "declared_object_ids": len(domain.declared_object_ids),
        "declared_object_id_domains": len(domain.declared_object_id_domains),
        "domain_scope": domain.scope.name,
        "plane_axis": value.plane_axis.name,
        "source_path": value.source_path,
        "source_component_metadata": source_component_metadata,
        "source_image_provenance_plane_count": (
            value.source_image_provenance_planes.count
        ),
    }
