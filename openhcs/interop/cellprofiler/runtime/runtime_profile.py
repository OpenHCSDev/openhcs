"""Runtime profiling helpers for CellProfiler integration."""

from __future__ import annotations

from collections.abc import Callable, Mapping
from dataclasses import dataclass
import logging

from arraypipe.array_artifacts.payload_kinds import ObjectLabelsArtifactType
from arraypipe.object_labels.runtime_object_labels import ObjectLabelValue
from arraypipe.payload.runtime_profile import (
    RuntimeProfileFieldValue,
    RuntimeProfileLogger,
)

from arraypipe.artifacts.kinds import ArtifactType
from openhcs.interop.cellprofiler.runtime.profile_fields import (
    object_label_artifact_profile_fields,
)

logger = logging.getLogger(__name__)


@dataclass(frozen=True, slots=True)
class CellProfilerRuntimeProfileEvent:
    """Deferred profile event with explicit structured fields."""

    name: str
    elapsed: float
    fields: tuple[tuple[str, RuntimeProfileFieldValue], ...] = ()


def runtime_profile_enabled() -> bool:
    """Return whether CellProfiler runtime profile events will be emitted."""
    return RuntimeProfileLogger.enabled()


def log_module_profile(
    label: str,
    seconds: float,
    **fields: RuntimeProfileFieldValue,
) -> None:
    RuntimeProfileLogger.log(logger, label, seconds, **fields)


def log_module_profile_deferred(
    label: str,
    seconds: float,
    fields: Callable[[], Mapping[str, RuntimeProfileFieldValue]],
) -> None:
    """Emit a profile event whose fields are only built when profiling is on."""
    if not runtime_profile_enabled():
        return
    log_module_profile(label, seconds, **dict(fields()))


def log_label_batch_profile(
    label: str,
    seconds: float,
    *,
    feature_name: str,
    count: int | None = None,
) -> None:
    fields: dict[str, RuntimeProfileFieldValue] = {"feature": feature_name}
    if count is not None:
        fields["count"] = count
    log_module_profile(label, seconds, **fields)


def log_artifact_profile(
    label: str,
    seconds: float,
    *,
    artifact_name: str,
    kind: ArtifactType | str | None = None,
    payload_type: str | None = None,
    group_key: str | None = None,
    extra_fields: Mapping[str, RuntimeProfileFieldValue] | None = None,
) -> None:
    fields: dict[str, RuntimeProfileFieldValue] = {"artifact": artifact_name}
    if kind is not None:
        fields["kind"] = ArtifactType.coerce(kind).value
    if payload_type is not None:
        fields["payload_type"] = payload_type
    if group_key is not None:
        fields["group_key"] = group_key
    if extra_fields:
        fields.update(extra_fields)
    log_module_profile(label, seconds, **fields)


def log_measurement_artifact_profile(
    label: str,
    seconds: float,
    *,
    artifact_name: str,
    object_name: str | None = None,
    fields_declared: bool | None = None,
) -> None:
    fields: dict[str, RuntimeProfileFieldValue] = {"artifact": artifact_name}
    if object_name is not None:
        fields["object"] = object_name
    if fields_declared is not None:
        fields["fields"] = fields_declared
    log_module_profile(label, seconds, **fields)


def log_object_label_artifact_profile(
    label: str,
    seconds: float,
    *,
    artifact_name: str,
    payload_type: str,
    labels: ObjectLabelValue,
) -> None:
    log_module_profile_deferred(
        label,
        seconds,
        lambda: {
            "artifact": artifact_name,
            "kind": ObjectLabelsArtifactType.value,
            "payload_type": payload_type,
            **object_label_artifact_profile_fields(labels),
        },
    )
