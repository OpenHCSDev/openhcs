"""Runtime artifact export expectations and observations."""

from __future__ import annotations

from collections.abc import Mapping
from pathlib import Path, PurePosixPath

from openhcs.core.artifact_store.runtime_artifact_records import StoredRuntimeValue
from openhcs.core.artifact_store.runtime_export_models import (
    RuntimeExportExpectation,
    RuntimeExportObservation,
)
from openhcs.core.artifacts.specs import ArtifactSpec
from openhcs.core.payload.runtime_identifier import normalize_runtime_identifier
from openhcs.core.materialization.core import materialization_is_empty


def runtime_export_failures(
    expectation: RuntimeExportExpectation,
    observation: RuntimeExportObservation,
    runtime_records_by_axis: Mapping[str, tuple[StoredRuntimeValue, ...]],
) -> tuple[str, ...]:
    """Return validation failures for expected runtime artifact exports."""
    failures = list(
        _materialized_artifact_record_failures(
            expectation.output_specs,
            runtime_records_by_axis,
        )
    )
    if expectation.expects_table_files and not observation.table_outputs:
        failures.append("table artifact exports were expected but no table files exist")
    for path in observation.table_outputs:
        if not observation.table_headers_by_path[path]:
            failures.append(f"table output {path} has an empty header")
    if expectation.expects_table_files:
        failures.extend(
            _table_artifact_failures(
                expectation.table_output_specs,
                observation,
                runtime_records_by_axis,
            )
        )
    if expectation.expects_image_files and not observation.image_outputs:
        failures.append("image exports were expected but no image outputs exist")
    failures.extend(
        _file_bundle_failures(
            expectation.file_bundle_output_specs,
            observation,
            runtime_records_by_axis,
        )
    )
    return tuple(failures)


def _runtime_records_for_spec(
    spec: ArtifactSpec,
    runtime_records_by_axis: Mapping[str, tuple[StoredRuntimeValue, ...]],
) -> tuple[StoredRuntimeValue, ...]:
    return tuple(
        record
        for records in runtime_records_by_axis.values()
        for record in records
        if record.key.name == spec.name
        and record.key.artifact_type is spec.artifact_type
    )


def _runtime_records_for_specs(
    output_specs: tuple[ArtifactSpec, ...],
    runtime_records_by_axis: Mapping[str, tuple[StoredRuntimeValue, ...]],
) -> tuple[StoredRuntimeValue, ...]:
    return tuple(
        record
        for spec in output_specs
        for record in _runtime_records_for_spec(spec, runtime_records_by_axis)
    )


def _materialized_artifact_record_failures(
    output_specs: tuple[ArtifactSpec, ...],
    runtime_records_by_axis: Mapping[str, tuple[StoredRuntimeValue, ...]],
) -> tuple[str, ...]:
    return tuple(
        f"produced no runtime record for materialized artifact {spec.name!r} "
        f"({spec.artifact_type.value})"
        for spec in output_specs
        if not _runtime_records_for_spec(spec, runtime_records_by_axis)
    )


def _table_artifact_failures(
    output_specs: tuple[ArtifactSpec, ...],
    observation: RuntimeExportObservation,
    runtime_records_by_axis: Mapping[str, tuple[StoredRuntimeValue, ...]],
) -> tuple[str, ...]:
    failures: list[str] = []
    for record in _runtime_records_for_specs(output_specs, runtime_records_by_axis):
        matching_outputs = observation.matching_table_outputs(record)
        if not matching_outputs:
            failures.append(
                f"axis {record.key.scope.axis_id!r} produced table artifact "
                f"{record.key.name!r} ({record.key.artifact_type.value}) but no "
                "matching table output exists"
            )
            continue
        failures.extend(
            _table_row_count_failures(
                record,
                matching_outputs,
                observation.table_row_counts_by_path,
            )
        )
        failures.extend(
            _table_schema_field_failures(
                record,
                matching_outputs,
                observation.table_headers_by_path,
                observation.table_row_counts_by_path,
            )
        )
    return tuple(failures)


def _file_bundle_failures(
    output_specs: tuple[ArtifactSpec, ...],
    observation: RuntimeExportObservation,
    runtime_records_by_axis: Mapping[str, tuple[StoredRuntimeValue, ...]],
) -> tuple[str, ...]:
    failures: list[str] = []
    for record in _runtime_records_for_specs(output_specs, runtime_records_by_axis):
        payload = record.materialization_payload()
        if type(payload) is not dict:
            failures.append(
                f"materialized file-bundle artifact {record.key.name!r} has "
                f"non-dict payload {type(payload).__name__}"
            )
            continue
        for relative_path in payload:
            normalized = _normalized_bundle_relative_path(relative_path)
            if normalized is None:
                failures.append(
                    f"materialized file-bundle artifact {record.key.name!r} has "
                    f"invalid relative output path {relative_path!r}"
                )
                continue
            if not any(
                _output_path_has_relative_suffix(path, normalized)
                for path in observation.output_files
            ):
                failures.append(
                    f"materialized file-bundle artifact {record.key.name!r} "
                    f"declared missing output path {normalized.as_posix()!r}"
                )
    return tuple(failures)


def _normalized_bundle_relative_path(value: object) -> PurePosixPath | None:
    if not isinstance(value, str) or not value:
        return None
    path = PurePosixPath(value.replace("\\", "/"))
    if path.is_absolute() or str(path) in {"", "."} or ".." in path.parts:
        return None
    return path


def _output_path_has_relative_suffix(path: Path, relative_path: PurePosixPath) -> bool:
    expected_parts = relative_path.parts
    return (
        len(path.parts) >= len(expected_parts)
        and path.parts[-len(expected_parts) :] == expected_parts
    )


def _table_schema_field_failures(
    record: StoredRuntimeValue,
    table_outputs: tuple[Path, ...],
    headers_by_path: Mapping[Path, tuple[str, ...]],
    row_counts_by_path: Mapping[Path, int],
) -> tuple[str, ...]:
    expected_fields = record.key.artifact_type.expected_table_schema_fields(record)
    if not expected_fields:
        return ()

    failures: list[str] = []
    for path in table_outputs:
        if row_counts_by_path[path] == 0:
            continue
        missing_fields = _missing_schema_fields(
            headers_by_path[path],
            expected_fields,
        )
        if missing_fields:
            failures.append(
                f"table output {path} for artifact {record.key.name!r} is "
                f"missing schema fields {missing_fields!r}"
            )
    return tuple(failures)


def _table_row_count_failures(
    record: StoredRuntimeValue,
    table_outputs: tuple[Path, ...],
    row_counts_by_path: Mapping[Path, int],
) -> tuple[str, ...]:
    if materialization_is_empty(record.materialization_payload()):
        return ()
    return tuple(
        f"table output {path} has no data rows"
        for path in table_outputs
        if row_counts_by_path[path] == 0
    )


def _missing_schema_fields(
    header: tuple[str, ...],
    expected_fields: tuple[str, ...],
) -> tuple[str, ...]:
    normalized_header = {normalize_runtime_identifier(field) for field in header}
    return tuple(
        field
        for field in expected_fields
        if normalize_runtime_identifier(field) not in normalized_header
    )
