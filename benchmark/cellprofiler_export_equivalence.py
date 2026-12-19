"""Semantic parity checks for CellProfiler SQLite and CPA exports."""

from __future__ import annotations

from contextlib import closing
import sqlite3
from collections import Counter
from collections.abc import Mapping, Sequence
from pathlib import Path

from arraypipe.materialization.runtime_export_models import RuntimeExportObservation
from arraypipe.equivalence.policy import RuntimeEquivalencePolicy
from arraypipe.measurements.runtime_measurements import (
    MeasurementScope,
    MeasurementSubject,
)
from arraypipe.payload.runtime_identifier import normalize_runtime_identifier
from arraypipe.payload.runtime_tabular_values import FieldSpec

from benchmark.native_measurement_facts import retained_native_measurement_snapshot

from benchmark.equivalence.comparison import (
    runtime_image_differences,
    runtime_table_differences,
)
from benchmark.equivalence.outputs import RuntimeOutputSnapshot
from benchmark.equivalence.report import (
    RuntimeEquivalenceDifference,
    RuntimeEquivalenceDifferenceKind,
    RuntimeEquivalenceReport,
)
from benchmark.equivalence.table_snapshots import (
    RuntimeTableSnapshot,
)
from benchmark.equivalence.measurement_rows import RuntimeSampleNumberOffset
from benchmark.equivalence.runtime import (
    RuntimeMeasurementSnapshot,
    RuntimeMeasurementSnapshotCachePayload,
    runtime_measurement_equivalence,
)
from openhcs.interop.cellprofiler.analyst_export_channel_specs import CPAPropertyName
from openhcs.interop.cellprofiler.analyst_projection import (
    CellProfilerRelationshipProjectionName,
    CPAExperimentPropertyColumn,
)
from openhcs.interop.cellprofiler.database_column_dialect import CellProfilerDatabaseColumnDialect
from openhcs.interop.cellprofiler.database_column_mapping import CellProfilerExperimentProjectionField


def cellprofiler_database_export_equivalence(
    reference_output_root: Path,
    candidate_exports: RuntimeExportObservation,
    *,
    policy: RuntimeEquivalencePolicy,
    execution_axis_id: str | None = None,
    native_measurement_cache_root: Path | None = None,
    native_reference_report_sha256: str | None = None,
    production_source_commit: str | None = None,
    candidate_measurement_payloads: (
        Mapping[Path, RuntimeMeasurementSnapshotCachePayload] | None
    ) = None,
) -> RuntimeEquivalenceReport:
    """Compare SQLite databases and CPA properties emitted by CellProfiler."""

    reference_root = Path(reference_output_root)
    reference_properties = tuple(sorted(reference_root.rglob("*.properties")))
    candidate_properties = _outputs_with_suffix(candidate_exports, ".properties")
    reference_databases = _declared_sqlite_paths(
        tuple(sorted(reference_root.rglob("*.db"))), reference_properties
    )
    candidate_databases = _declared_sqlite_paths(
        _outputs_with_suffix(candidate_exports, ".db"), candidate_properties
    )
    reference_workspaces = tuple(sorted(reference_root.rglob("*.workspace")))
    candidate_workspaces = _outputs_with_suffix(candidate_exports, ".workspace")
    reports = (
        _sqlite_export_equivalence(
            reference_databases,
            candidate_databases,
            _declared_sqlite_table_subjects(reference_properties),
            _declared_sqlite_table_subjects(candidate_properties),
            policy,
            candidate_image_numbers_by_path=(
                None
                if execution_axis_id is None
                else candidate_exports.outputs.sample_numbers_by_export_path
            ),
            execution_axis_id=execution_axis_id,
            native_measurement_cache_root=native_measurement_cache_root,
            native_reference_report_sha256=native_reference_report_sha256,
            production_source_commit=production_source_commit,
            candidate_measurement_payloads=candidate_measurement_payloads,
        ),
        _workspace_export_equivalence(reference_workspaces, candidate_workspaces),
        _properties_export_equivalence(reference_properties, candidate_properties),
    )
    return RuntimeEquivalenceReport(
        tuple(difference for report in reports for difference in report.differences),
        frozenset(path for report in reports for path in report.compared_output_files),
    )


def cellprofiler_native_shard_equivalence(
    reference_output_root: Path,
    shard_output_roots: Sequence[Path],
    *,
    policy: RuntimeEquivalencePolicy,
) -> RuntimeEquivalenceReport:
    """Prove disjoint native jobs reproduce one whole-plate native export.

    The CPA properties declare the image/object tables whose rows partition
    across jobs. All other tables must agree independently in every shard.
    """

    reference_root = Path(reference_output_root)
    shard_roots = tuple(Path(root) for root in shard_output_roots)
    if len(shard_roots) < 2 or len(set(shard_roots)) != len(shard_roots):
        raise ValueError("Native shard comparison requires distinct shard roots.")
    reference_images = RuntimeOutputSnapshot.from_output_root(reference_root).images
    shard_images = tuple(
        image
        for root in shard_roots
        for image in RuntimeOutputSnapshot.from_output_root(root).images
    )
    differences: list[RuntimeEquivalenceDifference] = []
    reference_image_names = Counter(image.path.name for image in reference_images)
    shard_image_names = Counter(image.path.name for image in shard_images)
    if reference_image_names != shard_image_names:
        differences.append(
            RuntimeEquivalenceDifference(
                RuntimeEquivalenceDifferenceKind.IMAGE_COUNT,
                "Native shard image names or multiplicities differ from the "
                f"whole-plate run: reference={dict(reference_image_names)!r}, "
                f"shards={dict(shard_image_names)!r}",
            )
        )
    differences.extend(
        runtime_image_differences(reference_images, shard_images, policy)
    )

    reference_file_names = Counter(
        path.name for path in reference_root.rglob("*") if path.is_file()
    )
    reference_non_image_names = Counter(
        {
            name: count
            for name, count in reference_file_names.items()
            if name not in reference_image_names
        }
    )
    for root in shard_roots:
        shard_file_names = Counter(
            path.name for path in root.rglob("*") if path.is_file()
        )
        unexpected = shard_file_names - reference_file_names
        missing_non_images = reference_non_image_names - shard_file_names
        if unexpected or missing_non_images:
            differences.append(
                RuntimeEquivalenceDifference(
                    RuntimeEquivalenceDifferenceKind.TABLE_COUNT,
                    f"Native shard {root} has unexpected files or lacks declared "
                    f"non-image exports: unexpected={dict(unexpected)!r}, "
                    f"missing={dict(missing_non_images)!r}.",
                )
            )

    reference_properties = tuple(sorted(reference_root.rglob("*.properties")))
    reference_databases = _declared_sqlite_paths(
        tuple(sorted(reference_root.rglob("*.db"))), reference_properties
    )
    _, reference_by_name, _ = _named_output_differences(
        reference_databases, reference_databases, output_label="SQLite database"
    )
    reference_subjects = _declared_sqlite_table_subjects(reference_properties)
    partitioned_tables = _declared_sqlite_partition_tables(reference_properties)
    shard_databases: list[Mapping[str, Path]] = []
    for root in shard_roots:
        shard_properties = tuple(sorted(root.rglob("*.properties")))
        differences.extend(
            _properties_export_equivalence(
                reference_properties, shard_properties
            ).differences
        )
        differences.extend(
            _workspace_export_equivalence(
                tuple(sorted(reference_root.rglob("*.workspace"))),
                tuple(sorted(root.rglob("*.workspace"))),
            ).differences
        )
        shard_subjects = _declared_sqlite_table_subjects(shard_properties)
        if shard_subjects != reference_subjects:
            differences.append(
                RuntimeEquivalenceDifference(
                    RuntimeEquivalenceDifferenceKind.TABLE_SCHEMA,
                    f"Native shard {root} declares different CPA table subjects.",
                )
            )
        _, _, by_name = _named_output_differences(
            reference_databases,
            _declared_sqlite_paths(tuple(sorted(root.rglob("*.db"))), shard_properties),
            output_label="SQLite database",
        )
        if set(by_name) != set(reference_by_name):
            differences.append(
                RuntimeEquivalenceDifference(
                    RuntimeEquivalenceDifferenceKind.TABLE_COUNT,
                    f"Native shard {root} SQLite database names differ from "
                    "the whole-plate run.",
                )
            )
        shard_databases.append(by_name)

    for name, reference_path in reference_by_name.items():
        if not all(name in by_name for by_name in shard_databases):
            continue
        differences.extend(
            _native_sqlite_shard_differences(
                reference_path,
                tuple(by_name[name] for by_name in shard_databases),
                reference_subjects.get(name, {}),
                partitioned_tables.get(name, frozenset()),
                policy,
            )
        )
    return RuntimeEquivalenceReport(tuple(differences))


def _native_sqlite_shard_differences(
    reference_path: Path,
    shard_paths: tuple[Path, ...],
    subjects: Mapping[str, MeasurementSubject],
    partitioned_table_names: frozenset[str],
    policy: RuntimeEquivalencePolicy,
) -> tuple[RuntimeEquivalenceDifference, ...]:
    reference_tables = _sqlite_tables(reference_path, subjects, policy)
    shard_tables = tuple(_sqlite_tables(path, subjects, policy) for path in shard_paths)
    differences: list[RuntimeEquivalenceDifference] = []
    measurement_candidates: list[list[RuntimeTableSnapshot]] = [
        [] for _ in shard_tables
    ]
    for shard_path, tables in zip(shard_paths, shard_tables, strict=True):
        if set(tables) != set(reference_tables):
            differences.append(
                RuntimeEquivalenceDifference(
                    RuntimeEquivalenceDifferenceKind.TABLE_SCHEMA,
                    f"Native shard {shard_path} table names differ from "
                    f"{reference_path}.",
                )
            )
    for name, (reference_schema, reference_table) in reference_tables.items():
        if not all(name in tables for tables in shard_tables):
            continue
        tables = tuple(table[name] for table in shard_tables)
        if any(schema != reference_schema for schema, _ in tables):
            differences.append(
                RuntimeEquivalenceDifference(
                    RuntimeEquivalenceDifferenceKind.TABLE_SCHEMA,
                    f"Native shard table {name!r} schema differs from "
                    f"{reference_path}.",
                )
            )
            continue
        subject = subjects.get(name)
        if name in partitioned_table_names:
            merged = RuntimeTableSnapshot(
                path=reference_table.path,
                header=reference_table.header,
                rows=tuple(row for _, table in tables for row in table.rows),
                column_context=reference_table.column_context,
            )
            candidates = (merged,)
        else:
            candidates = tuple(table for _, table in tables)
        if subject is not None:
            for index, cohort in enumerate(measurement_candidates):
                cohort.append(
                    candidates[0] if len(candidates) == 1 else candidates[index]
                )
        for candidate in candidates:
            differences.extend(
                RuntimeEquivalenceDifference(
                    difference.kind,
                    f"Native shard table {name!r}: {difference.message}",
                )
                for difference in _sqlite_table_value_differences(
                    reference_table,
                    candidate,
                    policy,
                    measurement_subject=subject,
                )
            )
    reference_measurements = tuple(
        table for name, (_, table) in reference_tables.items() if name in subjects
    )
    if reference_measurements:
        for cohort in measurement_candidates:
            differences.extend(
                _sqlite_measurement_cohort_differences(
                    reference_measurements, tuple(cohort), policy
                )
            )
    return tuple(differences)


def _outputs_with_suffix(
    exports: RuntimeExportObservation,
    suffix: str,
) -> tuple[Path, ...]:
    return tuple(path for path in exports.output_files if path.suffix.lower() == suffix)


def _declared_sqlite_paths(
    database_paths: Sequence[Path],
    properties_paths: Sequence[Path],
) -> tuple[Path, ...]:
    if not properties_paths:
        return tuple(database_paths)
    declared_names = frozenset(
        Path(properties[CPAPropertyName.SQLITE_FILE.value]).name
        for path in properties_paths
        for properties in (_read_cpa_properties(path),)
    )
    return tuple(path for path in database_paths if path.name in declared_names)


def _sqlite_export_equivalence(
    reference_paths: Sequence[Path],
    candidate_paths: Sequence[Path],
    reference_subjects: Mapping[str, Mapping[str, MeasurementSubject]],
    candidate_subjects: Mapping[str, Mapping[str, MeasurementSubject]],
    policy: RuntimeEquivalencePolicy,
    *,
    candidate_image_numbers_by_path: (
        Mapping[Path, Mapping[str, tuple[int, ...]]] | None
    ) = None,
    execution_axis_id: str | None = None,
    native_measurement_cache_root: Path | None = None,
    native_reference_report_sha256: str | None = None,
    production_source_commit: str | None = None,
    candidate_measurement_payloads: (
        Mapping[Path, RuntimeMeasurementSnapshotCachePayload] | None
    ) = None,
) -> RuntimeEquivalenceReport:
    differences, reference_by_name, candidate_by_name = _named_output_differences(
        reference_paths,
        candidate_paths,
        output_label="SQLite database",
    )
    compared_paths: set[Path] = set()
    for name in sorted(reference_by_name.keys() & candidate_by_name.keys()):
        differences.extend(
            _sqlite_database_differences(
                reference_by_name[name],
                candidate_by_name[name],
                reference_subjects.get(name, {}),
                candidate_subjects.get(name, {}),
                policy,
                candidate_image_numbers=(
                    None
                    if candidate_image_numbers_by_path is None
                    else candidate_image_numbers_by_path[candidate_by_name[name]][
                        execution_axis_id
                    ]
                ),
                candidate_image_number_domain=(
                    None
                    if candidate_image_numbers_by_path is None
                    else tuple(
                        number
                        for numbers in candidate_image_numbers_by_path[
                            candidate_by_name[name]
                        ].values()
                        for number in numbers
                    )
                ),
                native_measurement_cache_root=native_measurement_cache_root,
                native_reference_report_sha256=native_reference_report_sha256,
                production_source_commit=production_source_commit,
                candidate_measurement_payload=(
                    None
                    if candidate_measurement_payloads is None
                    else candidate_measurement_payloads.get(candidate_by_name[name])
                ),
            )
        )
        compared_paths.update((reference_by_name[name], candidate_by_name[name]))
    return RuntimeEquivalenceReport(tuple(differences), frozenset(compared_paths))


def _sqlite_database_differences(
    reference_path: Path,
    candidate_path: Path,
    reference_subjects: Mapping[str, MeasurementSubject],
    candidate_subjects: Mapping[str, MeasurementSubject],
    policy: RuntimeEquivalencePolicy,
    *,
    candidate_image_numbers: tuple[int, ...] | None = None,
    candidate_image_number_domain: tuple[int, ...] | None = None,
    native_measurement_cache_root: Path | None = None,
    native_reference_report_sha256: str | None = None,
    production_source_commit: str | None = None,
    candidate_measurement_payload: RuntimeMeasurementSnapshotCachePayload | None = None,
) -> tuple[RuntimeEquivalenceDifference, ...]:
    reference_tables = _sqlite_tables(reference_path, reference_subjects, policy)
    candidate_tables = _candidate_sqlite_tables(
        candidate_path,
        candidate_subjects,
        policy,
        candidate_image_numbers=candidate_image_numbers,
        candidate_image_number_domain=candidate_image_number_domain,
    )
    differences: list[RuntimeEquivalenceDifference] = []
    reference_names = set(reference_tables)
    candidate_names = set(candidate_tables)
    if reference_names != candidate_names:
        differences.append(
            RuntimeEquivalenceDifference(
                RuntimeEquivalenceDifferenceKind.TABLE_SCHEMA,
                f"SQLite database {reference_path.name!r} table names differ: "
                f"reference={tuple(sorted(reference_names))!r}, "
                f"candidate={tuple(sorted(candidate_names))!r}",
            )
        )
    for table_name in sorted(reference_names & candidate_names):
        reference_schema, reference_table = reference_tables[table_name]
        candidate_schema, candidate_table = candidate_tables[table_name]
        if reference_schema != candidate_schema:
            differences.append(
                RuntimeEquivalenceDifference(
                    RuntimeEquivalenceDifferenceKind.TABLE_SCHEMA,
                    f"SQLite database {reference_path.name!r} table "
                    f"{table_name!r} schema differs: "
                    f"reference={reference_schema!r}, candidate={candidate_schema!r}",
                )
            )
            continue
        subject = (
            reference_subjects[table_name]
            if table_name in reference_subjects and table_name in candidate_subjects
            else None
        )
        table_report = _sqlite_table_value_differences(
            reference_table,
            candidate_table,
            policy,
            measurement_subject=subject,
        )
        differences.extend(
            RuntimeEquivalenceDifference(
                difference.kind,
                f"SQLite database {reference_path.name!r} table "
                f"{table_name!r}: {difference.message}",
            )
            for difference in table_report
        )
    reference_measurements = tuple(
        table
        for name, (_, table) in reference_tables.items()
        if name in reference_subjects
    )
    candidate_measurements = tuple(
        table
        for name, (_, table) in candidate_tables.items()
        if name in candidate_subjects
    )
    if reference_measurements or candidate_measurements:
        differences.extend(
            _sqlite_measurement_cohort_differences(
                reference_measurements,
                candidate_measurements,
                policy,
                reference_source_path=reference_path,
                reference_subjects=reference_subjects,
                native_measurement_cache_root=native_measurement_cache_root,
                native_reference_report_sha256=native_reference_report_sha256,
                production_source_commit=production_source_commit,
                candidate_measurement_payload=candidate_measurement_payload,
            )
        )
    return tuple(differences)


def _sqlite_table_value_differences(
    reference_table: RuntimeTableSnapshot,
    candidate_table: RuntimeTableSnapshot,
    policy: RuntimeEquivalencePolicy,
    *,
    measurement_subject: MeasurementSubject | None,
) -> tuple[RuntimeEquivalenceDifference, ...]:
    # Unequal row cardinality is already a definitive export-value failure.
    # Avoid projecting a large object table into semantic facts only to find
    # this same mismatch after an expensive many-row comparison.
    if len(reference_table.rows) != len(candidate_table.rows):
        return (
            RuntimeEquivalenceDifference(
                RuntimeEquivalenceDifferenceKind.TABLE_CONTENT,
                "row count differs: "
                f"reference={len(reference_table.rows)}, "
                f"candidate={len(candidate_table.rows)}",
            ),
        )
    # Declared measurement values and relationships belong to the full database.
    if measurement_subject is not None:
        return ()
    # A byte-for-byte equal multiset of normalized rows is already a stronger
    # proof than tolerance-based semantic matching. Large object and relationship
    # exports otherwise pay the cost of projecting every unchanged row.
    if (
        reference_table.header == candidate_table.header
        and reference_table.column_context == candidate_table.column_context
        and Counter(reference_table.rows) == Counter(candidate_table.rows)
    ):
        return ()
    return runtime_table_differences((reference_table,), (candidate_table,), policy)


def _sqlite_measurement_cohort_differences(
    reference_tables: tuple[RuntimeTableSnapshot, ...],
    candidate_tables: tuple[RuntimeTableSnapshot, ...],
    policy: RuntimeEquivalencePolicy,
    *,
    reference_source_path: Path | None = None,
    reference_subjects: Mapping[str, MeasurementSubject] | None = None,
    native_measurement_cache_root: Path | None = None,
    native_reference_report_sha256: str | None = None,
    production_source_commit: str | None = None,
    candidate_measurement_payload: RuntimeMeasurementSnapshotCachePayload | None = None,
) -> tuple[RuntimeEquivalenceDifference, ...]:
    if native_measurement_cache_root is not None and reference_source_path is None:
        raise ValueError("SQLite native fact reuse requires its physical database.")
    snapshots = (
        retained_native_measurement_snapshot(
            RuntimeOutputSnapshot(tables=reference_tables),
            policy=policy,
            source_table_paths=(
                () if reference_source_path is None else (reference_source_path,)
            ),
            cache_root=native_measurement_cache_root,
            reference_report_sha256=native_reference_report_sha256,
            source_commit=production_source_commit,
            projection_producer=(_sqlite_tables, reference_subjects),
        ),
        (
            RuntimeMeasurementSnapshot.from_output_snapshot(
                RuntimeOutputSnapshot(tables=candidate_tables), policy=policy
            )
            if candidate_measurement_payload is None
            else RuntimeMeasurementSnapshot.from_cache_payload(
                candidate_measurement_payload
            )
        ),
    )
    for snapshot in snapshots:
        snapshot.required_relationship_correlations()
    return runtime_measurement_equivalence(*snapshots, policy=policy).differences


def _candidate_sqlite_tables(
    candidate_path: Path,
    candidate_subjects: Mapping[str, MeasurementSubject],
    policy: RuntimeEquivalencePolicy,
    *,
    candidate_image_numbers: tuple[int, ...] | None,
    candidate_image_number_domain: tuple[int, ...] | None,
):
    candidate_tables = _sqlite_tables(
        candidate_path,
        candidate_subjects,
        policy,
        image_numbers=candidate_image_numbers,
        image_number_domain=candidate_image_number_domain,
    )
    if candidate_image_numbers is not None:
        if tuple(sorted(candidate_image_numbers)) != tuple(
            range(min(candidate_image_numbers), max(candidate_image_numbers) + 1)
        ):
            raise ValueError(
                "Comparison requires an exporter-admitted contiguous local image domain."
            )
        candidate_offset = RuntimeSampleNumberOffset.from_table_rows(
            policy.measurement_dialect.row_identity_contract,
            ("image_number",),
            tuple((str(number),) for number in candidate_image_numbers),
        )
        candidate_tables = {
            name: (
                schema,
                table.for_image_numbers(
                    candidate_image_numbers,
                    dialect=policy.measurement_dialect,
                    image_identity_fields=CellProfilerRelationshipProjectionName.image_identity_fields(
                        name
                    ),
                    image_number_domain=candidate_image_number_domain,
                    sample_number_offset=(
                        candidate_offset if name not in candidate_subjects else None
                    ),
                ),
            )
            for name, (schema, table) in candidate_tables.items()
        }
    return candidate_tables


def cellprofiler_database_measurement_payloads(
    candidate_exports: RuntimeExportObservation,
    execution_axes: tuple[str, ...],
    *,
    policy: RuntimeEquivalencePolicy,
) -> tuple[Mapping[Path, RuntimeMeasurementSnapshotCachePayload], ...]:
    """Derive actual per-axis database facts through the shared batch owner."""
    results = tuple({} for _ in execution_axes)
    snapshots = []
    destinations = []
    for index, axis in enumerate(execution_axes):
        exports = candidate_exports.for_execution_axis(axis)
        properties = _outputs_with_suffix(exports, ".properties")
        subjects_by_name = _declared_sqlite_table_subjects(properties)
        paths = _declared_sqlite_paths(_outputs_with_suffix(exports, ".db"), properties)
        for path in paths:
            numbers_by_axis = exports.outputs.sample_numbers_by_export_path.get(path)
            if numbers_by_axis is None or axis not in numbers_by_axis:
                continue
            subjects = subjects_by_name.get(path.name, {})
            domain = tuple(
                number for numbers in numbers_by_axis.values() for number in numbers
            )
            tables = _candidate_sqlite_tables(
                path,
                subjects,
                policy,
                candidate_image_numbers=numbers_by_axis[axis],
                candidate_image_number_domain=domain,
            )
            snapshots.append(
                RuntimeOutputSnapshot(
                    tables=tuple(
                        table for name, (_, table) in tables.items() if name in subjects
                    )
                )
            )
            destinations.append((index, path))
    facts = RuntimeMeasurementSnapshot.from_output_snapshots(
        tuple(snapshots), policy=policy
    )
    payloads = {
        key: fact.to_cache_payload()
        for key, fact in {id(fact): fact for fact in facts}.items()
    }
    for (index, path), fact in zip(destinations, facts, strict=True):
        results[index][path] = payloads[id(fact)]
    return results


def _sqlite_tables(
    path: Path,
    subjects: Mapping[str, MeasurementSubject],
    policy: RuntimeEquivalencePolicy,
    *,
    image_numbers: tuple[int, ...] | None = None,
    image_number_domain: tuple[int, ...] | None = None,
) -> dict[
    str,
    tuple[
        tuple[str, tuple[tuple[int, str, str, int, str | None, int], ...]],
        RuntimeTableSnapshot,
    ],
]:
    tables = {}
    database_dialect = CellProfilerDatabaseColumnDialect()
    image_subject = MeasurementSubject(
        MeasurementScope.SAMPLE,
        MeasurementScope.SAMPLE.value,
    )
    structural_field_prefixes = tuple(
        normalize_runtime_identifier(
            database_dialect.measurement_field(
                image_subject,
                FieldSpec(prefix),
            ).name
        )
        for prefix in policy.measurement_dialect.non_measurement_field_prefixes
    )
    with closing(sqlite3.connect(path)) as connection:
        objects = connection.execute(
            "SELECT name, type FROM sqlite_master "
            "WHERE type IN ('table', 'view') AND name NOT LIKE 'sqlite_%' "
            "ORDER BY name"
        ).fetchall()
        for table_name, object_type in objects:
            quoted_name = _quote_sqlite_identifier(table_name)
            raw_schema_rows = tuple(
                tuple(row)
                for row in connection.execute(f"PRAGMA table_info({quoted_name})")
            )
            retained_indices = tuple(
                index
                for index, row in enumerate(raw_schema_rows)
                if not normalize_runtime_identifier(str(row[1])).startswith(
                    structural_field_prefixes
                )
            )
            retained_schema_rows = tuple(
                raw_schema_rows[index] for index in retained_indices
            )
            schema_rows = tuple(
                (retained_index, *row[1:])
                for retained_index, row in enumerate(retained_schema_rows)
            )
            external_header = tuple(str(row[1]) for row in schema_rows)
            subject = subjects.get(str(table_name))
            semantic_header = (
                external_header
                if subject is None
                else tuple(
                    database_dialect.source_measurement_field(
                        subject,
                        FieldSpec(field_name),
                    ).name
                    for field_name in external_header
                )
            )
            row_query = f"SELECT * FROM {quoted_name}"
            row_parameters: tuple[int, ...] = ()
            if image_numbers is not None:
                declared = CellProfilerRelationshipProjectionName.image_identity_fields(
                    str(table_name)
                )
                identity_fields = (
                    policy.measurement_dialect.row_identity_contract.selected_sample_identity_fields(
                        frozenset(
                            normalize_runtime_identifier(name)
                            for name in semantic_header
                        )
                    )
                    if declared is None
                    else frozenset(
                        normalize_runtime_identifier(name) for name in declared
                    )
                )
                identity_indexes = tuple(
                    index
                    for index, name in enumerate(semantic_header)
                    if normalize_runtime_identifier(name) in identity_fields
                )
                identity_header = tuple(
                    semantic_header[index] for index in identity_indexes
                )
                if identity_indexes:
                    identity_columns = tuple(
                        _quote_sqlite_identifier(external_header[index])
                        for index in identity_indexes
                    )
                    identity_rows = tuple(
                        _normalized_sqlite_row(identity_header, tuple(row))
                        for row in connection.execute(
                            f"SELECT DISTINCT {', '.join(identity_columns)} FROM {quoted_name}"
                        )
                    )
                    RuntimeTableSnapshot(
                        path=Path(f"{table_name}.csv"),
                        header=identity_header,
                        rows=identity_rows,
                    ).for_image_numbers(
                        image_numbers,
                        dialect=policy.measurement_dialect,
                        image_identity_fields=declared,
                        image_number_domain=image_number_domain,
                    )
                    placeholders = ", ".join("?" for _ in image_numbers)
                    row_query += " WHERE " + " AND ".join(
                        f"CAST({column} AS REAL) IN ({placeholders})"
                        for column in identity_columns
                    )
                    row_parameters = image_numbers * len(identity_columns)
                elif identity_fields:
                    raise ValueError(
                        f"Table {table_name}.csv lacks its declared image identity fields."
                    )
            rows = tuple(
                _normalized_sqlite_row(
                    external_header,
                    tuple(row[index] for index in retained_indices),
                )
                for row in connection.execute(row_query, row_parameters)
            )
            tables[str(table_name)] = (
                (str(object_type), schema_rows),
                RuntimeTableSnapshot(
                    path=Path(f"{table_name}.csv"),
                    header=semantic_header,
                    rows=rows,
                    column_context=(
                        ()
                        if subject is None
                        else (subject.name,) * len(semantic_header)
                    ),
                ),
            )
    return tables


def _declared_sqlite_table_subjects(
    properties_paths: Sequence[Path],
) -> Mapping[str, Mapping[str, MeasurementSubject]]:
    """Return exact CPA-declared measurement subjects by database and table."""

    subjects: dict[str, dict[str, MeasurementSubject]] = {}
    for properties_path in properties_paths:
        properties = _read_cpa_properties(properties_path)
        database_name = Path(properties[CPAPropertyName.SQLITE_FILE.value]).name
        image_table = properties[CPAPropertyName.IMAGE_TABLE.value]
        database_dialect = CellProfilerDatabaseColumnDialect.from_image_table(
            image_table
        )
        image_subject = database_dialect.image_subject_for_table(
            image_table,
            properties[CPAPropertyName.IMAGE_ID.value],
        )
        object_table = properties[CPAPropertyName.OBJECT_TABLE.value]
        object_subject = database_dialect.object_subject_for_table(
            object_table,
            properties[CPAPropertyName.OBJECT_ID.value],
        )
        database_subjects = subjects.setdefault(database_name, {})
        for table_name, subject in (
            (image_table, image_subject),
            (object_table, object_subject),
        ):
            if subject is None:
                continue
            existing = database_subjects.get(table_name)
            if existing is not None and existing != subject:
                raise ValueError(
                    f"CPA database {database_name!r} table {table_name!r} has "
                    f"conflicting declared subjects {existing!r} and {subject!r}."
                )
            database_subjects[table_name] = subject
    return subjects


def _declared_sqlite_partition_tables(
    properties_paths: Sequence[Path],
) -> Mapping[str, frozenset[str]]:
    """Derive sharded row-table roles from CPA's own table declarations."""

    names_by_database: dict[str, set[str]] = {}
    for path in properties_paths:
        properties = _read_cpa_properties(path)
        database_name = Path(properties[CPAPropertyName.SQLITE_FILE.value]).name
        image_table = properties[CPAPropertyName.IMAGE_TABLE.value]
        dialect = CellProfilerDatabaseColumnDialect.from_image_table(image_table)
        names_by_database.setdefault(database_name, set()).update(
            (
                image_table,
                properties[CPAPropertyName.OBJECT_TABLE.value],
                dialect.relationship_table_name(
                    CellProfilerRelationshipProjectionName.ROWS.value
                ),
                dialect.relationship_table_name(
                    CellProfilerRelationshipProjectionName.VIEW.value
                ),
            )
        )
    return {
        database_name: frozenset(names)
        for database_name, names in names_by_database.items()
    }


def _quote_sqlite_identifier(value: str) -> str:
    return '"' + str(value).replace('"', '""') + '"'


def _sqlite_cell_text(value: object) -> str:
    if value is None:
        return ""
    if isinstance(value, bytes):
        return value.hex()
    return str(value)


def _normalized_sqlite_row(
    header: tuple[str, ...],
    row: tuple[object, ...],
) -> tuple[str, ...]:
    values = [_sqlite_cell_text(value) for value in row]
    volatile_columns = frozenset(
        field.field_name
        for field in CellProfilerExperimentProjectionField
        if field.volatile_value
    )
    for index, column_name in enumerate(header):
        if column_name in volatile_columns:
            values[index] = ""

    property_columns = frozenset(column.value for column in CPAExperimentPropertyColumn)
    if property_columns.issubset(header):
        field_index = header.index(CPAExperimentPropertyColumn.FIELD.value)
        value_index = header.index(CPAExperimentPropertyColumn.VALUE.value)
        try:
            property_name = CPAPropertyName(values[field_index])
        except ValueError:
            pass
        else:
            values[value_index] = property_name.normalized_value(values[value_index])
    return tuple(values)


def _properties_export_equivalence(
    reference_paths: Sequence[Path],
    candidate_paths: Sequence[Path],
) -> RuntimeEquivalenceReport:
    differences, reference_by_name, candidate_by_name = _named_output_differences(
        reference_paths,
        candidate_paths,
        output_label="CPA properties file",
    )
    compared_paths: set[Path] = set()
    for name in sorted(reference_by_name.keys() & candidate_by_name.keys()):
        reference_properties = _read_cpa_properties(reference_by_name[name])
        candidate_properties = _read_cpa_properties(candidate_by_name[name])
        reference_keys = set(reference_properties)
        candidate_keys = set(candidate_properties)
        if reference_keys != candidate_keys:
            differences.append(
                RuntimeEquivalenceDifference(
                    RuntimeEquivalenceDifferenceKind.TABLE_SCHEMA,
                    f"CPA properties file {name!r} keys differ: "
                    f"reference={tuple(sorted(reference_keys))!r}, "
                    f"candidate={tuple(sorted(candidate_keys))!r}",
                )
            )
        mismatched_values = tuple(
            key
            for key in sorted(reference_keys & candidate_keys)
            if _normalized_cpa_property_value(key, reference_properties[key])
            != _normalized_cpa_property_value(key, candidate_properties[key])
        )
        if mismatched_values:
            differences.append(
                RuntimeEquivalenceDifference(
                    RuntimeEquivalenceDifferenceKind.TABLE_CONTENT,
                    f"CPA properties file {name!r} values differ for keys "
                    f"{mismatched_values!r}",
                )
            )
        compared_paths.update((reference_by_name[name], candidate_by_name[name]))
    return RuntimeEquivalenceReport(tuple(differences), frozenset(compared_paths))


def _read_cpa_properties(path: Path) -> dict[str, str]:
    properties: dict[str, str] = {}
    for line in Path(path).read_text(encoding="utf-8").splitlines():
        stripped = line.strip()
        if not stripped or stripped.startswith("#") or "=" not in stripped:
            continue
        key, value = stripped.split("=", maxsplit=1)
        properties[key.strip()] = value.strip()
    return properties


def _normalized_cpa_property_value(key: str, value: str) -> str:
    try:
        property_name = CPAPropertyName(key)
    except ValueError:
        return value.strip()
    return property_name.normalized_value(value)


def _named_output_differences(
    reference_paths: Sequence[Path],
    candidate_paths: Sequence[Path],
    *,
    output_label: str,
) -> tuple[
    list[RuntimeEquivalenceDifference],
    Mapping[str, Path],
    Mapping[str, Path],
]:
    reference_by_name = _unique_paths_by_name(reference_paths, output_label)
    candidate_by_name = _unique_paths_by_name(candidate_paths, output_label)
    reference_names = set(reference_by_name)
    candidate_names = set(candidate_by_name)
    differences: list[RuntimeEquivalenceDifference] = []
    if reference_names != candidate_names:
        differences.append(
            RuntimeEquivalenceDifference(
                RuntimeEquivalenceDifferenceKind.TABLE_COUNT,
                f"{output_label} names differ: "
                f"reference={tuple(sorted(reference_names))!r}, "
                f"candidate={tuple(sorted(candidate_names))!r}",
            )
        )
    return differences, reference_by_name, candidate_by_name


def _unique_paths_by_name(
    paths: Sequence[Path],
    output_label: str,
) -> dict[str, Path]:
    by_name: dict[str, Path] = {}
    for path in paths:
        if path.name in by_name:
            raise ValueError(
                f"{output_label} output name {path.name!r} is ambiguous between "
                f"{by_name[path.name]} and {path}."
            )
        by_name[path.name] = path
    return by_name


def _workspace_export_equivalence(reference_paths, candidate_paths):
    from openhcs.interop.cellprofiler.workspace_export import CPAWorkspacePanel

    differences, reference_by_name, candidate_by_name = _named_output_differences(
        reference_paths, candidate_paths, output_label="CPA workspace"
    )
    compared_paths: set[Path] = set()
    for name in reference_by_name.keys() & candidate_by_name.keys():
        reference = CPAWorkspacePanel.parse_workspace(
            reference_by_name[name].read_text()
        )
        candidate = CPAWorkspacePanel.parse_workspace(
            candidate_by_name[name].read_text()
        )
        if reference != candidate:
            differences.append(
                RuntimeEquivalenceDifference(
                    RuntimeEquivalenceDifferenceKind.TABLE_CONTENT,
                    f"CPA workspace {name!r} panel declarations differ.",
                )
            )
        compared_paths.update((reference_by_name[name], candidate_by_name[name]))
    return RuntimeEquivalenceReport(tuple(differences), frozenset(compared_paths))
