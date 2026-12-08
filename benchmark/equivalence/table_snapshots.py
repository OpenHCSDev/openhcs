"""Semantic snapshots of exported measurement tables compared against native CellProfiler outputs."""

from __future__ import annotations


import csv
from dataclasses import dataclass, field
from pathlib import Path
from types import MappingProxyType
from typing import TYPE_CHECKING

from openhcs.core.equivalence.cells import (
    RuntimeCellSignature,
    measurement_table_cell_payload,
    runtime_cell_signature,
    runtime_measurement_value_is_present,
)
from openhcs.core.measurements.measurement_dialect import (
    MeasurementDialect,
)
from openhcs.core.equivalence.policy import RuntimeEquivalencePolicy
from openhcs.core.payload.runtime_identifier import normalize_runtime_identifier
from openhcs.core.measurements.measurement_row_materialization import MEASUREMENT_SPARSE_CELL
from openhcs.core.measurements.measurement_sparse_columnar_rows import MeasurementSparseColumnarRows
from openhcs.core.measurements.measurement_declarations import (
    RuntimeMeasurementRowIdentityContract,
)
from openhcs.core.measurements.runtime_measurements import (
    MeasurementRowAxisField,
    MeasurementScalarLiteral,
    MeasurementScope,
    MeasurementSubject,
    MeasurementTable,
)
from openhcs.core.payload.runtime_tabular_values import (
    FieldSpec,
    MeasurementObjectRowIdentity,
)

if TYPE_CHECKING:
    from benchmark.equivalence.measurement_rows import RuntimeSampleNumberOffset
from collections import Counter
from collections.abc import Iterable

from benchmark.equivalence.measurement_rows import measurement_identity_fields

CSV_HEADER_CONTEXT_STOPWORDS = frozenset(
    {
        "image",
        "object",
        "objects",
        "measurement",
        "measurements",
    }
)


DEFAULT_MEASUREMENT_TABLE_PADDING_GROUP = "measurements"


def measurement_table_padding_group(table_name: str) -> str:
    """Return the semantic padding group for one measurement table name."""
    normalized_name = normalize_runtime_identifier(table_name)
    if normalized_name:
        return normalized_name
    return DEFAULT_MEASUREMENT_TABLE_PADDING_GROUP


@dataclass(frozen=True, slots=True)
class RuntimeTableSnapshot:
    """Semantic snapshot of one exported runtime table."""

    path: Path
    header: tuple[str, ...]
    rows: tuple[tuple[str, ...], ...]
    column_context: tuple[str | None, ...] = ()
    _measurement_views: dict[
        RuntimeMeasurementRowIdentityContract, tuple[MeasurementTable, ...]
    ] = field(default_factory=dict, init=False, repr=False, compare=False)

    def for_image_numbers(
        self,
        image_numbers: tuple[int, ...],
        *,
        dialect: MeasurementDialect,
        image_identity_fields: tuple[str, ...] | None = None,
        image_number_domain: tuple[int, ...] | None = None,
        sample_number_offset: RuntimeSampleNumberOffset | None = None,
    ) -> "RuntimeTableSnapshot":
        """Derive a local comparison domain without modifying saved table IDs."""
        allowed = frozenset(image_numbers)
        if not allowed or any(number < 1 for number in allowed):
            raise ValueError(
                "Table image-number projections require positive identities."
            )
        domain = None if image_number_domain is None else frozenset(image_number_domain)
        if domain is not None and (
            len(domain) != len(image_number_domain) or not allowed <= domain
        ):
            raise ValueError(
                "Export image numbers must have one declared execution owner."
            )
        declared = (
            dialect.row_identity_contract.selected_sample_identity_fields(
                frozenset(normalize_runtime_identifier(name) for name in self.header)
            )
            if image_identity_fields is None
            else frozenset(
                normalize_runtime_identifier(name) for name in image_identity_fields
            )
        )
        indexes = tuple(
            index
            for index, name in enumerate(self.header)
            if normalize_runtime_identifier(name) in declared
        )
        present = frozenset(
            normalize_runtime_identifier(self.header[index]) for index in indexes
        )
        if present != declared:
            raise ValueError(
                f"Table {self.path} lacks its declared image identity fields."
            )
        if not indexes:
            return self
        rows = []
        for row in self.rows:
            numbers = tuple(
                MeasurementScalarLiteral(row[index]).integer_value for index in indexes
            )
            if any(number is None or number < 1 for number in numbers):
                raise ValueError(
                    f"Table {self.path} has a nonpositive or nonintegral image identity."
                )
            if domain is not None and not set(numbers) <= domain:
                raise ValueError(
                    f"Table {self.path} contains an unowned image identity."
                )
            selected = tuple(number in allowed for number in numbers)
            if any(selected) and not all(selected):
                raise ValueError(
                    f"Table {self.path} relates different execution image domains."
                )
            if all(selected):
                rows.append(
                    row
                    if sample_number_offset is None
                    else tuple(
                        (
                            str(sample_number_offset.normalized_sample_number(value))
                            if index in indexes
                            else value
                        )
                        for index, value in enumerate(row)
                    )
                )
        return RuntimeTableSnapshot(
            self.path,
            self.header,
            tuple(rows),
            self.column_context,
        )

    def measurement_image_number_values(self, dialect: MeasurementDialect):
        """Derive admitted row identity scalars without decoding wide columns."""
        indexes = frozenset(
            index
            for _, _, subject_indexes in self.measurement_subject_columns(dialect)
            for index in subject_indexes
            if normalize_runtime_identifier(self.header[index])
            == dialect.row_identity_contract.sample_number_field
        )
        return (row[index] for row in self.rows for index in indexes)

    def measurement_input_key(
        self,
        policy: RuntimeEquivalencePolicy,
        sample_number_offset: RuntimeSampleNumberOffset,
    ) -> tuple[object, ...]:
        """Return exact joint projection input, preserving every saved column.

        This is an equality admission, not a tolerance hash or feature marginal.
        Only schema-owned image references change to the admitted local domain.
        Long-form values can name references dynamically, so retain their offset.
        """
        from benchmark.equivalence.measurement_rows import (
            runtime_measurement_row_schema_for_header,
        )

        dialect = policy.measurement_dialect
        schema = runtime_measurement_row_schema_for_header(
            self.header,
            dialect.row_qualifiers,
            dialect.row_identity_contract,
            dialect.non_measurement_field_prefixes,
        )
        indexes = frozenset(
            index
            for index, name in enumerate(self.header)
            if normalize_runtime_identifier(name) == "image_number"
            or (
                index in schema.feature_indexes
                and dialect.row_identity_contract.is_sample_number_reference(name)
            )
        )
        rows = tuple(
            tuple(
                (
                    str(sample_number_offset.normalized_sample_number(value))
                    if index in indexes
                    else value
                )
                for index, value in enumerate(row)
            )
            for row in self.rows
        )
        return (
            self.path.name,
            self.header,
            self.column_context,
            rows,
            sample_number_offset.value if schema.long_form_value_indexes else None,
        )

    def required_rows(self) -> tuple[tuple[str, ...], ...]:
        """Admit actual rows when a consumer needs a determining declaration."""
        if not self.rows:
            raise ValueError(
                f"Runtime table {self.path} has no determining declaration rows."
            )
        return self.rows

    @property
    def participates_in_comparison(self) -> bool:
        """Compare output tables except the engine's Experiment key/value receipt."""
        if normalize_runtime_identifier(self.path.stem) != "experiment":
            return True
        normalized_header = frozenset(
            normalize_runtime_identifier(column) for column in self.header
        )
        return normalized_header != frozenset(("key", "value"))

    @classmethod
    def from_csv(cls, path: Path) -> "RuntimeTableSnapshot":
        """Read a CSV export into a semantic table snapshot."""
        with Path(path).open(newline="") as handle:
            header, rows, column_context = read_semantic_csv_table(csv.reader(handle))
        return cls(
            path=Path(path),
            header=header,
            rows=rows,
            column_context=column_context,
        )

    def __post_init__(self) -> None:
        path = Path(self.path)
        header = tuple(str(column).strip() for column in self.header)
        if not header:
            raise ValueError(f"Runtime table {path} has no header.")
        column_context = tuple(
            None if value is None or not str(value).strip() else str(value).strip()
            for value in self.column_context
        )
        if column_context and len(column_context) != len(header):
            raise ValueError(
                f"Runtime table {path} column context width "
                f"{len(column_context)} does not match header width {len(header)}."
            )
        rows = tuple(tuple(str(value).strip() for value in row) for row in self.rows)
        malformed_rows = tuple(
            index for index, row in enumerate(rows, start=1) if len(row) != len(header)
        )
        if malformed_rows:
            raise ValueError(
                f"Runtime table {path} rows do not match header width at "
                f"data rows {malformed_rows!r}."
            )
        semantic_columns = tuple(
            zip(
                column_context or (None,) * len(header),
                header,
                strict=True,
            )
        )
        retained_indexes: list[int] = []
        first_index_by_column: dict[tuple[str | None, str], int] = {}
        conflicting_columns: set[tuple[str | None, str]] = set()
        for index, semantic_column in enumerate(semantic_columns):
            first_index = first_index_by_column.get(semantic_column)
            if first_index is None:
                first_index_by_column[semantic_column] = index
                retained_indexes.append(index)
                continue
            if any(row[first_index] != row[index] for row in rows):
                conflicting_columns.add(semantic_column)
        if conflicting_columns:
            raise ValueError(
                f"Runtime table {path} has conflicting duplicate semantic columns "
                f"{tuple(sorted(conflicting_columns, key=repr))!r}."
            )
        retained = tuple(retained_indexes)
        if len(retained) != len(header):
            header = tuple(header[index] for index in retained)
            rows = tuple(tuple(row[index] for index in retained) for row in rows)
            if column_context:
                column_context = tuple(column_context[index] for index in retained)
        object.__setattr__(self, "path", path)
        object.__setattr__(self, "header", header)
        object.__setattr__(self, "rows", rows)
        object.__setattr__(self, "column_context", column_context)

    @property
    def schema_key(self) -> tuple[str, ...]:
        """File-order-independent schema identity for this table."""
        return tuple(
            sorted(
                (field_name if context is None else f"{context}:{field_name}")
                for context, field_name in zip(
                    self.column_context or (None,) * len(self.header),
                    self.header,
                    strict=True,
                )
            )
        )

    def content_key(
        self,
        policy: RuntimeEquivalencePolicy,
    ) -> tuple[tuple[tuple[str, str], ...], ...]:
        """File-order-independent row identity for this table."""
        return tuple(
            sorted(
                tuple(signature.sort_key for signature in row)
                for row in self.row_signatures(policy)
            )
        )

    def row_signatures(
        self,
        policy: RuntimeEquivalencePolicy,
    ) -> tuple[tuple[RuntimeCellSignature, ...], ...]:
        """Return rows projected into semantic column order."""
        columns = tuple(
            sorted(
                (
                    (field_name if context is None else f"{context}:{field_name}"),
                    index,
                )
                for index, (context, field_name) in enumerate(
                    zip(
                        self.column_context or (None,) * len(self.header),
                        self.header,
                        strict=True,
                    )
                )
            )
        )
        return tuple(
            tuple(
                runtime_cell_signature(row[index], policy) for _column, index in columns
            )
            for row in self.rows
        )

    def measurement_tables(
        self,
        dialect: MeasurementDialect,
    ) -> tuple[MeasurementTable, ...]:
        """Expose exported columns as ordinary subject-owned measurement tables."""
        identity_contract = dialect.row_identity_contract
        cached = self._measurement_views.get(identity_contract)
        if cached is not None:
            return cached
        tables = tuple(
            MeasurementTable(
                name=name,
                rows=self._columnar_rows(indexes, subject, dialect),
                subject=subject,
            )
            for name, subject, indexes in self.measurement_subject_columns(dialect)
        )
        self._measurement_views[identity_contract] = tables
        return tables

    def measurement_subject_columns(
        self,
        dialect: MeasurementDialect,
    ) -> tuple[tuple[str, MeasurementSubject, tuple[int, ...]], ...]:
        """Derive subject ownership from the declared schema without reading cells."""
        if not self.column_context:
            subject = self._subject_for_columns(self.header, dialect)
            subjects = ((self.path.stem, subject, tuple(range(len(self.header)))),)
            self._validate_subject_columns(subjects)
            return subjects

        image_identity_fields = (
            dialect.row_identity_contract.selected_sample_identity_fields(
                frozenset(normalize_runtime_identifier(field) for field in self.header)
            )
        )
        image_identity_indexes = tuple(
            index
            for index, field_name in enumerate(self.header)
            if normalize_runtime_identifier(field_name) in image_identity_fields
        )
        contexts = tuple(
            dict.fromkeys(
                context for context in self.column_context if context is not None
            )
        )
        subjects: list[tuple[str, MeasurementSubject, tuple[int, ...]]] = []
        for context in contexts:
            context_indexes = tuple(
                index
                for index, column_context in enumerate(self.column_context)
                if column_context == context
            )
            normalized_context = normalize_runtime_identifier(context)
            if normalized_context == _scope_token(dialect, MeasurementScope.SAMPLE):
                indexes = context_indexes
                subject = MeasurementSubject(
                    MeasurementScope.SAMPLE,
                    dialect.scope_name(MeasurementScope.SAMPLE),
                )
            elif normalized_context == _scope_token(dialect, MeasurementScope.RUN):
                indexes = context_indexes
                subject = MeasurementSubject(MeasurementScope.RUN)
            elif normalized_context in CSV_HEADER_CONTEXT_STOPWORDS:
                continue
            else:
                indexes = tuple(
                    dict.fromkeys((*image_identity_indexes, *context_indexes))
                )
                subject = self._object_subject(context, indexes, dialect)
            subjects.append((f"{self.path.stem}:{context}", subject, indexes))
        subjects = tuple(subjects)
        self._validate_subject_columns(subjects)
        return subjects

    def _validate_subject_columns(
        self, subjects: tuple[tuple[str, MeasurementSubject, tuple[int, ...]], ...]
    ) -> None:
        for _name, subject, indexes in subjects:
            selected_header = tuple(self.header[index] for index in indexes)
            duplicate_headers = duplicate_values(selected_header)
            if duplicate_headers:
                raise ValueError(
                    f"Runtime table {self.path} subject {subject.name!r} has duplicate "
                    f"columns {duplicate_headers!r}."
                )

    def _subject_for_columns(
        self,
        header: tuple[str, ...],
        dialect: MeasurementDialect,
    ) -> MeasurementSubject:
        normalized_header = frozenset(
            normalize_runtime_identifier(field_name) for field_name in header
        )
        normalized_name = normalize_runtime_identifier(self.path.stem)
        if normalized_name == _scope_token(dialect, MeasurementScope.RUN):
            return MeasurementSubject(MeasurementScope.RUN)
        if (
            normalized_name != _scope_token(dialect, MeasurementScope.SAMPLE)
            and normalized_header
            & frozenset(MeasurementRowAxisField.object_id_field_names())
        ):
            return self._object_subject(
                self.path.stem,
                tuple(range(len(header))),
                dialect,
            )
        return MeasurementSubject(
            MeasurementScope.SAMPLE,
            dialect.scope_name(MeasurementScope.SAMPLE),
        )

    def _object_subject(
        self,
        name: str,
        indexes: tuple[int, ...],
        dialect: MeasurementDialect,
    ) -> MeasurementSubject:
        normalized_fields = {
            normalize_runtime_identifier(self.header[index]): self.header[index]
            for index in indexes
        }
        selected_object_id = (
            dialect.row_identity_contract.selected_object_identity_field(
                frozenset(normalized_fields)
            )
        )
        return MeasurementSubject(
            MeasurementScope.OBJECT,
            name,
            id_field=(
                None
                if selected_object_id is None
                else normalized_fields[selected_object_id]
            ),
        )

    def _columnar_rows(
        self,
        indexes: tuple[int, ...],
        subject: MeasurementSubject,
        dialect: MeasurementDialect,
    ) -> MeasurementSparseColumnarRows:
        selected_header = tuple(self.header[index] for index in indexes)
        normalized_fields = {
            normalize_runtime_identifier(field_name): field_name
            for field_name in selected_header
        }
        image_identity_fields = (
            dialect.row_identity_contract.selected_sample_identity_fields(
                frozenset(normalized_fields)
            )
        )
        identity_fields = tuple(
            field_name
            for field_name in selected_header
            if normalize_runtime_identifier(field_name) in image_identity_fields
            or field_name == subject.id_field
        )
        superseded_object_identity_fields = frozenset(
            field_name
            for field_name in selected_header
            if subject.id_field is not None
            and field_name != subject.id_field
            and normalize_runtime_identifier(field_name)
            in dialect.row_identity_contract.object_identity_fields
        )
        projected_header = tuple(
            field_name
            for field_name in selected_header
            if field_name not in superseded_object_identity_fields
        )
        identity_is_complete = (
            subject.scope is not MeasurementScope.OBJECT or subject.id_field is not None
        )
        coalesced_rows: dict[object, dict[str, str]] = {}
        for row_index, row in enumerate(self.rows):
            selected_values = {
                field_name: row[index]
                for field_name, index in zip(
                    selected_header,
                    indexes,
                    strict=True,
                )
            }
            if (
                identity_is_complete
                and identity_fields
                and all(
                    runtime_measurement_value_is_present(selected_values[field_name])
                    for field_name in identity_fields
                )
            ):
                identity: object = tuple(
                    (
                        field_name,
                        measurement_table_cell_payload(selected_values[field_name]),
                    )
                    for field_name in identity_fields
                )
            else:
                identity = row_index
            target = coalesced_rows.setdefault(identity, {})
            for field_name, value in selected_values.items():
                if field_name in superseded_object_identity_fields:
                    continue
                if not runtime_measurement_value_is_present(value):
                    continue
                existing = target.get(field_name)
                if existing is not None and existing != value:
                    raise ValueError(
                        f"Runtime table {self.path} subject {subject.name!r} has "
                        "conflicting observed values for row identity "
                        f"{identity!r}, field {field_name!r}: "
                        f"{existing!r} vs {value!r}."
                    )
                target[field_name] = value
        return MeasurementSparseColumnarRows(
            MappingProxyType(
                {
                    field_name: tuple(
                        row.get(field_name, MEASUREMENT_SPARSE_CELL)
                        for row in coalesced_rows.values()
                    )
                    for field_name in projected_header
                }
            ),
            fields=tuple(
                FieldSpec(field_name, str, required=False)
                for field_name in projected_header
            ),
            object_row_identity=(
                MeasurementObjectRowIdentity.LABEL_ID
                if subject.scope is MeasurementScope.OBJECT
                and subject.id_field is not None
                else None
            ),
        )


def read_semantic_csv_table(
    rows: Iterable[tuple[str, ...] | list[str]],
) -> tuple[tuple[str, ...], tuple[tuple[str, ...], ...], tuple[str | None, ...]]:
    all_rows = tuple(tuple(row) for row in rows)
    for index, row in enumerate(all_rows):
        header = tuple(str(column).strip() for column in row)
        if index + 1 < len(all_rows):
            next_header = tuple(str(column).strip() for column in all_rows[index + 1])
            if _is_contextual_semantic_csv_table_header(header, next_header) and len(
                header
            ) == len(next_header):
                return (
                    next_header,
                    all_rows[index + 2 :],
                    _semantic_csv_column_context(header),
                )
        if _is_semantic_csv_header(header):
            return header, all_rows[index + 1 :], ()
        if _is_contextual_semantic_csv_header(header) and index > 0:
            context = tuple(str(column).strip() for column in all_rows[index - 1])
            if len(context) == len(header):
                return (
                    header,
                    all_rows[index + 1 :],
                    _semantic_csv_column_context(context),
                )
        if _is_contextual_semantic_csv_header(header):
            return header, all_rows[index + 1 :], ()
    return (), (), ()


def _semantic_csv_column_context(
    context: tuple[str, ...],
) -> tuple[str | None, ...]:
    return tuple(str(value).strip() or None for value in context)


def _is_contextual_semantic_csv_table_header(
    context: tuple[str, ...],
    header: tuple[str, ...],
) -> bool:
    """Return whether adjacent CSV rows encode context plus measurement header."""
    if _is_contextual_semantic_csv_header(header):
        return True
    if not _is_semantic_csv_header(header):
        return False
    if len(context) != len(header):
        return False
    normalized_context = tuple(
        normalize_runtime_identifier(column) for column in context
    )
    normalized_header = tuple(normalize_runtime_identifier(column) for column in header)
    if normalized_context == normalized_header:
        return False
    if not (frozenset(normalized_header) & _registered_measurement_identity_fields()):
        return False
    if duplicate_values(normalized_context):
        return True
    return bool(frozenset(normalized_context) & CSV_HEADER_CONTEXT_STOPWORDS)


def _is_semantic_csv_header(header: tuple[str, ...]) -> bool:
    if not header:
        return False
    if any(not column for column in header):
        return False
    return not duplicate_values(header)


def _is_contextual_semantic_csv_header(header: tuple[str, ...]) -> bool:
    if not header:
        return False
    if any(not column for column in header):
        return False
    if not duplicate_values(header):
        return False
    normalized_fields = {normalize_runtime_identifier(column) for column in header}
    return bool(normalized_fields & _registered_measurement_identity_fields())


def _scope_token(dialect: MeasurementDialect, scope: MeasurementScope) -> str:
    return normalize_runtime_identifier(dialect.scope_name(scope))


def _registered_measurement_identity_fields() -> frozenset[str]:
    """Identity fields of every registered dialect, for recognizing saved headers."""
    return frozenset(
        field_name
        for dialect in MeasurementDialect.registered_dialects()
        for field_name in measurement_identity_fields(dialect.row_identity_contract)
    )


def duplicate_values(values: tuple[str, ...]) -> tuple[str, ...]:
    """Return duplicate values in first-observed order."""
    counts = Counter(values)
    return tuple(value for value, count in counts.items() if count > 1)
