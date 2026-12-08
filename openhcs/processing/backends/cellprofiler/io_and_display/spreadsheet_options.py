from __future__ import annotations

import csv
import io
import re
from abc import abstractmethod
from collections import OrderedDict
from collections.abc import Sequence
from dataclasses import dataclass
from enum import Enum
from numbers import Real
from typing import ClassVar, TypeVar

import numpy as np

from openhcs._registry import KeyedAutoRegistry
from openhcs.core._tabular_native import render_csv as _render_native_csv
from openhcs.core.materialization.options import CsvOptions
from openhcs.core.materialization.outputs import ColumnarCsvOutput
from openhcs.core.measurements.measurement_row_values import (
    MEASUREMENT_SPARSE_CELL,
    MeasurementSparseCell,
    is_structural_missing_measurement_cell,
)
from openhcs.core.measurements.measurement_sparse_columnar_rows import MeasurementSparseColumnarRows
from openhcs.core.measurements.runtime_measurements import MeasurementScope
from openhcs.core.payload.field_spec import FieldSpec
from openhcs.core.payload.runtime_identifier import normalize_runtime_identifier
from openhcs.core.payload.runtime_tabular_values import ColumnarRows
from openhcs.interop.cellprofiler.cellprofiler_literals import CellProfilerLiteralEnumMixin
from openhcs.interop.cellprofiler.measurement_dialect import (
    CELLPROFILER_MEASUREMENT_DIALECT,
    CellProfilerMeasurementDialect,
)

_CELLPROFILER_METADATA_TEMPLATE = re.compile(r"\\g<(?P<name>[A-Za-z_][A-Za-z0-9_]*)>")


_EnumT = TypeVar("_EnumT", bound=Enum)


class SpreadsheetDelimiter(CellProfilerLiteralEnumMixin, str, Enum):
    """Supported CellProfiler spreadsheet delimiters."""

    COMMA = ","
    TAB = "\t"

    @classmethod
    def from_cellprofiler(cls, value: str) -> SpreadsheetDelimiter:
        """Parse one CellProfiler delimiter setting."""

        normalized = value.strip().casefold()
        for member in cls:
            if normalized in member.cellprofiler_literals:
                return member
        raise ValueError(f"Unsupported spreadsheet delimiter {value!r}.")

    @property
    def default_suffix(self) -> str:
        """Return the conventional suffix for this delimiter."""

        return ".csv" if self is SpreadsheetDelimiter.COMMA else ".txt"


class SpreadsheetNanRepresentationFromCellprofilerDispatchCase(
    KeyedAutoRegistry,
    registry_key="case",
):
    __registry__: ClassVar[dict[object, type[SpreadsheetNanRepresentationFromCellprofilerDispatchCase]]] = {}

    @abstractmethod
    def apply(_dispatch_strategy, cls, value):
        raise NotImplementedError


class NanSpreadsheetNanRepresentationFromCellprofilerDispatchCase(SpreadsheetNanRepresentationFromCellprofilerDispatchCase):
    case = 'nan'

    def apply(_dispatch_strategy, cls, value):
        return cls.NAN


class NullSpreadsheetNanRepresentationFromCellprofilerDispatchCase(SpreadsheetNanRepresentationFromCellprofilerDispatchCase):
    case = 'null'

    def apply(_dispatch_strategy, cls, value):
        return cls.NULL


class NullsSpreadsheetNanRepresentationFromCellprofilerDispatchCase(NullSpreadsheetNanRepresentationFromCellprofilerDispatchCase):
    case = 'nulls'


class SpreadsheetNanRepresentation(str, Enum):
    """How non-finite numeric values appear in spreadsheet cells."""

    NAN = "nan"
    NULL = "null"

    @classmethod
    def from_cellprofiler(cls, value: str) -> SpreadsheetNanRepresentation:
        """Parse one CellProfiler NaN/Inf representation setting."""

        normalized = value.strip().casefold()
        _dispatch_case_type = SpreadsheetNanRepresentationFromCellprofilerDispatchCase.__registry__.get(normalized)
        if _dispatch_case_type is None:
            raise ValueError(f'Unsupported spreadsheet NaN representation {value!r}.')
        return _dispatch_case_type().apply(cls, value)


@dataclass(frozen=True, slots=True)
class SpreadsheetColumnSelection:
    """One CellProfiler subject/measurement column selection."""

    subject: str
    feature: str

    def __post_init__(self) -> None:
        if not self.subject.strip() or not self.feature.strip():
            raise ValueError(
                "SpreadsheetColumnSelection subject and feature must be non-empty."
            )

    @classmethod
    def from_cellprofiler(
        cls,
        value: str,
    ) -> tuple[SpreadsheetColumnSelection, ...]:
        """Parse CellProfiler's comma-separated ``subject|feature`` value."""

        selections: list[SpreadsheetColumnSelection] = []
        for token in value.split(","):
            token = token.strip()
            if not token:
                continue
            parts = tuple(part.strip() for part in token.split("|", 1))
            if len(parts) != 2:
                raise ValueError(
                    "Spreadsheet measurement selections must use "
                    f"'subject|feature', got {token!r}."
                )
            subject, feature = parts
            if subject.casefold() == "none" and feature.casefold() == "none":
                continue
            selections.append(cls(subject, feature))
        return tuple(selections)

    def matches(self, subject: str, feature: str) -> bool:
        """Return whether this selection addresses one projected column."""

        return normalize_runtime_identifier(
            self.subject
        ) == normalize_runtime_identifier(subject) and normalize_runtime_identifier(
            self.feature
        ) == normalize_runtime_identifier(
            feature
        )


@dataclass(frozen=True, slots=True)
class SpreadsheetFileSelection:
    """One output file and the measurement subjects rendered into it."""

    subjects: tuple[str, ...]
    file_name: str

    relationship_subject_name: ClassVar[str] = "Object relationships"
    experiment_subject_name: ClassVar[str] = CELLPROFILER_MEASUREMENT_DIALECT.scope_name(MeasurementScope.RUN)

    @classmethod
    def for_subject(
        cls,
        subject: str,
        delimiter: SpreadsheetDelimiter,
    ) -> SpreadsheetFileSelection:
        """Derive one automatic file from its declared measurement subject."""
        return cls(
            (subject,),
            f"{subject}{_coerce_enum(SpreadsheetDelimiter, delimiter).default_suffix}",
        )

    @classmethod
    def admits_subject(
        cls,
        subject: str,
        *,
        export_all_measurement_types: bool,
        file_selections: tuple[SpreadsheetFileSelection, ...],
    ) -> bool:
        """Determine subject demand from the actual declared file consumers."""
        return export_all_measurement_types or any(
            subject in selection.subjects for selection in file_selections
        )

    @classmethod
    def measurement_subjects(
        cls,
        *,
        export_all_measurement_types: bool,
        file_selections: tuple[SpreadsheetFileSelection, ...],
        calculates_aggregates: bool,
    ) -> frozenset[str] | None:
        """Derive consumed subjects while retaining Image metadata dependencies."""
        if export_all_measurement_types or calculates_aggregates:
            return None
        return frozenset(
            (
                "Image",
                *(
                    subject
                    for selection in file_selections
                    for subject in selection.subjects
                ),
            )
        )

    @classmethod
    def reference_mean_subjects(
        cls,
        image_rows: ColumnarRows | None,
        object_subjects: tuple[str, ...],
    ) -> frozenset[str]:
        """Derive object dependencies from the admitted Image feature grammar."""
        columns = () if image_rows is None else image_rows.columns
        references = tuple(
            name
            for name in columns
            if CellProfilerMeasurementDialect.row_identity_contract.is_aggregate_sample_number_reference(name)
        )
        return frozenset(
            subject
            for subject in object_subjects
            if any(name.startswith(f"Mean_{subject}_") for name in references)
        )

    def __post_init__(self) -> None:
        subjects = tuple(dict.fromkeys(subject.strip() for subject in self.subjects))
        if not subjects or any(not subject for subject in subjects):
            raise ValueError(
                "SpreadsheetFileSelection.subjects must contain non-empty names."
            )
        file_name = self.file_name.strip()
        if not file_name:
            raise ValueError("SpreadsheetFileSelection.file_name cannot be empty.")
        object.__setattr__(self, "subjects", subjects)
        object.__setattr__(self, "file_name", file_name)

    def combined_rows(
        self,
        selected_tables: tuple[tuple[str, ColumnarRows], ...],
    ) -> ColumnarRows:
        if len(selected_tables) == 1:
            return selected_tables[0][1]
        image_field = CellProfilerMeasurementDialect.row_identity_contract.sample_number_field
        grouped: list[tuple[str, ColumnarRows, OrderedDict[object, list[int]]]] = []
        image_counts: OrderedDict[object, int] = OrderedDict()
        for subject, rows in selected_tables:
            rows_by_image: OrderedDict[object, list[int]] = OrderedDict()
            if image_field not in rows.columns and len(rows):
                raise ValueError(
                    "Combined spreadsheet subjects require a producer-declared "
                    f"{image_field!r} on every {subject!r} row."
                )
            image_numbers = (
                rows.column_values(image_field) if image_field in rows.columns else ()
            )
            for index, image_number in enumerate(image_numbers):
                if is_structural_missing_measurement_cell(image_number):
                    raise ValueError(
                        "Combined spreadsheet subjects require a producer-declared "
                        f"{image_field!r} on every {subject!r} row."
                    )
                indexes = rows_by_image.setdefault(image_number, [])
                indexes.append(index)
                image_counts[image_number] = max(
                    image_counts.get(image_number, 0), len(indexes)
                )
            grouped.append((subject, rows, rows_by_image))

        offsets: dict[object, int] = {}
        image_values: list[object] = []
        for image_number, count in image_counts.items():
            offsets[image_number] = len(image_values)
            image_values.extend([image_number] * count)
        columns: dict[str, np.ndarray] = {}
        if image_values:
            columns[image_field] = ColumnarRows.column_array(image_values)
        for subject, rows, rows_by_image in grouped:
            source_indexes = np.asarray(
                [index for indexes in rows_by_image.values() for index in indexes],
                dtype=np.intp,
            )
            target_indexes = np.asarray(
                [
                    offsets[image_number] + ordinal
                    for image_number, indexes in rows_by_image.items()
                    for ordinal in range(len(indexes))
                ],
                dtype=np.intp,
            )
            for field_name in rows.columns:
                if field_name == image_field:
                    continue
                values = ColumnarRows.column_array(rows.column_values(field_name))[
                    source_indexes
                ]
                present = MeasurementSparseColumnarRows.present_mask(values)
                if not np.any(present):
                    continue
                name = f"{subject}_{field_name}"
                if (
                    name not in columns
                    and len(target_indexes) == len(image_values)
                    and bool(np.all(present))
                ):
                    # Match the scalar values produced by the sparse object
                    # assignment while retaining native numeric storage.
                    if (
                        np.issubdtype(values.dtype, np.floating)
                        and values.dtype.itemsize < 8
                    ):
                        values = values.astype(np.float64)
                    elif (
                        np.issubdtype(values.dtype, np.complexfloating)
                        and values.dtype.itemsize < 16
                    ):
                        values = values.astype(np.complex128)
                    elif not (
                        np.issubdtype(values.dtype, np.bool_)
                        or np.issubdtype(values.dtype, np.number)
                        or np.issubdtype(values.dtype, np.character)
                        or values.dtype == np.dtype(object)
                    ):
                        values = values.astype(object)
                    dense = np.empty_like(values)
                    dense[target_indexes] = values
                    columns[name] = dense
                    continue
                if name not in columns:
                    columns[name] = np.empty(len(image_values), dtype=object)
                    columns[name].fill(MEASUREMENT_SPARSE_CELL)
                columns[name][target_indexes[present]] = values[present]
        # Native headers follow the first row where a field is present, then
        # the declared subject/field order within that row.
        names = tuple(
            sorted(
                columns,
                key=lambda name: next(
                    index
                    for index, value in enumerate(columns[name])
                    if not is_structural_missing_measurement_cell(value)
                ),
            )
        )
        return MeasurementSparseColumnarRows(
            {name: columns[name] for name in names},
            fields=tuple(FieldSpec(name, required=False) for name in names),
        )

    def header_rows(
        self, rows: ColumnarRows, *, active_subjects: tuple[str, ...],
    ) -> tuple[tuple[str, ...], ...]:
        """Derive native headers in their existing first-present field order."""

        return self.csv_schema(
            rows,
            active_subjects=active_subjects,
        )[1]

    def csv_schema(
        self,
        rows: ColumnarRows,
        *,
        active_subjects: tuple[str, ...],
        columns: Sequence[str] | None = None,
    ) -> tuple[tuple[str, ...], tuple[tuple[str, ...], ...]]:
        """Own both physical column order and contextual header projection."""
        if columns is None:
            present_fields = []
            for position, name in enumerate(rows.columns):
                values = rows.column_values(name)
                first = next(
                    (
                        index
                        for index, value in enumerate(values)
                        if not is_structural_missing_measurement_cell(value)
                    ),
                    None,
                )
                if first is not None:
                    present_fields.append((first, position, name))
            columns = tuple(name for _first, _position, name in sorted(present_fields))
        else:
            columns = tuple(columns)
        header_rows = (columns,)
        if len(active_subjects) > 1:
            bindings = []
            subjects = sorted(active_subjects, key=len, reverse=True)
            image_field = CellProfilerMeasurementDialect.row_identity_contract.sample_number_field
            for name in columns:
                if name == image_field:
                    bindings.append(("Image", name))
                    continue
                subject = next(
                    (subject for subject in subjects if name.startswith(f"{subject}_")),
                    None,
                )
                if subject is None:
                    raise ValueError(
                        f"Combined spreadsheet column {name!r} has no declared subject."
                    )
                bindings.append((subject, name[len(subject) + 1 :]))
            header_rows = tuple(zip(*bindings))
        return columns, header_rows

    def prepare_csv(
        self,
        rows: ColumnarRows,
        *,
        active_subjects: tuple[str, ...],
        delimiter: SpreadsheetDelimiter,
        nan_representation: SpreadsheetNanRepresentation,
    ) -> ColumnarCsvOutput:
        """Retain correlated rows and declared formatting until materialization."""
        return ColumnarCsvOutput(
            path=self.file_name,
            content=rows,
            options=CellProfilerSpreadsheetCsvOptions(
                selection=self,
                active_subjects=active_subjects,
                delimiter=delimiter,
                nan_representation=nan_representation,
            ),
        )

    def render_csv(
        self,
        rows: ColumnarRows,
        *,
        active_subjects: tuple[str, ...],
        delimiter: SpreadsheetDelimiter,
        nan_representation: SpreadsheetNanRepresentation,
    ) -> str:
        """Realized view of this selection's canonical typed CSV output."""
        output = self.prepare_csv(
            rows, active_subjects=active_subjects, delimiter=delimiter,
            nan_representation=nan_representation,
        )
        return output.options.render(output.content)


@dataclass(frozen=True, kw_only=True)
class CellProfilerSpreadsheetCsvOptions(CsvOptions):
    """CellProfiler CSV dialect and header semantics on the writer-option family."""

    selection: SpreadsheetFileSelection
    active_subjects: tuple[str, ...]
    delimiter: SpreadsheetDelimiter
    nan_representation: SpreadsheetNanRepresentation

    def csv_schema(
        self, rows: ColumnarRows,
    ) -> tuple[tuple[str, ...], tuple[tuple[str, ...], ...]]:
        columns, headers = self.selection.csv_schema(
            rows,
            active_subjects=self.active_subjects,
            columns=self.fields,
        )
        return columns, headers if columns else ()

    def read_csv(self, text: str):
        return csv.reader(io.StringIO(text, newline=""), delimiter=self.delimiter.value)

    def render_parts(
        self,
        data: ColumnarRows,
        *,
        schema: tuple[tuple[str, ...], tuple[tuple[str, ...], ...]] | None = None,
    ) -> tuple[str, str]:

        columns, headers = self.csv_schema(data) if schema is None else schema
        values = tuple(
            data.column_values(name) if name in data.columns else None
            for name in columns
        )
        policy = (
            self.delimiter.value,
            Real,
            self.nan_representation is SpreadsheetNanRepresentation.NULL,
            headers,
            MeasurementSparseCell,
        )
        return (
            _render_native_csv(values, columns, 0, *policy),
            _render_native_csv(values, columns, data.row_count(), *policy),
        )

    def render(self, data: ColumnarRows) -> str:
        return self.render_parts(data)[1]


def cellprofiler_metadata_template(value: str) -> str:
    """Translate CellProfiler metadata references into a public string template."""

    return _CELLPROFILER_METADATA_TEMPLATE.sub(
        lambda match: "{" + match.group("name") + "}",
        value.strip(),
    )


def cellprofiler_output_directory(value: str) -> str:
    """Parse a CellProfiler output-folder setting as a relative bundle directory."""

    location, separator, relative = value.partition("|")
    if not separator:
        raise ValueError(
            "Spreadsheet output location must contain a CellProfiler folder choice."
        )
    if location.strip().casefold() not in {
        "default output folder",
        "default output folder sub-folder",
    }:
        raise ValueError(
            "Spreadsheet export supports only Default Output Folder locations, got "
            f"{location!r}."
        )
    normalized = cellprofiler_metadata_template(relative).replace("\\", "/")
    if normalized in {"", "."}:
        return ""
    return normalized.strip("/")


def _coerce_enum(enum_type: type[_EnumT], value: object) -> _EnumT:
    if isinstance(value, enum_type):
        return value
    return enum_type(value)
