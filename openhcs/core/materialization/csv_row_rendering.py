from __future__ import annotations

import csv
import io
from collections.abc import Mapping, Sequence
from dataclasses import is_dataclass

import pandas as pd

from openhcs.core.materialization.csv_outputs import _csv_header, _render_csv_rows
from openhcs.core.materialization.options import CsvOptions
from openhcs.core.materialization.outputs import (
    MaterializationValue,
    TabularRowsAuthority,
    tabular_row_from_payload,
)


def csv_render(data: MaterializationValue, options: CsvOptions) -> str:
    """Render data through the CSV format owner (public API replacing CsvOptions.render)."""
    rendered = options.render(data)
    return _render_csv(data, options) if rendered is None else rendered


def _render_csv(data: MaterializationValue, options: CsvOptions) -> str:
    if isinstance(data, pd.DataFrame):
        return data.set_axis(
            _csv_header(tuple(str(column) for column in data.columns)), axis=1
        ).to_csv(index=False)

    if direct_rows := _direct_csv_mapping_rows(data, options):
        rows, fieldnames = direct_rows
        return _render_csv_rows(rows, fieldnames)
    if direct_object_rows := _direct_csv_object_rows(data, options):
        rows, fieldnames = direct_object_rows
        return _render_csv_object_rows(rows, fieldnames)

    rows = TabularRowsAuthority.build(data, options)
    if rows.declared_fieldnames:
        return _render_csv_rows(rows, rows.declared_fieldnames)
    if not rows and options.fields:
        return _render_csv_rows((), tuple(options.fields))
    if not rows:
        return pd.DataFrame(rows).to_csv(index=False)
    return _render_csv_rows(rows, options.resolved_fieldnames(rows))


def _direct_csv_mapping_rows(
    data: MaterializationValue,
    options: CsvOptions,
) -> tuple[Sequence[Mapping], tuple[str, ...]] | None:
    """Return existing mapping rows when generic extraction would be a no-op."""
    rows = options.direct_rows_if_unextracted(data)
    if rows is None:
        return None
    if not rows:
        if options.fields:
            return rows, tuple(options.fields)
        return None
    first_row = rows[0]
    if not isinstance(first_row, Mapping):
        return None

    fieldnames = options.resolved_fieldnames(data)
    if (
        TabularRowsAuthority.SLICE_INDEX_FIELD in fieldnames
        and TabularRowsAuthority.SLICE_INDEX_FIELD not in first_row
    ):
        return None
    return data, fieldnames


def _direct_csv_object_rows(
    data: MaterializationValue,
    options: CsvOptions,
) -> tuple[Sequence, tuple[str, ...]] | None:
    """Return object rows when declared fields let us avoid dict materialization."""
    rows = options.direct_rows_if_unextracted(data)
    if rows is None or not options.has_fields():
        return None
    if not rows:
        return rows, tuple(options.fields)
    first_row = rows[0]
    if isinstance(first_row, Mapping):
        return None
    if not CsvObjectRowAuthority.accepts(first_row):
        return None
    return data, tuple(options.fields)


def _render_csv_object_rows(
    rows: Sequence,
    fieldnames: Sequence[str],
) -> str:
    output = io.StringIO()
    ordered_fieldnames = tuple(fieldnames)
    writer = csv.writer(output)
    writer.writerow(_csv_header(ordered_fieldnames))
    writer.writerows(
        CsvObjectRowAuthority.values(row, ordered_fieldnames) for row in rows
    )
    return output.getvalue()


class CsvObjectRowAuthority:
    """Read declared fields from object rows without structural probing at write time."""

    @staticmethod
    def accepts(row: MaterializationValue) -> bool:
        return is_dataclass(row)

    @staticmethod
    def values(row: MaterializationValue, fieldnames: Sequence[str]) -> tuple:
        fields = tabular_row_from_payload(row, fieldnames)
        return tuple(
            CsvObjectRowAuthority.field_value(fields, fieldname)
            for fieldname in fieldnames
        )

    @staticmethod
    def field_value(fields: Mapping, fieldname: str) -> MaterializationValue:
        if fieldname in fields:
            return fields[fieldname]
        return None
