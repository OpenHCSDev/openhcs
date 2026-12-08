from __future__ import annotations

import copy
import csv
import io
from collections.abc import Callable, Mapping, Sequence
from dataclasses import (
    dataclass,
    field,
    fields as dataclass_fields,
    is_dataclass,
    replace,
)
from types import MappingProxyType

import numpy as np
import pandas as pd

from openhcs.core.materialization.options import CsvOptions
from openhcs.core.materialization.outputs import (
    MaterializationValue,
    Output,
    TabularRowsAuthority,
    Utf8TextOutput,
    tabular_row_from_payload,
)
from openhcs.core.measurements.concatenated_columnar_rows import ConcatenatedColumnarRows
from openhcs.core.measurements.measurement_dialect import MeasurementDialect
from openhcs.core.measurements.measurement_row_values import (
    MEASUREMENT_SPARSE_CELL,
    is_structural_missing_measurement_cell,
)
from openhcs.core.measurements.measurement_sparse_columnar_rows import MeasurementSparseColumnarRows
from openhcs.core.payload.field_spec import FieldSpec
from openhcs.core.payload.runtime_tabular_values import (
    ColumnarRows,
    MeasurementObjectRowIdentity,
)

NONFINITE_FLOAT_CODES: tuple[tuple[int, Callable[[np.ndarray], np.ndarray], float], ...] = (
    (1, np.isnan, np.nan),
    (2, np.isposinf, np.inf),
    (3, np.isneginf, -np.inf),
)
"""Code stored for each non-finite float a CSV cell cannot spell, its test and value."""


@dataclass(frozen=True)
class ColumnarCsvOutput(Output):
    """CSV whose correlated row domain survives until file materialization.

    Headers and encoding policy are declared by the producer. Composition is
    permitted for compatible declared fields and disjoint partition domains.
    The existing field owner admits column unions; differing rendered headers
    require whole-domain formatting. Opaque text outputs are not composable.
    """

    content: ColumnarRows
    options: CsvOptions = field(default_factory=CsvOptions)

    def rendered(self) -> Utf8TextOutput:
        return Utf8TextOutput(
            path=self.path,
            content=csv_render_columnar_rows(self.content, self.options).encode("utf-8"),
            table_shape_info=self.table_shape(),
            metadata=self.metadata,
            variable_components=self.variable_components,
            sample_numbers_by_axis=self.sample_numbers_by_axis,
        )

    def table_shape(self) -> tuple[tuple[str, ...], int]:
        headers = self.options.header_rows(self.content)
        return (
            (headers[0], self.content.row_count() + len(headers) - 1)
            if headers
            else ((), 0)
        )

    def realized_for_composition(
        self,
        *,
        partition_fields: tuple[str, ...],
    ) -> RenderedColumnarCsvOutput:
        """Retain formatting, identity and physical scalar laws for composition."""
        from numbers import Real

        if not partition_fields or any(
            name not in self.content.columns for name in partition_fields
        ):
            raise ValueError(
                "CSV realization requires its declared partition identity columns."
            )
        schema = self.options.csv_schema(self.content)
        rendered_columns = schema[0]
        presence = {}
        physical_dtypes = {}
        nonfinite_codes = {}
        raw_columns = {}
        for name in self.content.columns:
            values = ColumnarRows.column_array(self.content.column_values(name))
            selected = name in rendered_columns or name in partition_fields
            mask = self.options.present_mask_if_included(
                values,
                selected=selected,
                present_mask_fn=MeasurementSparseColumnarRows.present_mask,
                any_fn=np.any,
            )
            if mask is None:
                continue
            if not bool(np.all(mask)):
                presence[name] = np.packbits(mask).tobytes()
            if (
                values.dtype.hasobject
                and name in partition_fields
                and any(
                    not (
                        value is None
                        or isinstance(value, (Real, str, bytes, bool, np.bool_))
                        or is_structural_missing_measurement_cell(value)
                    )
                    for value in values
                )
            ):
                raise TypeError(
                    "CSV partition realization requires immutable scalar cells; "
                    f"column {name!r} contains opaque mutable values."
                )
            if name in rendered_columns and name not in partition_fields:
                physical_dtypes[name] = ((len(values), values.dtype),)
                # These scalar grammars round-trip at their original precision.
                # Extended and exotic scalar grammars retain their original
                # carrier instead of guessing an inverse from display text.
                if not (
                    np.issubdtype(values.dtype, np.bool_)
                    or np.issubdtype(values.dtype, np.number)
                    or np.issubdtype(values.dtype, np.str_)
                    or values.dtype == np.dtype(object)
                ) or (
                    np.issubdtype(values.dtype, np.floating)
                    and values.dtype.itemsize > 8
                ) or (
                    np.issubdtype(values.dtype, np.complexfloating)
                    and values.dtype.itemsize > 16
                ):
                    snapshot = (
                        copy.deepcopy(values)
                        if values.dtype.hasobject
                        else np.array(values, copy=True)
                    )
                    snapshot.flags.writeable = False
                    raw_columns[name] = snapshot
                elif np.issubdtype(values.dtype, np.floating):
                    if bool(np.any(~np.isfinite(values))):
                        codes = np.zeros(len(values), dtype=np.uint8)
                        for code, is_member, _value in NONFINITE_FLOAT_CODES:
                            codes[is_member(values)] = code
                        nonfinite_codes[name] = (
                            RenderedColumnarCsvOutput.pack_nonfinite_codes(codes)
                        )
            if name in partition_fields:
                snapshot = np.array(values, copy=True)
                snapshot.flags.writeable = False
                raw_columns[name] = snapshot
        for name in rendered_columns:
            if name not in self.content.columns:
                presence[name] = np.packbits(
                    np.zeros(self.content.row_count(), dtype=bool)
                ).tobytes()
        header, text = csv_render_parts(self.options, self.content, schema=schema)
        return RenderedColumnarCsvOutput(
            path=self.path,
            content=text.encode("utf-8"),
            metadata=self.metadata,
            variable_components=self.variable_components,
            sample_numbers_by_axis=self.sample_numbers_by_axis,
            options=self.options,
            source_fields=self.content.fields,
            rendered_columns=rendered_columns,
            partition_fields=partition_fields,
            structural_presence=MappingProxyType(presence),
            physical_dtypes=MappingProxyType(physical_dtypes),
            nonfinite_codes=MappingProxyType(nonfinite_codes),
            raw_columns=MappingProxyType(raw_columns),
            data_row_count=self.content.row_count(),
            declared_object_measurement_domain_covered=self.content.covers_declared_object_measurement_domain,
            object_row_identity=self.content.object_row_identity,
            header_content=header.encode("utf-8"),
        )

    @classmethod
    def compose(
        cls,
        outputs: Sequence[ColumnarCsvOutput],
        *,
        partition_fields: tuple[str, ...],
    ) -> ColumnarCsvOutput:
        """Compose ordered independent partitions before any output is written.

        The caller derives partition fields/order from its admitted source-domain
        authority. This method does not infer independence from filenames, row
        count, subject names or an opaque byte stream.
        """

        values = tuple(outputs)
        if not values or not partition_fields:
            raise ValueError("CSV composition requires outputs and partition fields.")
        first = values[0]
        if not isinstance(first, cls):
            raise TypeError("Only columnar CSV outputs can be composed.")
        domains: set[tuple[object, ...]] = set()
        for output in values:
            if not isinstance(output, cls):
                raise TypeError("Only columnar CSV outputs can be composed.")
            if (
                not output.same_materialization_owner(first)
                or output.options != first.options
            ):
                raise ValueError(
                    "CSV partitions declare incompatible paths/schema/policy."
                )
            output.require_unnumbered_samples(
                "CSV source numbering must be composed by its existing owner."
            )
            if any(name not in output.content.columns for name in partition_fields):
                raise ValueError(
                    "CSV partitions lack their declared source identity fields."
                )
            columns = tuple(
                output.content.column_values(name) for name in partition_fields
            )
            current: set[tuple[object, ...]] = set()
            for identity in zip(*columns, strict=True):
                if any(
                    is_structural_missing_measurement_cell(value) for value in identity
                ):
                    raise ValueError("CSV partitions contain unscoped/global rows.")
                current.add(identity)
            if domains.intersection(current):
                raise ValueError("CSV partitions overlap their declared source domain.")
            domains.update(current)
        return replace(
            first,
            content=ConcatenatedColumnarRows(
                tuple(output.content for output in values)
            ),
        )


@dataclass(frozen=True, kw_only=True)
class RenderedColumnarCsvOutput(
    Utf8TextOutput, ColumnarRows, Mapping[str, Sequence[object]]
):
    """Immutable CSV with a derived formatting view and exact raw partition keys.

    Composition alone consumes the derived cells under the identical writer
    policy. Physical dtype segments restore numerical promotion on header
    mismatch; sparse nonfinite codes recover distinctions erased by NULL.
    Exotic scalar carriers and identity columns share one immutable raw owner.
    Structural presence keeps sparse schema ordering distinct from empty text.
    """

    options: CsvOptions
    source_fields: tuple[FieldSpec, ...]
    rendered_columns: tuple[str, ...]
    partition_fields: tuple[str, ...]
    structural_presence: Mapping[str, bytes]
    physical_dtypes: Mapping[str, tuple[tuple[int, np.dtype], ...]]
    nonfinite_codes: Mapping[str, bytes]
    raw_columns: Mapping[str, np.ndarray]
    data_row_count: int
    header_content: bytes
    declared_object_measurement_domain_covered: bool = False
    object_row_identity: MeasurementObjectRowIdentity | None = None
    _format_fields: tuple[FieldSpec, ...] = field(init=False, repr=False, compare=False)
    _decoded_columns: dict[str, np.ndarray] = field(
        default_factory=dict, init=False, repr=False, compare=False
    )

    def __post_init__(self) -> None:
        if not self.content.startswith(self.header_content):
            raise ValueError("Realized CSV does not contain its rendered header.")
        if self.data_row_count < 0 or tuple(self.key_columns) != self.partition_fields:
            raise ValueError(
                "Realized CSV requires its exact declared partition columns."
            )
        if any(
            len(values) != self.data_row_count for values in self.key_columns.values()
        ):
            raise ValueError(
                "Realized CSV partition columns have inconsistent row counts."
            )
        retained = frozenset(
            (*self.rendered_columns, *self.key_columns, *self.structural_presence)
        )
        fields = tuple(
            source for source in self.source_fields if source.name in retained
        )
        declared = frozenset(field.name for field in fields)
        fields += tuple(
            FieldSpec(name, str, required=False)
            for name in self.rendered_columns
            if name not in declared
        )
        object.__setattr__(self, "_format_fields", fields)

    def __getstate__(self):
        # Serialize constructor evidence, not the lazily decoded formatting view.
        return {
            item.name: (dict(value) if isinstance(value, MappingProxyType) else value)
            for item in dataclass_fields(self)
            if item.init
            for value in (getattr(self, item.name),)
        }

    def __setstate__(self, state):
        for name, value in state.items():
            object.__setattr__(self, name, value)
        object.__setattr__(
            self,
            "structural_presence",
            MappingProxyType(dict(self.structural_presence)),
        )
        for name in ("physical_dtypes", "nonfinite_codes", "raw_columns"):
            object.__setattr__(self, name, MappingProxyType(dict(getattr(self, name))))
        for values in self.raw_columns.values():
            values.flags.writeable = False
        object.__setattr__(self, "_decoded_columns", {})
        self.__post_init__()

    @staticmethod
    def pack_nonfinite_codes(codes: np.ndarray) -> bytes:
        """Encode finite/NaN/+Inf/-Inf as two bits per original float cell."""
        return np.packbits(
            np.column_stack((codes & 1, codes >> 1)).reshape(-1)
        ).tobytes()

    def column_nonfinite_codes(self, name: str) -> np.ndarray:
        bits = self.nonfinite_codes.get(name)
        if bits is None:
            return np.zeros(self.data_row_count, dtype=np.uint8)
        pairs = np.unpackbits(
            np.frombuffer(bits, dtype=np.uint8), count=2 * self.data_row_count
        ).reshape(-1, 2)
        return pairs[:, 0] | (pairs[:, 1] << 1)

    @property
    def key_columns(self) -> Mapping[str, np.ndarray]:
        """Derive raw identity columns from the one retained carrier owner."""
        return MappingProxyType(
            {
                name: self.raw_columns[name]
                for name in self.partition_fields
                if name in self.raw_columns
            }
        )

    @property
    def columns(self) -> Mapping[str, Sequence[object]]:
        return self

    @property
    def fields(self) -> tuple[FieldSpec, ...]:
        return self._format_fields

    @property
    def covers_declared_object_measurement_domain(self) -> bool:
        return self.declared_object_measurement_domain_covered

    def row_count(self) -> int:
        return self.data_row_count

    def __len__(self) -> int:
        return len(self.fields)

    def __iter__(self):
        return iter(field.name for field in self.fields)

    def __contains__(self, name: object) -> bool:
        return any(field.name == name for field in self.fields)

    def present_mask(self, name: str) -> np.ndarray:
        bits = self.structural_presence.get(name)
        if bits is None:
            return np.full(self.data_row_count, name in self, dtype=bool)
        return np.unpackbits(
            np.frombuffer(bits, dtype=np.uint8), count=self.data_row_count
        ).astype(bool)

    def __getitem__(self, name: str) -> Sequence[object]:

        if name not in self:
            raise KeyError(name)
        if name in self.raw_columns:
            return self.raw_columns[name]
        if name in self._decoded_columns:
            return self._decoded_columns[name]
        if name not in self.rendered_columns:
            values = np.empty(self.data_row_count, dtype=object)
            values.fill(MEASUREMENT_SPARSE_CELL)
            values.flags.writeable = False
            self._decoded_columns[name] = values
            return values
        reader = self.options.read_csv(self.require_text_content())
        for _ in self.options.read_csv(self.header_content.decode("utf-8")):
            next(reader)
        decoded = {column: [] for column in self.rendered_columns}
        for row in reader:
            if len(row) != len(self.rendered_columns):
                raise ValueError(
                    "Realized CSV has an inconsistent physical column count."
                )
            for column, value in zip(self.rendered_columns, row, strict=True):
                decoded[column].append(value)
        for column, cells in decoded.items():
            if len(cells) != self.data_row_count:
                raise ValueError("Realized CSV has an inconsistent physical row count.")
            if column in self.raw_columns:
                continue
            segments = []
            codes = (
                self.column_nonfinite_codes(column)
                if column in self.nonfinite_codes
                else None
            )
            offset = 0
            for count, dtype in self.physical_dtypes.get(
                column, ((len(cells), np.dtype(object)),)
            ):
                texts = cells[offset : offset + count]
                if np.issubdtype(dtype, np.bool_):
                    values = np.asarray([text == "True" for text in texts], dtype=dtype)
                elif np.issubdtype(dtype, np.number) or np.issubdtype(dtype, np.str_):
                    # NULL erases nonfinite floats; restore their exact original
                    # class/sign below before numerical dtype promotion occurs.
                    values = np.asarray(
                        (
                            [text if text else "nan" for text in texts]
                            if np.issubdtype(dtype, np.floating)
                            else texts
                        ),
                        dtype=dtype,
                    )
                else:
                    values = np.asarray(texts, dtype=object)
                if np.issubdtype(dtype, np.floating) and codes is not None:
                    original = codes[offset : offset + count]
                    for code, _is_member, value in NONFINITE_FLOAT_CODES:
                        values[original == code] = value
                segments.append(values)
                offset += count
            values = np.concatenate(segments) if segments else np.empty(0, dtype=object)
            mask = self.present_mask(column)
            if not bool(np.all(mask)):
                values = values.astype(object)
                values[~mask] = MEASUREMENT_SPARSE_CELL
            values.flags.writeable = False
            self._decoded_columns[column] = values
        return self._decoded_columns[name]

    def iter_row_mappings(self):

        names = tuple(self)
        vectors = tuple(self[name] for name in names)
        for row in zip(*vectors, strict=True):
            yield {
                name: value
                for name, value in zip(names, row, strict=True)
                if not is_structural_missing_measurement_cell(value)
            }

    @property
    def source(self) -> ColumnarCsvOutput:
        """Derive the sole rerender consumer's view from this immutable artifact."""
        return ColumnarCsvOutput(
            path=self.path,
            content=self,
            options=self.options,
            metadata=self.metadata,
            variable_components=self.variable_components,
            sample_numbers_by_axis=self.sample_numbers_by_axis,
        )

    def table_shape(self) -> tuple[tuple[str, ...], int]:
        headers = tuple(self.options.read_csv(self.header_content.decode("utf-8")))
        return (
            (tuple(headers[0]), self.data_row_count + len(headers) - 1)
            if headers
            else ((), 0)
        )

    @classmethod
    def compose(
        cls,
        outputs: Sequence[RenderedColumnarCsvOutput],
        *,
        partition_fields: tuple[str, ...],
    ) -> RenderedColumnarCsvOutput:
        values = tuple(outputs)
        if not values or any(not isinstance(output, cls) for output in values):
            raise TypeError("CSV byte composition requires realized columnar outputs.")
        first = values[0]
        if any(not output.same_materialization_owner(first) for output in values):
            raise ValueError(
                "Realized CSV partitions declare incompatible output ownership."
            )
        for output in values:
            output.require_unnumbered_samples(
                "CSV source numbering must be composed by its existing owner."
            )
        if any(
            any(name not in output.key_columns for name in partition_fields)
            for output in values
        ):
            raise ValueError(
                "Realized CSV lacks its captured raw partition identity columns."
            )
        declared_fields = FieldSpec.merge_exact(
            (output.source_fields for output in values),
            context="realized CSV source fields",
        )
        source = ColumnarCsvOutput.compose(
            tuple(
                (
                    output
                    if output.source_fields == declared_fields
                    else replace(output, source_fields=declared_fields)
                ).source
                for output in values
            ),
            partition_fields=partition_fields,
        )
        if any(
            output.header_content != first.header_content
            or output.source_fields != first.source_fields
            for output in values
        ):
            result = source.realized_for_composition(partition_fields=partition_fields)
            return replace(result, source_fields=declared_fields)
        keys = {
            name: np.concatenate(tuple(output.key_columns[name] for output in values))
            for name in partition_fields
        }
        for vector in keys.values():
            vector.flags.writeable = False
        presence = {}
        for name in first:
            if any(name in output.structural_presence for output in values):
                presence[name] = np.packbits(
                    np.concatenate(
                        tuple(output.present_mask(name) for output in values)
                    )
                ).tobytes()
        physical_dtypes = {}
        nonfinite_codes = {}
        raw_columns = dict(keys)
        for name in first.rendered_columns:
            physical_dtypes[name] = tuple(
                segment
                for output in values
                for segment in output.physical_dtypes.get(
                    name, ((output.data_row_count, np.dtype(object)),)
                )
            )
            if any(name in output.nonfinite_codes for output in values):
                codes = np.concatenate(
                    tuple(output.column_nonfinite_codes(name) for output in values)
                )
                nonfinite_codes[name] = cls.pack_nonfinite_codes(codes)
            if name not in partition_fields and any(
                name in output.raw_columns for output in values
            ):
                # Exotic columns require their exact original carrier. Other
                # numerical/display columns remain compact and undecoded.
                raw = np.concatenate(
                    tuple(output.column_values(name) for output in values)
                )
                raw.flags.writeable = False
                raw_columns[name] = raw
        return replace(
            first,
            content=first.header_content
            + b"".join(
                output.content[len(output.header_content) :] for output in values
            ),
            partition_fields=partition_fields,
            structural_presence=MappingProxyType(presence),
            physical_dtypes=MappingProxyType(physical_dtypes),
            nonfinite_codes=MappingProxyType(nonfinite_codes),
            raw_columns=MappingProxyType(raw_columns),
            data_row_count=sum(output.data_row_count for output in values),
        )


def csv_render_columnar_rows(rows: ColumnarRows, options: CsvOptions) -> str:
    """Render statically typed ColumnarRows through the CSV format owner."""
    rendered = options.render(rows)
    if rendered is not None:
        return rendered
    return _render_csv_rows(
        rows.row_mappings(),
        tuple(field.name for field in rows.fields),
    )


def csv_render(data: MaterializationValue, options: CsvOptions) -> str:
    """Render data through the CSV format owner (public API replacing CsvOptions.render)."""
    rendered = options.render(data)
    return _render_csv(data, options) if rendered is None else rendered


def csv_render_parts(
    options: CsvOptions,
    rows: ColumnarRows,
    *,
    schema: tuple[tuple[str, ...], tuple[tuple[str, ...], ...]] | None = None,
) -> tuple[str, str]:
    """Derive header and complete CSV (public API replacing CsvOptions.render_parts)."""
    rendered = options.render_parts(rows, schema=schema)
    if rendered is not None:
        return rendered
    columns, _headers = options.csv_schema(rows) if schema is None else schema
    return _render_csv_rows((), columns), csv_render_columnar_rows(rows, options)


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


def _render_csv_rows(
    rows: Sequence[Mapping],
    fieldnames: Sequence[str],
) -> str:
    output = io.StringIO()
    ordered_fieldnames = tuple(fieldnames)
    writer = csv.writer(output)
    writer.writerow(_csv_header(ordered_fieldnames))
    writer.writerows(
        tuple(row.get(fieldname) for fieldname in ordered_fieldnames) for row in rows
    )
    return output.getvalue()


def _csv_header(fieldnames: tuple[str, ...]) -> tuple[str, ...]:
    """Spell written row fields in the active domain's measurement dialect."""
    return MeasurementDialect.for_active_family().row_field_names(fieldnames)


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
