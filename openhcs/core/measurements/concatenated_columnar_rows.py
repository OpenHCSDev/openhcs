from __future__ import annotations

from collections.abc import Callable, Iterable, Mapping, Sequence
from dataclasses import dataclass, field
from types import MappingProxyType

import numpy as np

from openhcs.core.measurements.measurement_row_materialization import (
    ColumnarMeasurementRowsAxisProjection,
    MeasurementColumnarRowsView,
    MeasurementRowsAxisProjection,
    _ColumnNamesMappingMixin,
    columnar_row_values,
)
from openhcs.core.measurements.measurement_row_values import MEASUREMENT_SPARSE_CELL
from openhcs.core.payload.field_spec import FieldSpec
from openhcs.core.payload.runtime_tabular_values import ColumnarRows


def columnar_row_count(rows: ColumnarRows) -> int:
    """Return row count for a nominal columnar payload."""
    return rows.row_count()


@dataclass(frozen=True, slots=True)
class ConcatenatedColumnarRowColumns(_ColumnNamesMappingMixin):
    """Lazy mapping over columns concatenated from multiple columnar batches."""

    row_batches: tuple[ColumnarRows, ...]
    column_names: tuple[str, ...]
    _batch_columns: tuple[Mapping[str, object], ...] = field(
        init=False,
        repr=False,
        compare=False,
    )
    _batch_row_counts: tuple[int, ...] = field(
        init=False,
        repr=False,
        compare=False,
    )
    _column_cache: dict[str, Sequence[object]] = field(
        default_factory=dict,
        init=False,
        repr=False,
        compare=False,
    )

    def __post_init__(self) -> None:
        object.__setattr__(
            self,
            "_batch_columns",
            tuple(
                MappingProxyType({str(column): column for column in row_batch.columns})
                for row_batch in self.row_batches
            ),
        )
        object.__setattr__(
            self,
            "_batch_row_counts",
            tuple(columnar_row_count(row_batch) for row_batch in self.row_batches),
        )

    @classmethod
    def from_row_batches(
        cls,
        row_batches: tuple[ColumnarRows, ...],
        fields: tuple[FieldSpec, ...],
    ) -> ConcatenatedColumnarRowColumns:
        return cls(
            row_batches=row_batches,
            column_names=tuple(field_spec.name for field_spec in fields),
        )

    def __getitem__(self, column_name: str) -> Sequence[object]:
        if column_name not in self.column_names:
            raise KeyError(column_name)
        cached = self._column_cache.get(column_name)
        if cached is not None:
            return cached
        column_batches = tuple(
            (row_batch, batch_columns.get(column_name), row_count)
            for row_batch, batch_columns, row_count in zip(
                self.row_batches,
                self._batch_columns,
                self._batch_row_counts,
                strict=True,
            )
        )
        dense_columns = None
        if all(
            column_key is not None or not row_count
            for _row_batch, column_key, row_count in column_batches
        ):
            dense_columns = tuple(
                ColumnarRows.column_array(columnar_row_values(row_batch, column_key))
                for row_batch, column_key, _row_count in column_batches
                if column_key is not None
            )
            # Preserve the sparse join's object representation at a physical
            # dtype boundary, including declarations carried by empty batches.
            if not dense_columns or any(
                column.dtype != dense_columns[0].dtype for column in dense_columns[1:]
            ):
                dense_columns = None
        if dense_columns is not None:
            values = np.concatenate(dense_columns)
        else:
            values = np.empty(sum(self._batch_row_counts), dtype=object)
            values.fill(MEASUREMENT_SPARSE_CELL)
            row_offset = 0
            for row_batch, row_count, batch_columns in zip(
                self.row_batches,
                self._batch_row_counts,
                self._batch_columns,
                strict=True,
            ):
                column_key = batch_columns.get(column_name)
                if column_key is not None:
                    values[row_offset : row_offset + row_count] = columnar_row_values(
                        row_batch,
                        column_key,
                    )
                row_offset += row_count
        self._column_cache[column_name] = values
        return values


@dataclass(slots=True)
class ConcatenatedColumnarRows(MeasurementColumnarRowsView):
    """Columnar table view over multiple columnar row batches."""

    row_batches: tuple[ColumnarRows, ...]

    def __post_init__(self) -> None:
        self.object_row_identity = ColumnarRows.common_object_row_identity(
            self.row_batches
        )
        self._fields = FieldSpec.merge_exact(
            (row_batch.fields for row_batch in self.row_batches),
            context="concatenated columnar row fields",
        )
        self._columns = ConcatenatedColumnarRowColumns.from_row_batches(
            self.row_batches,
            self._fields,
        )
        self.validate_fields()

    def __len__(self) -> int:
        return sum(columnar_row_count(row_batch) for row_batch in self.row_batches)

    def row_count(self) -> int:
        return len(self)

    def flat_row_batches(self) -> tuple[ColumnarRows, ...]:
        return self.row_batches

    def map_row_batches(
        self,
        transform: Callable[[ColumnarRows], ColumnarRows],
    ) -> ColumnarRows:
        return ConcatenatedColumnarRows(
            tuple(row_batch.map_row_batches(transform) for row_batch in self.row_batches)
        )

    def column_value_segments(
        self, column: str
    ) -> Iterable[tuple[int, Sequence[object]]]:
        if column not in self.columns:
            raise KeyError(column)
        cached = self.columns._column_cache.get(column)
        if cached is not None:
            yield 0, cached
            return
        offset = 0
        for row_batch in self.row_batches:
            if column in row_batch.columns:
                for local_offset, values in row_batch.column_value_segments(column):
                    yield offset + local_offset, values
            offset += row_batch.row_count()

    def bounded_column_values(self, column: str, row_stop: int) -> Sequence[object]:
        cached = self.columns._column_cache.get(column)
        if cached is not None:
            return cached[:row_stop]
        values = np.empty(min(max(0, row_stop), self.row_count()), dtype=object)
        values.fill(MEASUREMENT_SPARSE_CELL)
        for offset, segment in self.column_value_segments(column):
            if offset >= len(values):
                break
            count = min(len(segment), len(values) - offset)
            values[offset : offset + count] = segment[:count]
        return values

    def columnar_row_batches(
        self,
    ) -> Iterable[tuple[int, Mapping[str, Sequence[object]]]]:
        offset = 0
        for row_batch in self.row_batches:
            for count, columns in row_batch.columnar_row_batches():
                yield count, {
                    name: (
                        self.columns._column_cache[name][offset : offset + count]
                        if name in self.columns._column_cache
                        else columns[name]
                    )
                    for name in self.columns
                    if name in self.columns._column_cache or name in columns
                }
                offset += count

    @property
    def covers_declared_object_measurement_domain(self) -> bool:
        """Return whether every concatenated batch covers its declared domain."""
        return bool(self.row_batches) and all(
            row_batch.covers_declared_object_measurement_domain
            for row_batch in self.row_batches
        )

    def iter_row_mappings(self):
        for row_batch in self.row_batches:
            yield from row_batch.iter_row_mappings()


@dataclass(frozen=True, slots=True)
class ConcatenatedMeasurementRowsAxisProjection(ColumnarMeasurementRowsAxisProjection):
    """Project a concatenated table without erasing its batch schemas."""

    value_type = ConcatenatedColumnarRows
    rows: ConcatenatedColumnarRows

    def project_runtime_slice_index(
        self,
        slice_index: int,
    ) -> ConcatenatedColumnarRows:
        return ConcatenatedColumnarRows(
            tuple(
                MeasurementRowsAxisProjection.from_rows(
                    row_batch
                ).project_runtime_slice_index(slice_index)
                for row_batch in self.rows.row_batches
            )
        )

    def remap_runtime_slice_indices(
        self,
        values: Mapping[int, int],
        *,
        axisless_value: int | None = None,
    ) -> ConcatenatedColumnarRows:
        return ConcatenatedColumnarRows(
            tuple(
                MeasurementRowsAxisProjection.from_rows(
                    row_batch
                ).remap_runtime_slice_indices(
                    values,
                    axisless_value=axisless_value,
                )
                for row_batch in self.rows.row_batches
            )
        )
