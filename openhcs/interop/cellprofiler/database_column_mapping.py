from __future__ import annotations

import re
from collections.abc import Iterator, Mapping, Sequence
from dataclasses import dataclass, field
from enum import Enum
from hashlib import md5
from types import MappingProxyType
from typing import ClassVar

from arraypipe.measurements.measurement_sparse_columnar_rows import MeasurementSparseColumnarRows
from arraypipe.measurements.runtime_measurements import (
    MeasurementSubject,
    ObjectCoreMeasurementFeature,
)
from arraypipe.payload.field_spec import FieldSpec
from arraypipe.payload.runtime_tabular_values import ColumnarRows


class CellProfilerExperimentProjectionField(Enum):
    """Pipeline-level fields CellProfiler declares for every database export."""

    PIPELINE = ("Pipeline_Pipeline", bytes, True)
    VERSION = ("CellProfiler_Version", str, True)
    RUN_TIMESTAMP = ("Run_Timestamp", str, True)
    MODIFICATION_TIMESTAMP = ("Modification_Timestamp", str, True)

    def __init__(
        self,
        field_name: str,
        dtype: type[object],
        volatile_value: bool,
    ):
        self.field_name = field_name
        self.dtype = dtype
        self.volatile_value = volatile_value

    @property
    def field_spec(self) -> FieldSpec:
        return FieldSpec(self.field_name, self.dtype, required=False)


class CellProfilerImageStructuralFieldFamily(Enum):
    """Exact CellProfiler image-table fields that are not measurements."""

    CHANNEL = "Channel"
    EXECUTION_TIME = "ExecutionTime"
    FILE_NAME = "FileName"
    FRAME = "Frame"
    GROUP = "Group"
    HEIGHT = "Height"
    IMAGE_QUALITY_SCALING = "ImageQuality_Scaling"
    IMAGE_SET = "ImageSet"
    MD5_DIGEST = "MD5Digest"
    MODULE_ERROR = "ModuleError"
    PATH_NAME = "PathName"
    SCALING = "Scaling"
    SERIES = "Series"
    URL = "URL"
    WIDTH = "Width"

    @property
    def field_name(self) -> str:
        return str(self.value)

    @property
    def field_prefix(self) -> str:
        return f"{self.field_name}_"

    def qualified_name(self, qualifier: str) -> str:
        return f"{self.field_prefix}{qualifier}"


class CellProfilerSourceImageProjectionField(Enum):
    """Per-channel source fields declared by CellProfiler database export."""

    FRAME = (CellProfilerImageStructuralFieldFamily.FRAME, int)
    HEIGHT = (CellProfilerImageStructuralFieldFamily.HEIGHT, int)
    MD5_DIGEST = (CellProfilerImageStructuralFieldFamily.MD5_DIGEST, str)
    SCALING = (CellProfilerImageStructuralFieldFamily.SCALING, float)
    SERIES = (CellProfilerImageStructuralFieldFamily.SERIES, int)
    URL = (CellProfilerImageStructuralFieldFamily.URL, str)
    WIDTH = (CellProfilerImageStructuralFieldFamily.WIDTH, int)

    def __init__(
        self,
        family: CellProfilerImageStructuralFieldFamily,
        dtype: type[object],
    ):
        self.family = family
        self.field_name = family.field_name
        self.dtype = dtype

    @property
    def field_spec(self) -> FieldSpec:
        return FieldSpec(self.field_name, self.dtype, required=False)


class CellProfilerObjectCoreMeasurementFeature(str, Enum):
    """CellProfiler names for generic core object-measurement features."""

    OBJECT_NUMBER = "Number_Object_Number"
    CENTER_X = "Location_Center_X"
    CENTER_Y = "Location_Center_Y"
    CENTER_Z = "Location_Center_Z"

    @property
    def core_feature(self) -> ObjectCoreMeasurementFeature:
        return ObjectCoreMeasurementFeature[self.name]


class CellProfilerImageAggregateStatistic(str, Enum):
    """CellProfiler names for object statistics projected onto image rows."""

    MEAN = "Mean"
    MEDIAN = "Median"
    STANDARD_DEVIATION = "StDev"

    @property
    def field_prefix(self) -> str:
        return f"{self.value}_"

    @classmethod
    def for_field_name(
        cls,
        field_name: str,
    ) -> CellProfilerImageAggregateStatistic | None:
        """Return the declared aggregate statistic owning an external field."""

        return next(
            (
                statistic
                for statistic in cls
                if field_name.startswith(statistic.field_prefix)
            ),
            None,
        )


@dataclass(frozen=True, slots=True)
class CellProfilerProjectedTable:
    """One CP-local external table with exact raw field names."""

    table_name: str
    rows: ColumnarRows
    columns: tuple[FieldSpec, ...]
    subject: MeasurementSubject | None = None

    def __post_init__(self) -> None:
        if not self.table_name:
            raise ValueError("CellProfilerProjectedTable.table_name cannot be empty.")
        declared_columns = tuple(self.columns)
        columns = FieldSpec.merge_exact(
            (declared_columns,),
            context=f"CellProfiler projected table {self.table_name!r} columns",
        )
        if len(columns) != len(declared_columns):
            duplicate_names = tuple(
                dict.fromkeys(
                    field_spec.name
                    for field_spec in declared_columns
                    if sum(
                        candidate.name == field_spec.name
                        for candidate in declared_columns
                    )
                    > 1
                )
            )
            raise ValueError(
                f"CellProfiler projected table {self.table_name!r} declares "
                f"duplicate fields {duplicate_names!r}."
            )
        declared_names = frozenset(field_spec.name for field_spec in columns)
        self.rows.validate_fields()
        row_names = tuple(self.rows.columns)
        undeclared = tuple(name for name in row_names if name not in declared_names)
        if undeclared:
            raise ValueError(
                f"CellProfiler projected table {self.table_name!r} rows "
                f"contain undeclared fields {undeclared!r}."
            )
        object.__setattr__(self, "columns", columns)

    @classmethod
    def from_columnar_batches(
        cls,
        *,
        table_name: str,
        batches: Sequence[ColumnarRows],
        columns: tuple[FieldSpec, ...],
        identity_fields: tuple[str, ...],
        subject: MeasurementSubject | None = None,
    ) -> CellProfilerProjectedTable:
        """Build one projected table by joining columnar batches on identity fields."""
        non_empty_batches = batches or (
            MeasurementSparseColumnarRows(
                MappingProxyType({field.name: () for field in columns}),
                fields=columns,
            ),
        )
        return cls(
            table_name=table_name,
            rows=MeasurementSparseColumnarRows.from_columnar_batches(
                non_empty_batches,
                identity_fields=identity_fields,
                values_equal=lambda left, right: bool(left == right),
            ),
            columns=columns,
            subject=subject,
        )

    def for_table_build(self, settings):
        """Handle table presence for CellProfilerAnalystProjectionBuilder.build."""
        if self.subject is not None and self.subject.for_subject_build(settings):
            yield self


@dataclass(frozen=True, slots=True)
class CellProfilerColumnNameMapping:
    """Deterministic CellProfiler mapping for one complete database schema."""

    maximum_length: int
    source_names: tuple[str, ...]
    _mapped_names: Mapping[str, str] = field(init=False, repr=False, compare=False)

    _VALID_NAME: ClassVar[re.Pattern[str]] = re.compile(r"^[0-9A-Za-z_$]+$")
    _REMOVAL_GROUPS: ClassVar[tuple[str, ...]] = (
        "aeiou",
        "bcdfghjklmnpqrstvwxyz",
        "ABCDEFGHIJKLMNOPQRSTUVWXYZ",
    )

    def __post_init__(self) -> None:
        if isinstance(self.maximum_length, bool):
            raise TypeError(
                "CellProfilerColumnNameMapping.maximum_length must be an integer."
            )
        if not 10 <= self.maximum_length <= 64:
            raise ValueError(
                "CellProfilerColumnNameMapping.maximum_length must be between "
                "10 and 64."
            )
        source_names = tuple(dict.fromkeys(self.source_names))
        if any(not isinstance(name, str) or not name for name in source_names):
            raise ValueError(
                "CellProfilerColumnNameMapping.source_names requires non-empty "
                "strings."
            )
        object.__setattr__(self, "source_names", source_names)
        object.__setattr__(
            self,
            "_mapped_names",
            MappingProxyType(self._map_source_names(source_names)),
        )

    def render(self, source_name: str) -> str:
        """Return the mapped external name for a registered schema field."""

        try:
            return self._mapped_names[source_name]
        except KeyError as exc:
            raise ValueError(
                "CellProfiler database rendering encountered a field absent "
                f"from the complete schema mapping: {source_name!r}."
            ) from exc

    def source(self, external_name: str) -> str:
        """Return the unique schema field rendered as ``external_name``."""

        matches = tuple(
            source_name
            for source_name, rendered_name in self._mapped_names.items()
            if rendered_name == external_name
        )
        if len(matches) != 1:
            raise ValueError(
                "CellProfiler database projection cannot invert external field "
                f"{external_name!r}; matching schema fields={matches!r}."
            )
        return matches[0]

    def _map_source_names(self, source_names: Sequence[str]) -> dict[str, str]:
        mapped_names = {name: name for name in source_names}
        source_by_external = {name: name for name in source_names}
        problem_names = tuple(
            name
            for name in sorted(source_names)
            if len(name) > self.maximum_length
            or self._VALID_NAME.fullmatch(name) is None
        )
        for original_name in problem_names:
            source_name = source_by_external[original_name]
            external_name = original_name
            if self._VALID_NAME.fullmatch(external_name) is None:
                external_name = re.sub(r"[^0-9A-Za-z_$]", "_", external_name)
                if external_name in source_by_external:
                    suffix = 1
                    while f"{external_name}{suffix}" in source_by_external:
                        suffix += 1
                    external_name = f"{external_name}{suffix}"

            starting_name = external_name
            starting_positions = tuple(
                position for position in (external_name.find("_"), 0) if position != -1
            )
            for starting_position in starting_positions:
                characters_to_remove = len(external_name) - self.maximum_length
                removed = 0
                if characters_to_remove > 0:
                    for removal_group in self._REMOVAL_GROUPS:
                        for index in range(
                            len(external_name) - 1,
                            starting_position - 1,
                            -1,
                        ):
                            if external_name[index] not in removal_group:
                                continue
                            external_name = (
                                external_name[:index] + external_name[index + 1 :]
                            )
                            removed += 1
                            if removed == characters_to_remove:
                                break
                        if removed == characters_to_remove:
                            break

                random_numbers = None
                while external_name in source_by_external:
                    if random_numbers is None:
                        random_numbers = self._random_numbers(starting_name)
                    external_name = starting_name
                    while len(external_name) > self.maximum_length:
                        index = next(random_numbers) % len(external_name)
                        external_name = (
                            external_name[:index] + external_name[index + 1 :]
                        )

            source_by_external.pop(original_name)
            source_by_external[external_name] = source_name
            mapped_names[source_name] = external_name
        return mapped_names

    @staticmethod
    def _random_numbers(seed: str) -> Iterator[int]:
        digest_state = md5(usedforsecurity=False)
        digest_state.update(seed.encode())
        while True:
            digest = digest_state.digest()
            digest_state.update(digest)
            yield digest[0] + 256 * digest[1]
