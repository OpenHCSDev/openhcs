"""Shared benchmark value contracts and boundary coercers."""

from __future__ import annotations

from collections.abc import Mapping, Sequence
from functools import singledispatch
from pathlib import Path
from typing import TypeAlias

from openhcs.core.boundary_coercion import (
    coerce_float as coerce_benchmark_float,
    coerce_int as coerce_benchmark_int,
    coerce_mapping as coerce_benchmark_mapping,
    coerce_opt_mapping as coerce_optional_benchmark_mapping,
    coerce_opt_sequence as coerce_optional_benchmark_sequence,
    coerce_opt_str as coerce_optional_benchmark_str,
    coerce_path as coerce_benchmark_path,
    coerce_sequence as coerce_benchmark_sequence,
    coerce_str as coerce_benchmark_str,
)

BenchmarkScalarValue: TypeAlias = str | int | float | bool | None
BenchmarkParameterValue: TypeAlias = (
    BenchmarkScalarValue
    | Path
    | tuple["BenchmarkParameterValue", ...]
    | Mapping[str, "BenchmarkParameterValue"]
)
BenchmarkParameterMap: TypeAlias = Mapping[str, BenchmarkParameterValue]
BenchmarkMetricValue: TypeAlias = BenchmarkScalarValue
BenchmarkMetricMap: TypeAlias = Mapping[str, BenchmarkMetricValue]
BenchmarkProvenanceValue: TypeAlias = BenchmarkParameterValue
BenchmarkProvenanceMap: TypeAlias = Mapping[str, BenchmarkProvenanceValue]


@singledispatch
def coerce_benchmark_provenance_value(value: object) -> BenchmarkProvenanceValue:
    raise TypeError(f"Unsupported benchmark provenance value type: {type(value).__name__}")


@coerce_benchmark_provenance_value.register(type(None) | bool | int | float | str | Path)
def _(value: None | bool | int | float | str | Path) -> BenchmarkProvenanceValue:
    return value


@coerce_benchmark_provenance_value.register(Mapping)
def _(value: Mapping[object, object]) -> BenchmarkProvenanceValue:
    return coerce_benchmark_provenance_map(value)


@coerce_benchmark_provenance_value.register(Sequence)
def _(value: Sequence[object]) -> BenchmarkProvenanceValue:
    return tuple(coerce_benchmark_provenance_value(item) for item in value)


def coerce_benchmark_provenance_map(mapping: object) -> dict[str, BenchmarkProvenanceValue]:
    return {k: coerce_benchmark_provenance_value(v) for k, v in coerce_benchmark_mapping(mapping).items()}
