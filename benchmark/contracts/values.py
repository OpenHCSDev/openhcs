"""Shared benchmark value contracts and boundary coercers."""

from __future__ import annotations

from collections.abc import Mapping, Sequence
from functools import singledispatch
from pathlib import Path
from types import NoneType
from typing import TypeAlias

from openhcs.core.boundary_coercion import (
    coerce_float as coerce_benchmark_float,
    coerce_int as coerce_benchmark_int,
    coerce_mapping as coerce_benchmark_mapping,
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
    raise TypeError(
        f"Unsupported benchmark provenance value type: {type(value).__name__}"
    )


@coerce_benchmark_provenance_value.register(NoneType)
def _(value: None) -> BenchmarkProvenanceValue:
    return None


@coerce_benchmark_provenance_value.register(bool)
def _(value: bool) -> BenchmarkProvenanceValue:
    return value


@coerce_benchmark_provenance_value.register(int)
def _(value: int) -> BenchmarkProvenanceValue:
    return value


@coerce_benchmark_provenance_value.register(float)
def _(value: float) -> BenchmarkProvenanceValue:
    return value


@coerce_benchmark_provenance_value.register(str)
def _(value: str) -> BenchmarkProvenanceValue:
    return value


@coerce_benchmark_provenance_value.register(Path)
def _(value: Path) -> BenchmarkProvenanceValue:
    return value


@coerce_benchmark_provenance_value.register(Sequence)
def _(value: Sequence[object]) -> BenchmarkProvenanceValue:
    return tuple(coerce_benchmark_provenance_value(item) for item in value)


@coerce_benchmark_provenance_value.register(bytes)
def _(value: bytes) -> BenchmarkProvenanceValue:
    raise TypeError("Bytes is not a benchmark provenance value")


@coerce_benchmark_provenance_value.register(Mapping)
def _(value: Mapping[str, object]) -> BenchmarkProvenanceValue:
    return {
        str(key): coerce_benchmark_provenance_value(item)
        for key, item in value.items()
    }


def coerce_benchmark_provenance_map(
    mapping: Mapping[str, object],
) -> dict[str, BenchmarkProvenanceValue]:
    return {
        str(key): coerce_benchmark_provenance_value(value)
        for key, value in mapping.items()
    }


__all__ = [
    "BenchmarkMetricMap",
    "BenchmarkMetricValue",
    "BenchmarkParameterMap",
    "BenchmarkParameterValue",
    "BenchmarkProvenanceMap",
    "BenchmarkProvenanceValue",
    "BenchmarkScalarValue",
    "coerce_benchmark_float",
    "coerce_benchmark_int",
    "coerce_benchmark_mapping",
    "coerce_benchmark_path",
    "coerce_benchmark_provenance_map",
    "coerce_benchmark_provenance_value",
    "coerce_benchmark_sequence",
    "coerce_benchmark_str",
]
