from __future__ import annotations

import math
from collections.abc import Iterable, Mapping
from dataclasses import dataclass
from typing import Any

import numpy as np

from openhcs.core.measurements.runtime_measurements import MeasurementRowAxisField
from openhcs.core.object_labels.runtime_object_label_domains import ObjectLabelDomain


@dataclass(frozen=True)
class ObjectLabelMeasurementValues:
    """Numeric measurements bound to explicit object-label identities."""

    object_ids: tuple[int, ...]
    values: np.ndarray

    def __post_init__(self) -> None:
        object_ids = ObjectLabelDomain._normalize_ids(
            self.object_ids, "ObjectLabelMeasurementValues.object_ids"
        )
        values = np.asarray(self.values, dtype=np.float64).reshape(-1)
        if len(object_ids) != values.size:
            raise ValueError(
                f"ObjectLabelMeasurementValues requires one value per object ID, got {len(object_ids)} IDs and {values.size} values."
            )
        object.__setattr__(self, "object_ids", object_ids)
        object.__setattr__(self, "values", values)

    @classmethod
    def from_label_indexed_values(
        cls, object_ids: Iterable[int], values: Any
    ) -> ObjectLabelMeasurementValues:
        """Bind dense label-indexed values where index ``label_id - 1``."""
        normalized_ids = ObjectLabelDomain._normalize_ids(
            tuple(object_ids), "ObjectLabelMeasurementValues.object_ids"
        )
        source_values = np.asarray(values, dtype=np.float64).reshape(-1)
        bound_values = np.array(
            [
                (
                    source_values[object_id - 1]
                    if object_id - 1 < source_values.size
                    else np.nan
                )
                for object_id in normalized_ids
            ],
            dtype=np.float64,
        )
        return cls(normalized_ids, bound_values)

    @classmethod
    def from_positional_values(
        cls, object_ids: Iterable[int], values: Any
    ) -> ObjectLabelMeasurementValues:
        """Bind values that are already ordered like ``object_ids``."""
        normalized_ids = ObjectLabelDomain._normalize_ids(
            tuple(object_ids), "ObjectLabelMeasurementValues.object_ids"
        )
        source_values = np.asarray(values, dtype=np.float64).reshape(-1)
        bound_values = np.full(len(normalized_ids), np.nan, dtype=np.float64)
        copied = min(source_values.size, bound_values.size)
        if copied:
            bound_values[:copied] = source_values[:copied]
        return cls(normalized_ids, bound_values)

    @classmethod
    def from_value_mapping(
        cls, object_ids: Iterable[int], values_by_object_id: Mapping[int, float]
    ) -> ObjectLabelMeasurementValues:
        """Bind sparse object-id keyed values to an explicit object domain."""
        normalized_ids = ObjectLabelDomain._normalize_ids(
            tuple(object_ids), "ObjectLabelMeasurementValues.object_ids"
        )
        return cls(
            normalized_ids,
            np.array(
                [
                    float(values_by_object_id.get(object_id, np.nan))
                    for object_id in normalized_ids
                ],
                dtype=np.float64,
            ),
        )

    def __len__(self) -> int:
        return len(self.object_ids)

    def ids_within_limits(
        self,
        *,
        min_value: float = -np.inf,
        max_value: float = np.inf,
    ) -> tuple[int, ...]:
        """Return object IDs whose finite values satisfy configured bounds."""
        if not self.object_ids:
            return ()
        hits = np.isfinite(self.values) & (self.values >= min_value) & (self.values <= max_value)
        return tuple(
            (
                object_id
                for object_id, hit in zip(self.object_ids, hits, strict=True)
                if bool(hit)
            )
        )

    def extremum_id(self, *, keep_max: bool) -> int | None:
        """Return the object ID with the finite minimum or maximum value."""
        if not self.object_ids:
            return None
        finite_indexes = np.flatnonzero(np.isfinite(self.values))
        if finite_indexes.size == 0:
            return None
        finite_values = self.values[finite_indexes]
        selected_index = finite_indexes[
            int(np.argmax(finite_values) if keep_max else np.argmin(finite_values))
        ]
        return self.object_ids[int(selected_index)]

    def dense_label_indexed(
        self, *, max_label: int | None = None, fill_value: float = np.nan
    ) -> np.ndarray:
        """Return values as a dense ``label_id - 1`` indexed vector."""
        largest_id = max(self.object_ids, default=0)
        output_size = max(largest_id, int(max_label or 0))
        output = np.full(output_size, fill_value, dtype=np.float64)
        for object_id, value in zip(self.object_ids, self.values, strict=True):
            output[object_id - 1] = value
        return output


@dataclass(frozen=True)
class ObjectMeasurementValueRow:
    """Nominal long-form object measurement row."""

    object_label: int
    feature_name: str
    result_value: float


@dataclass(frozen=True)
class ObjectFeatureValueTable:
    """Wide object-feature values aligned onto a declared object-id domain.

    A 1-D feature array holds one value per measured object, in the order of
    ``measured_object_ids``. Each value lands on the row of the object it was
    measured for; a declared object without a measured value gets
    :meth:`missing_value`.
    """

    feature_values: Mapping[str, Any]
    measured_object_ids: tuple[int, ...]
    object_domain: tuple[int, ...]
    object_id_field: str = MeasurementRowAxisField.OBJECT_LABEL.value
    slice_index_field: str = MeasurementRowAxisField.SLICE_INDEX.value
    slice_index: int = 0

    def __post_init__(self) -> None:
        object.__setattr__(
            self,
            "measured_object_ids",
            ObjectLabelDomain._normalize_ids(
                self.measured_object_ids, "ObjectFeatureValueTable.measured_object_ids"
            ),
        )
        object.__setattr__(
            self,
            "object_domain",
            ObjectLabelDomain._normalize_ids(
                self.object_domain, "ObjectFeatureValueTable.object_domain"
            ),
        )
        object.__setattr__(self, "slice_index", int(self.slice_index))

    @classmethod
    def from_feature_arrays(
        cls,
        feature_values: Mapping[str, Any],
        measured_object_ids: Iterable[int],
        object_domain: Iterable[int],
        **kwargs: Any,
    ) -> ObjectFeatureValueTable:
        """Build a declared-domain table from measured feature arrays."""
        return cls(
            feature_values=feature_values,
            measured_object_ids=tuple(
                (int(object_id) for object_id in measured_object_ids)
            ),
            object_domain=tuple((int(object_id) for object_id in object_domain)),
            **kwargs,
        )

    def rows(self) -> list[dict[str, float | int]]:
        """Return wide rows ordered by the declared object domain."""
        value_indexes = {
            object_id: index for index, object_id in enumerate(self.measured_object_ids)
        }
        feature_items = []
        for feature_name, values in self.feature_values.items():
            array = np.asarray(values)
            self.validate_feature_values(feature_name, array)
            feature_items.append((feature_name, array.ndim, array.tolist()))
        rows: list[dict[str, float | int]] = []
        for object_id in self.object_domain:
            value_index = value_indexes.get(object_id)
            row: dict[str, float | int] = {
                self.slice_index_field: self.slice_index,
                self.object_id_field: object_id,
            }
            for feature_name, ndim, python_values in feature_items:
                if ndim == 0:
                    row[feature_name] = python_values
                elif value_index is None:
                    row[feature_name] = self.missing_value(feature_name, object_id)
                else:
                    row[feature_name] = python_values[value_index]
            self.complete_row(row)
            rows.append(row)
        return rows

    def validate_feature_values(self, feature_name: str, values: np.ndarray) -> None:
        """Fail when a feature array is not one value per measured object."""
        if values.ndim == 0 or values.shape[0] == len(self.measured_object_ids):
            return
        raise ValueError(
            f"{type(self).__name__} feature {feature_name!r} has {values.shape[0]} "
            f"values for {len(self.measured_object_ids)} measured objects; feature "
            "arrays hold one value per measured object id."
        )

    def missing_value(self, feature_name: str, object_id: int) -> float:
        """Return the value of a declared object that has no measured value."""
        del feature_name, object_id
        return math.nan

    def complete_row(self, row: dict[str, float | int]) -> None:
        """Add table-specific axis/value fields after feature projection."""
        del row
