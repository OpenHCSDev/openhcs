from __future__ import annotations

from abc import abstractmethod
from dataclasses import dataclass
from typing import Any

import numpy as np

from openhcs.core.registry import NominalTypeKeyedRegistry


class ObjectLabelIdDomainStrategy(
    NominalTypeKeyedRegistry, registry_family=True
):
    """Registered extractor for materially present positive object-label IDs."""

    @classmethod
    def for_value(cls, labels: Any) -> ObjectLabelIdDomainStrategy:
        strategy = cls.for_nominal_value(labels)
        if strategy is None:
            raise TypeError(
                "Object-label ID extraction requires a registered nominal payload "
                f"type, got {type(labels).__name__}."
            )
        return strategy

    @abstractmethod
    def present_ids(self, labels: Any) -> tuple[int, ...]:
        """Return positive object IDs materially present in the label payload."""

    def max_present_id(self, labels: Any) -> int:
        """Return the largest materially present positive object ID."""
        ids = self.present_ids(labels)
        return max(ids) if ids else 0

    @staticmethod
    def positive_ids_from_array(labels: Any) -> tuple[int, ...]:
        """Return positive IDs from one numeric dense object-label array."""

        label_array = np.asarray(labels)
        if not label_array.size or not (
            np.issubdtype(label_array.dtype, np.number)
            or np.issubdtype(label_array.dtype, np.bool_)
        ):
            return ()
        dense_integer_domain = DenseIntegerObjectLabelIdDomain.from_array(label_array)
        if dense_integer_domain is not None:
            return dense_integer_domain.present_ids()
        return tuple(
            (int(object_id) for object_id in np.unique(label_array) if object_id > 0)
        )


@dataclass(frozen=True, slots=True)
class DenseIntegerObjectLabelIdDomain:
    """Exact present-ID extractor for bounded nonnegative dense integer labels."""

    labels: np.ndarray
    max_label: int

    @classmethod
    def from_array(cls, labels: np.ndarray) -> DenseIntegerObjectLabelIdDomain | None:
        if not (
            np.issubdtype(labels.dtype, np.integer)
            or np.issubdtype(labels.dtype, np.bool_)
        ):
            return None
        if labels.size == 0:
            return None
        min_label = int(labels.min())
        if min_label < 0:
            return None
        max_label = int(labels.max())
        if max_label > labels.size:
            return None
        return cls(labels=labels, max_label=max_label)

    def present_ids(self) -> tuple[int, ...]:
        if self.max_label <= 0:
            return ()
        counts = np.bincount(
            np.asarray(self.labels, dtype=np.int64).ravel(),
            minlength=self.max_label + 1,
        )
        present_ids = np.flatnonzero(counts)
        return tuple((int(label_id) for label_id in present_ids if label_id > 0))


class DenseArrayObjectLabelIdDomainStrategy(ObjectLabelIdDomainStrategy):
    """Extract present object IDs from dense NumPy label arrays."""

    value_type = np.ndarray

    def present_ids(self, labels: Any) -> tuple[int, ...]:
        return self.positive_ids_from_array(labels)


@dataclass(frozen=True, slots=True)
class ConsecutiveObjectLabelIdProjection:
    """Projection from arbitrary positive object IDs to consecutive IDs."""

    positive_label_ids: Any

    @classmethod
    def from_dense_array(
        cls, labels: np.ndarray
    ) -> ConsecutiveObjectLabelIdProjection:
        label_array = np.asarray(labels)
        positive_ids = np.unique(label_array[label_array > 0])
        return cls(positive_ids.astype(np.int64, copy=False))

    @property
    def object_count(self) -> int:
        return int(len(self.positive_label_ids))

    @property
    def has_objects(self) -> bool:
        return self.object_count > 0

    def relabel_numpy_array(
        self, labels: np.ndarray, *, dtype: Any | None = None
    ) -> np.ndarray:
        """Apply this ID projection to one dense NumPy label array."""
        label_array = np.asarray(labels)
        output_dtype = np.dtype(dtype or label_array.dtype)
        if not self.has_objects:
            return np.zeros_like(label_array, dtype=output_dtype)
        if self.labels_are_already_consecutive:
            return label_array.astype(output_dtype, copy=False)
        if self.lookup_table_is_bounded(label_array):
            return self.lookup_table_relabel(label_array, output_dtype)
        return self.searchsorted_relabel(label_array, output_dtype)

    @property
    def labels_are_already_consecutive(self) -> bool:
        return bool(
            np.array_equal(
                self.positive_label_ids,
                np.arange(1, self.object_count + 1, dtype=np.int64),
            )
        )

    def lookup_table_is_bounded(self, labels: Any) -> bool:
        label_array = np.asarray(labels)
        max_label = int(self.positive_label_ids[-1])
        return max_label <= max(label_array.size * 2, self.object_count * 16)

    def lookup_table_relabel(self, labels: np.ndarray, dtype: Any) -> np.ndarray:
        label_array = np.asarray(labels)
        lookup = np.zeros(int(self.positive_label_ids[-1]) + 1, dtype=dtype)
        lookup[self.positive_label_ids] = np.arange(
            1, self.object_count + 1, dtype=dtype
        )
        return lookup[label_array]

    def searchsorted_relabel(self, labels: np.ndarray, dtype: Any) -> np.ndarray:
        label_array = np.asarray(labels)
        flat = label_array.reshape(-1)
        remapped = np.zeros(flat.shape, dtype=dtype)
        foreground = flat > 0
        positions = np.searchsorted(self.positive_label_ids, flat[foreground])
        remapped[foreground] = positions.astype(dtype, copy=False) + 1
        return remapped.reshape(label_array.shape)


class DenseObjectLabelConsecutiveRelabelingStrategy(
    NominalTypeKeyedRegistry, registry_family=True
):
    """Registered backend strategy for consecutive dense object-label IDs."""

    @classmethod
    def for_labels(
        cls, labels: object
    ) -> DenseObjectLabelConsecutiveRelabelingStrategy:
        return cls.require_nominal_value(
            labels,
            context="Dense object-label consecutive relabeling",
        )

    @abstractmethod
    def relabel(self, labels: object, *, dtype: Any | None = None) -> object:
        """Return labels with materially present positive IDs remapped to 1..N."""


class NumpyDenseObjectLabelConsecutiveRelabelingStrategy(
    DenseObjectLabelConsecutiveRelabelingStrategy
):
    """Consecutive-ID relabeling for dense NumPy object-label arrays."""

    value_type = np.ndarray

    def relabel(self, labels: object, *, dtype: Any | None = None) -> np.ndarray:
        if not isinstance(labels, np.ndarray):
            raise TypeError(
                f"NumpyDenseObjectLabelConsecutiveRelabelingStrategy requires ndarray, got {type(labels).__name__}."
            )
        projection = ConsecutiveObjectLabelIdProjection.from_dense_array(labels)
        return projection.relabel_numpy_array(labels, dtype=dtype)
