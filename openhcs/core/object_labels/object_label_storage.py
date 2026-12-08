from __future__ import annotations

from abc import ABC, abstractmethod
from collections.abc import Callable, Iterable, Sequence
from typing import Any, ClassVar, cast

import numpy as np
from metaclass_registry import AutoRegisterMeta
from metaclass_registry.strategies import (
    EnumKeyedStrategyMixin,
    NominalTypeStrategyFamilyMixin,
)

from openhcs.core.object_labels.label_declarations import ObjectLabelRepresentation
from openhcs.core.object_labels.runtime_object_label_domains import DenseIntegerObjectLabelIdDomain
from openhcs.core.object_labels.runtime_sparse_labels import SparseIJVLabelRows
from openhcs.core.payload.runtime_slice_memory import (
    stack_runtime_slices,
    unplanned_device,
)
from openhcs.utils.numba_runtime import njit


def normalize_source_label_data(data: object, channel_axis: int | None) -> object:
    """Convert a source color label plane into stable positive integer IDs."""
    if channel_axis is not None:
        resolved_axis = channel_axis
        rgb = np.moveaxis(np.asarray(data), resolved_axis, -1)
        flat = rgb[..., :3].reshape(-1, 3)
        labels = np.zeros(flat.shape[0], dtype=np.int32)
        foreground = np.any(flat != 0, axis=1)
        if np.any(foreground):
            _colors, inverse = np.unique(flat[foreground], axis=0, return_inverse=True)
            labels[foreground] = inverse.astype(np.int32, copy=False) + 1
        return labels.reshape(rgb.shape[:-1])
    return data


ObjectLabelData = np.ndarray | SparseIJVLabelRows


class ObjectLabelStorageStrategy(
    NominalTypeStrategyFamilyMixin,
    ABC,
    metaclass=AutoRegisterMeta,
):
    """Single nominal authority for object-label storage behavior."""

    @classmethod
    def for_value(cls, labels: object) -> ObjectLabelStorageStrategy:
        return cls.require_nominal_value(
            labels,
            context="Object-label storage",
        )

    @classmethod
    def for_planes(cls, labels: Sequence[ObjectLabelData]) -> ObjectLabelStorageStrategy:
        """Admit one homogeneous semantic plane family before stacking."""
        if not labels:
            raise ValueError("Object-label plane stacking requires values.")
        authority = cls.for_value(labels[0])
        if any(type(value) is not type(labels[0]) for value in labels[1:]):
            raise TypeError("Object-label plane stacking requires one nominal storage type.")
        return authority

    @abstractmethod
    def storage_representation(
        self,
        labels: object,
    ) -> ObjectLabelRepresentation:
        """Return the representation owned by the label storage."""

    @abstractmethod
    def dense_data(
        self,
        labels: object,
        *,
        source_spatial_shape_yx: tuple[int, int] | None,
    ) -> np.ndarray:
        """Materialize dense labels from this storage."""

    def rendering_layers(
        self, labels: object, *, source_spatial_shape_yx: tuple[int, int] | None,
    ) -> tuple[np.ndarray, ...]:
        """Return nonoverlapping dense layers for image rendering consumers."""
        return (self.dense_data(labels, source_spatial_shape_yx=source_spatial_shape_yx),)

    @abstractmethod
    def sparse_ijv_rows(self, labels: object) -> SparseIJVLabelRows:
        """Materialize sparse-IJV rows from this storage."""

    @abstractmethod
    def stack_planes(
        self,
        labels: Sequence[object],
        memory_type: str,
    ) -> ObjectLabelData:
        """Stack homogeneous semantic planes in this storage representation."""

    def axis_centers(
        self,
        labels: object,
        *,
        domain: Sequence[int],
    ) -> tuple[tuple[np.ndarray, ...], np.ndarray]:
        """Reduce object coordinates without erasing storage representation."""
        sparse_labels = self.sparse_ijv_rows(labels)
        array = sparse_labels.as_array()
        object_ids = array[:, sparse_labels.label_column].astype(
            np.int64,
            copy=False,
        )
        max_domain_label = max(domain, default=0)
        max_label = max(int(object_ids.max(initial=0)), max_domain_label)
        counts = np.bincount(object_ids, minlength=max_label + 1)
        coordinate_columns = (
            (
                sparse_labels.slice_column,
                sparse_labels.y_column,
                sparse_labels.x_column,
            )
            if sparse_labels.has_slice_index
            else (sparse_labels.y_column, sparse_labels.x_column)
        )
        return self.coordinate_centers(
            counts,
            (
                np.bincount(
                    object_ids,
                    weights=array[:, coordinate_column],
                    minlength=max_label + 1,
                )
                for coordinate_column in coordinate_columns
            ),
            maximum_label=max_label,
        )

    @staticmethod
    def coordinate_centers(
        counts: np.ndarray,
        coordinate_sums: Iterable[np.ndarray],
        *,
        maximum_label: int,
    ) -> tuple[tuple[np.ndarray, ...], np.ndarray]:
        """Allocate and divide each coordinate sum in its declared ID domain."""
        axis_centers: list[np.ndarray] = []
        for sums in coordinate_sums:
            centers = np.full(maximum_label + 1, np.nan, dtype=np.float64)
            np.divide(sums, counts, out=centers, where=counts > 0)
            axis_centers.append(centers)
        return tuple(axis_centers), counts

    def validate_representation(
        self,
        labels: object,
        *,
        representation: ObjectLabelRepresentation,
        value_label: str,
    ) -> None:
        """Validate storage and variants against a declared representation."""
        if representation is not self.storage_representation(labels):
            raise TypeError(
                f"{value_label} requires {representation.value} payload, got "
                f"{type(labels).__name__}."
            )

    @abstractmethod
    def validate_plane_count(
        self,
        labels: object,
        *,
        plane_count: int,
        context: str,
    ) -> None:
        """Validate storage against an already-declared semantic plane count."""

    @abstractmethod
    def project_planes(
        self,
        labels: object,
        plane_indices: tuple[int, ...],
    ) -> ObjectLabelData:
        """Return selected semantic planes in requested order."""

    @abstractmethod
    def project_plane(
        self,
        labels: object,
        plane_index: int,
    ) -> ObjectLabelData:
        """Return one semantic plane."""

    @abstractmethod
    def matching_variant(
        self,
        payload: object,
        variant: object,
        labels: object,
    ) -> object | None:
        """Return a variant when compatible with replacement labels."""

    @abstractmethod
    def label_shape(self, labels: object) -> tuple[int, ...] | None:
        """Return a shape when this storage has dense shape semantics."""

    def build_dense_label_value(
        self,
        source: object,
        labels: ObjectLabelData,
        *,
        declared_domain: Any,
        representation: ObjectLabelRepresentation | None,
        source_spatial_domain: Any,
        default_builder: Callable[[], Any],
    ) -> Any:
        """Build a transformed label value preserving source category semantics."""
        del source, labels, declared_domain, representation, source_spatial_domain
        return default_builder()


class DenseArrayObjectLabelStorageStrategy(ObjectLabelStorageStrategy):
    """Nominal storage behavior for dense object-label arrays."""

    value_type = np.ndarray

    def storage_representation(self, labels: object) -> ObjectLabelRepresentation:
        del labels
        return ObjectLabelRepresentation.DENSE_LABELS

    def dense_data(
        self,
        labels: object,
        *,
        source_spatial_shape_yx: tuple[int, int] | None,
    ) -> np.ndarray:
        del source_spatial_shape_yx
        return cast(np.ndarray, labels)

    def sparse_ijv_rows(self, labels: object) -> SparseIJVLabelRows:
        return SparseIJVLabelRows.from_dense_stack(cast(np.ndarray, labels))

    @classmethod
    def prepare_coordinates(cls) -> None:
        """Prepare C/F/strided signatures with both input mutability policies."""
        plane = np.array([[0, 1], [1, 0]], dtype=np.int32)
        volume = np.stack((plane, plane))
        for labels in (volume, np.asfortranarray(volume), volume.copy()[..., ::-1]):
            for writeable in (True, False):
                labels.flags.writeable = writeable
                _dense_label_coordinate_moments_numba(labels, 1)
        for labels in (plane, np.asfortranarray(plane), plane.copy()[:, ::-1]):
            for writeable in (True, False):
                labels.flags.writeable = writeable
                dense_label_centers_2d_numba(labels, 1)

    def axis_centers(
        self, labels: object, *, domain: Sequence[int]
    ) -> tuple[tuple[np.ndarray, ...], np.ndarray]:
        array = np.asarray(labels)
        if (
            array.dtype != np.dtype(np.int32)
            or array.ndim not in (2, 3)
            or any(size > np.iinfo(np.int32).max for size in array.shape)
        ):
            return super().axis_centers(labels, domain=domain)
        coordinate_planes = array[None, ...] if array.ndim == 2 else array
        positive_parts = tuple(plane[plane > 0] for plane in coordinate_planes)
        coordinate_domain = DenseIntegerObjectLabelIdDomain.from_array(
            np.concatenate(positive_parts or (np.empty(0, dtype=np.int32),))
        )
        del positive_parts
        if coordinate_domain is None:
            return super().axis_centers(labels, domain=domain)
        coordinate_columns = tuple(range(3 - array.ndim, 3))
        sums, pixel_counts = _dense_label_coordinate_moments_numba(
            coordinate_planes, coordinate_domain.max_label,
        )
        del coordinate_domain
        # Like sparse conversion, the moments snapshot precedes domain callbacks.
        object_ids = np.flatnonzero(pixel_counts)
        max_domain_label = max(domain, default=0)
        maximum_label = max(int(object_ids.max(initial=0)), max_domain_label)
        counts = np.bincount(object_ids, minlength=maximum_label + 1)
        counts[object_ids] = pixel_counts[object_ids]
        return self.coordinate_centers(
            counts,
            (
                np.bincount(
                    object_ids,
                    weights=sums[object_ids, coordinate_column],
                    minlength=maximum_label + 1,
                )
                for coordinate_column in coordinate_columns
            ),
            maximum_label=maximum_label,
        )

    def stack_planes(
        self,
        labels: Sequence[object],
        memory_type: str,
    ) -> ObjectLabelData:

        return stack_runtime_slices(
            tuple(cast(np.ndarray, value) for value in labels),
            memory_type,
            unplanned_device(memory_type),
        )

    def validate_plane_count(
        self,
        labels: object,
        *,
        plane_count: int,
        context: str,
    ) -> None:
        array = cast(np.ndarray, labels)
        if array.ndim < 3 or int(array.shape[0]) != plane_count:
            raise ValueError(
                f"{context} declares {plane_count} plane(s), but dense label "
                f"storage has shape {array.shape!r}."
            )

    def project_planes(
        self,
        labels: object,
        plane_indices: tuple[int, ...],
    ) -> ObjectLabelData:
        return cast(np.ndarray, labels)[np.asarray(plane_indices, dtype=np.intp)]

    def project_plane(
        self,
        labels: object,
        plane_index: int,
    ) -> ObjectLabelData:
        return cast(np.ndarray, labels)[plane_index]

    def matching_variant(
        self,
        payload: object,
        variant: object,
        labels: object,
    ) -> object | None:
        del payload
        replacement_shape = ObjectLabelStorageStrategy.for_value(labels).label_shape(
            labels
        )
        if replacement_shape is None or self.label_shape(variant) == replacement_shape:
            return variant
        return None

    def label_shape(self, labels: object) -> tuple[int, ...]:
        return tuple(cast(np.ndarray, labels).shape)


class SparseIJVObjectLabelStorageStrategy(ObjectLabelStorageStrategy):
    """Nominal storage behavior for sparse-IJV label rows."""

    value_type = SparseIJVLabelRows

    def storage_representation(self, labels: object) -> ObjectLabelRepresentation:
        del labels
        return ObjectLabelRepresentation.SPARSE_IJV

    def dense_data(
        self,
        labels: object,
        *,
        source_spatial_shape_yx: tuple[int, int] | None,
    ) -> np.ndarray:
        return cast(SparseIJVLabelRows, labels).to_dense(
            source_spatial_shape_yx=source_spatial_shape_yx,
        )

    def rendering_layers(
        self, labels: object, *, source_spatial_shape_yx: tuple[int, int] | None,
    ) -> tuple[np.ndarray, ...]:
        return cast(SparseIJVLabelRows, labels).nonoverlapping_dense_layers(
            source_spatial_shape_yx=source_spatial_shape_yx,
        )

    def sparse_ijv_rows(self, labels: object) -> SparseIJVLabelRows:
        return cast(SparseIJVLabelRows, labels)

    def stack_planes(
        self,
        labels: Sequence[object],
        memory_type: str,
    ) -> ObjectLabelData:
        del memory_type
        return SparseIJVLabelRows.from_slices(
            tuple(cast(SparseIJVLabelRows, value) for value in labels)
        )

    def validate_plane_count(
        self,
        labels: object,
        *,
        plane_count: int,
        context: str,
    ) -> None:
        sparse_labels = cast(SparseIJVLabelRows, labels)
        observed_count = (
            sparse_labels.label_data_runtime_slice_count()
            if sparse_labels.has_slice_index
            else 1
        )
        if observed_count != plane_count:
            raise ValueError(
                f"{context} declares {plane_count} plane(s), but sparse label "
                f"storage carries {observed_count}."
            )

    def project_planes(
        self,
        labels: object,
        plane_indices: tuple[int, ...],
    ) -> ObjectLabelData:
        sparse_labels = cast(SparseIJVLabelRows, labels)
        if not sparse_labels.has_slice_index:
            if plane_indices != (0,):
                raise IndexError(plane_indices)
            return sparse_labels
        return SparseIJVLabelRows.from_slices(
            tuple(sparse_labels.slice(plane_index) for plane_index in plane_indices)
        )

    def project_plane(
        self,
        labels: object,
        plane_index: int,
    ) -> ObjectLabelData:
        sparse_labels = cast(SparseIJVLabelRows, labels)
        if not sparse_labels.has_slice_index:
            if plane_index != 0:
                raise IndexError(plane_index)
            return sparse_labels
        return sparse_labels.slice(plane_index)

    def matching_variant(
        self,
        payload: object,
        variant: object,
        labels: object,
    ) -> object | None:
        del payload
        replacement_authority = ObjectLabelStorageStrategy.for_value(labels)
        if replacement_authority.storage_representation(labels).is_sparse_ijv:
            return variant
        return None

    def label_shape(self, labels: object) -> None:
        del labels
        return None


def object_label_dense_array(
    payload: object,
    *,
    dtype: object | None = None,
    copy: bool | None = None,
) -> np.ndarray:
    """Materialize object-label dense data through its nominal storage authority."""
    dense_data = ObjectLabelStorageStrategy.for_value(payload).dense_data(
        payload,
        source_spatial_shape_yx=None,
    )
    if copy is None:
        return np.asarray(dense_data, dtype=dtype)
    return np.array(dense_data, dtype=dtype, copy=copy)


def object_label_sparse_ijv_rows(payload: object) -> SparseIJVLabelRows:
    """Materialize sparse-IJV rows through the nominal storage authority."""
    return ObjectLabelStorageStrategy.for_value(payload).sparse_ijv_rows(payload)


def object_label_stack_planes(
    labels: Sequence[ObjectLabelData],
    memory_type: str,
) -> ObjectLabelData:
    """Stack homogeneous label planes through their nominal storage authority."""
    values = tuple(labels)
    authority = ObjectLabelStorageStrategy.for_planes(values)
    return authority.stack_planes(values, memory_type)


def object_label_axis_centers(
    payload: object,
    *,
    domain: Sequence[int],
) -> tuple[tuple[np.ndarray, ...], np.ndarray]:
    """Reduce object coordinates through the nominal storage authority."""
    return ObjectLabelStorageStrategy.for_value(payload).axis_centers(
        payload,
        domain=domain,
    )


@njit(cache=True)
def _dense_label_coordinate_moments_numba(
    labels: np.ndarray,
    maximum_label: int,
) -> tuple[np.ndarray, np.ndarray]:
    """Reduce dense positive labels once in their declared row-major geometry."""
    sums = np.zeros((maximum_label + 1, 3), dtype=np.float64)
    counts = np.zeros(maximum_label + 1, dtype=np.int64)
    plane_count, height, width = labels.shape
    for plane in range(plane_count):
        for y in range(height):
            for x in range(width):
                label_id = int(labels[plane, y, x])
                if label_id > 0 and label_id <= maximum_label:
                    sums[label_id, 0] += plane
                    sums[label_id, 1] += y
                    sums[label_id, 2] += x
                    counts[label_id] += 1
    return sums, counts


@njit(cache=True)
def dense_label_centers_2d_numba(
    labels: np.ndarray, label_count: int
) -> np.ndarray:
    """Validate compiled two-dimensional geometry and return its y/x centers."""
    height, width = labels.shape
    sums, counts = _dense_label_coordinate_moments_numba(
        labels[None, :height, :width], label_count
    )
    centers = np.empty((label_count + 1, 2), dtype=np.float64)
    for label_id in range(label_count + 1):
        for axis in range(2):
            centers[label_id, axis] = (
                np.nan if counts[label_id] == 0
                else sums[label_id, axis + 1] / counts[label_id]
            )
    return centers


def object_label_storage_is_sparse_ijv(payload: object) -> bool:
    """Return whether the nominal storage authority owns sparse-IJV rows."""
    authority = ObjectLabelStorageStrategy.for_value(payload)
    return authority.storage_representation(payload).is_sparse_ijv


def object_label_validate_plane_count(
    labels: ObjectLabelData,
    *,
    plane_count: int,
    context: str,
) -> None:
    """Validate label storage against a declared semantic plane count."""
    ObjectLabelStorageStrategy.for_value(labels).validate_plane_count(
        labels,
        plane_count=plane_count,
        context=context,
    )


def object_label_project_planes(
    labels: ObjectLabelData,
    plane_indices: tuple[int, ...],
    *,
    plane_count: int,
) -> ObjectLabelData:
    """Return an ordered plane subset through the storage authority."""
    authority = ObjectLabelStorageStrategy.for_value(labels)
    authority.validate_plane_count(
        labels,
        plane_count=plane_count,
        context="Object-label data plane projection",
    )
    return authority.project_planes(labels, plane_indices)


def object_label_project_plane(
    labels: ObjectLabelData,
    plane_index: int,
    *,
    plane_count: int,
) -> ObjectLabelData:
    """Return one exact plane through the storage authority."""
    authority = ObjectLabelStorageStrategy.for_value(labels)
    authority.validate_plane_count(
        labels,
        plane_count=plane_count,
        context="Object-label data plane projection",
    )
    return authority.project_plane(labels, plane_index)


class ObjectLabelSetReplacementStrategy(
    EnumKeyedStrategyMixin[ObjectLabelRepresentation],
    ABC,
    metaclass=AutoRegisterMeta,
):
    """Registered replacement policy for ObjectLabelSet label representations."""

    representation: ClassVar[ObjectLabelRepresentation | None] = None
    representation_label: ClassVar[str | None] = None
    __registry_key__ = "representation_label"
    __enum_member_attr__ = "representation"

    @abstractmethod
    def replacement_labels(self, labels: object) -> object:
        """Return labels compatible with this representation."""


class DenseObjectLabelSetReplacementStrategy(ObjectLabelSetReplacementStrategy):
    """Dense replacements convert through the nominal storage authority."""

    representation = ObjectLabelRepresentation.DENSE_LABELS

    def replacement_labels(self, labels: object) -> np.ndarray:
        return object_label_dense_array(labels)


class SparseIJVObjectLabelSetReplacementStrategy(ObjectLabelSetReplacementStrategy):
    """Sparse-IJV replacements use the sparse rows carried by nominal label sets."""

    representation = ObjectLabelRepresentation.SPARSE_IJV

    def replacement_labels(self, labels: object) -> object:
        return object_label_sparse_ijv_rows(labels)
