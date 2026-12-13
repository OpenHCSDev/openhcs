"""Object-intensity quantile and scan kernels for CellProfiler-compatible backends."""

from __future__ import annotations

from collections.abc import Callable, Mapping
from dataclasses import dataclass, fields as dataclass_fields, replace
from operator import attrgetter
from typing import Generic, TypeAlias, TypeVar

import numpy as np
from arraypipe.util.numba_runtime import njit


ObjectIntensity3DScanResult: TypeAlias = tuple[np.ndarray, ...]
ObjectIntensity3DQuantileResult: TypeAlias = tuple[
    np.ndarray,
    np.ndarray,
    np.ndarray,
    np.ndarray,
]
ObjectIntensityFeatureValueT = TypeVar("ObjectIntensityFeatureValueT")


@dataclass(frozen=True, slots=True)
class ObjectIntensityFeatureValues(Generic[ObjectIntensityFeatureValueT]):
    """Nominal CellProfiler object-intensity feature value family."""

    integrated_intensity: ObjectIntensityFeatureValueT
    mean_intensity: ObjectIntensityFeatureValueT
    std_intensity: ObjectIntensityFeatureValueT
    min_intensity: ObjectIntensityFeatureValueT
    max_intensity: ObjectIntensityFeatureValueT
    integrated_intensity_edge: ObjectIntensityFeatureValueT
    mean_intensity_edge: ObjectIntensityFeatureValueT
    std_intensity_edge: ObjectIntensityFeatureValueT
    min_intensity_edge: ObjectIntensityFeatureValueT
    max_intensity_edge: ObjectIntensityFeatureValueT
    mass_displacement: ObjectIntensityFeatureValueT
    lower_quartile_intensity: ObjectIntensityFeatureValueT
    median_intensity: ObjectIntensityFeatureValueT
    mad_intensity: ObjectIntensityFeatureValueT
    upper_quartile_intensity: ObjectIntensityFeatureValueT
    center_mass_intensity_x: ObjectIntensityFeatureValueT
    center_mass_intensity_y: ObjectIntensityFeatureValueT
    center_mass_intensity_z: ObjectIntensityFeatureValueT
    max_intensity_x: ObjectIntensityFeatureValueT
    max_intensity_y: ObjectIntensityFeatureValueT
    max_intensity_z: ObjectIntensityFeatureValueT

    @staticmethod
    def scalar_kwargs_from_columns(
        columns: Mapping[str, np.ndarray],
        index: int,
    ) -> dict[str, float]:
        """Return one row's scalar feature kwargs from columnar storage."""
        return {
            feature_field.name: float(columns[feature_field.name][index])
            for feature_field in dataclass_fields(ObjectIntensityFeatureValues)
        }


@dataclass(frozen=True, slots=True)
class ObjectIntensityArrays(ObjectIntensityFeatureValues[np.ndarray]):
    """Dense per-object intensity measurement arrays."""

    object_labels: np.ndarray

    @classmethod
    def empty(cls, object_labels: np.ndarray) -> ObjectIntensityArrays:
        """Build an empty measurement array set for a declared object domain."""
        empty = np.zeros(0, dtype=float)
        return cls(
            object_labels=object_labels.astype(np.int32, copy=False),
            **{
                feature_field.name: empty
                for feature_field in dataclass_fields(ObjectIntensityFeatureValues)
            },
        )

    def scalar_kwargs(self, index: int) -> dict[str, float]:
        """Return scalar feature kwargs for one measured object index."""
        feature_fields = dataclass_fields(ObjectIntensityFeatureValues)
        feature_values = attrgetter(
            *(feature_field.name for feature_field in feature_fields)
        )(self)
        return {
            feature_field.name: float(values[index])
            for feature_field, values in zip(
                feature_fields, feature_values, strict=True
            )
        }

    def aligned_feature_columns(
        self,
        align_column: Callable[[np.ndarray], np.ndarray],
    ) -> dict[str, np.ndarray]:
        """Return feature columns aligned through the supplied label-domain mapper."""
        feature_fields = dataclass_fields(ObjectIntensityFeatureValues)
        feature_values = attrgetter(
            *(feature_field.name for feature_field in feature_fields)
        )(self)
        return {
            feature_field.name: align_column(values)
            for feature_field, values in zip(
                feature_fields, feature_values, strict=True
            )
        }

    def with_max_intensity_positions(
        self,
        positions: tuple[np.ndarray, ...],
    ) -> ObjectIntensityArrays:
        """Return these measurements with CP-native max-location coordinates."""
        match positions:
            case (max_intensity_y, max_intensity_x):
                max_intensity_z = np.zeros_like(max_intensity_x)
            case (max_intensity_z, max_intensity_y, max_intensity_x):
                pass
            case _:
                raise ValueError(
                    "Object-intensity maximum positions require a 2-D or 3-D domain, "
                    f"got {len(positions)} axes."
                )
        return replace(
            self,
            max_intensity_x=max_intensity_x,
            max_intensity_y=max_intensity_y,
            max_intensity_z=max_intensity_z,
        )

    def with_unmeasured_object_semantics(
        self,
        measured_counts: np.ndarray,
    ) -> ObjectIntensityArrays:
        """Apply CellProfiler's NaN semantics to objects with no valid pixels."""

        unmeasured = np.asarray(measured_counts) <= 0
        if not bool(np.any(unmeasured)):
            return self

        def with_nan(values: np.ndarray) -> np.ndarray:
            return np.where(unmeasured, np.nan, np.asarray(values, dtype=np.float64))

        return replace(
            self,
            mean_intensity=with_nan(self.mean_intensity),
            std_intensity=with_nan(self.std_intensity),
            mean_intensity_edge=with_nan(self.mean_intensity_edge),
            std_intensity_edge=with_nan(self.std_intensity_edge),
            mass_displacement=with_nan(self.mass_displacement),
            center_mass_intensity_x=with_nan(self.center_mass_intensity_x),
            center_mass_intensity_y=with_nan(self.center_mass_intensity_y),
            center_mass_intensity_z=with_nan(self.center_mass_intensity_z),
        )

    @classmethod
    def from_2d_scan_result(
        cls,
        *,
        object_labels: np.ndarray,
        scan_result: tuple[np.ndarray, ...],
        quantile_result: tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray],
    ) -> ObjectIntensityArrays:
        """Build dense intensity arrays from the 2-D scan kernel ABI."""
        lower, median, upper, mad = quantile_result
        return cls(
            object_labels=object_labels.astype(np.int32, copy=False),
            integrated_intensity=scan_result[1],
            mean_intensity=scan_result[2],
            std_intensity=scan_result[3],
            min_intensity=scan_result[4],
            max_intensity=scan_result[5],
            integrated_intensity_edge=scan_result[6],
            mean_intensity_edge=scan_result[7],
            std_intensity_edge=scan_result[8],
            min_intensity_edge=scan_result[9],
            max_intensity_edge=scan_result[10],
            mass_displacement=scan_result[11],
            lower_quartile_intensity=lower,
            median_intensity=median,
            mad_intensity=mad,
            upper_quartile_intensity=upper,
            center_mass_intensity_x=scan_result[12],
            center_mass_intensity_y=scan_result[13],
            center_mass_intensity_z=np.zeros(object_labels.size, dtype=np.float64),
            max_intensity_x=np.zeros(object_labels.size, dtype=np.float64),
            max_intensity_y=np.zeros(object_labels.size, dtype=np.float64),
            max_intensity_z=np.zeros(object_labels.size, dtype=np.float64),
        ).with_unmeasured_object_semantics(scan_result[0])

    @classmethod
    def from_3d_scan_result(
        cls,
        *,
        object_labels: np.ndarray,
        scan_result: ObjectIntensity3DScanResult,
        quantile_result: ObjectIntensity3DQuantileResult,
    ) -> ObjectIntensityArrays:
        """Build dense intensity arrays from the 3-D scan kernel ABI."""
        lower, median, upper, mad = quantile_result
        return cls(
            object_labels=object_labels.astype(np.int32, copy=False),
            integrated_intensity=scan_result[1],
            mean_intensity=scan_result[2],
            std_intensity=scan_result[3],
            min_intensity=scan_result[4],
            max_intensity=scan_result[5],
            integrated_intensity_edge=scan_result[6],
            mean_intensity_edge=scan_result[7],
            std_intensity_edge=scan_result[8],
            min_intensity_edge=scan_result[9],
            max_intensity_edge=scan_result[10],
            mass_displacement=scan_result[11],
            lower_quartile_intensity=lower,
            median_intensity=median,
            mad_intensity=mad,
            upper_quartile_intensity=upper,
            center_mass_intensity_x=scan_result[12],
            center_mass_intensity_y=scan_result[13],
            center_mass_intensity_z=scan_result[14],
            max_intensity_x=np.zeros(object_labels.size, dtype=np.float64),
            max_intensity_y=np.zeros(object_labels.size, dtype=np.float64),
            max_intensity_z=np.zeros(object_labels.size, dtype=np.float64),
        ).with_unmeasured_object_semantics(scan_result[0])

    @classmethod
    def from_3d_scan_batch_result(
        cls,
        *,
        object_labels: np.ndarray,
        scan_result: ObjectIntensity3DScanResult,
        quantile_result: ObjectIntensity3DQuantileResult,
        image_index: int,
    ) -> ObjectIntensityArrays:
        """Build one image's arrays from image-major 3-D batch kernel output."""
        return cls.from_3d_scan_result(
            object_labels=object_labels,
            scan_result=tuple(column[image_index] for column in scan_result),
            quantile_result=tuple(column[image_index] for column in quantile_result),
        )


def _object_intensity_quantiles(
    image: np.ndarray,
    labels: np.ndarray,
    object_labels: np.ndarray,
    label_to_index: np.ndarray,
    counts: np.ndarray,
) -> tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
    return _object_intensity_quantiles_grouped_numba(
        image,
        labels,
        label_to_index,
        counts.astype(np.int64, copy=False),
    )


@njit(cache=True)
def _object_intensity_quantiles_grouped_numba(
    image: np.ndarray,
    labels: np.ndarray,
    label_to_index: np.ndarray,
    counts: np.ndarray,
) -> tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
    object_count = counts.size
    lower = np.zeros(object_count, dtype=np.float64)
    median = np.zeros(object_count, dtype=np.float64)
    upper = np.zeros(object_count, dtype=np.float64)
    mad = np.zeros(object_count, dtype=np.float64)

    total_count = 0
    for index in range(object_count):
        total_count += int(counts[index])
    if total_count <= 0:
        return lower, median, upper, mad

    offsets = np.empty(object_count + 1, dtype=np.int64)
    offsets[0] = 0
    for index in range(object_count):
        offsets[index + 1] = offsets[index] + int(counts[index])

    write_offsets = offsets[:-1].copy()
    values = np.empty(total_count, dtype=np.float64)
    height, width = image.shape
    for y in range(height):
        for x in range(width):
            label = int(labels[y, x])
            if label <= 0 or label >= label_to_index.size:
                continue
            index = int(label_to_index[label])
            if index < 0:
                continue
            value = float(image[y, x])
            if not np.isfinite(value):
                continue
            offset = write_offsets[index]
            values[offset] = value
            write_offsets[index] = offset + 1

    for index in range(object_count):
        start = int(offsets[index])
        count = int(counts[index])
        if count <= 0:
            continue
        group = values[start : start + count]
        (
            lower[index],
            median[index],
            upper[index],
        ) = _quartiles_from_dense_group_partition(group)
        mad[index] = _median_absolute_deviation_from_dense_group_partition(
            group,
            median[index],
            0.5,
        )

    return lower, median, upper, mad


@njit(cache=True)
def _quantile_from_dense_group_partition(
    values: np.ndarray,
    fraction: float,
) -> float:
    count = values.size
    if count <= 0:
        return 0.0
    ranks = np.empty(2, dtype=np.int64)
    low, qfraction = _write_quantile_rank_pair(count, fraction, ranks, 0)
    partitioned = np.partition(values, ranks)
    return _quantile_from_partitioned_rank_pair(partitioned, low, qfraction)


@njit(cache=True)
def _quartiles_from_dense_group_partition(
    values: np.ndarray,
) -> tuple[float, float, float]:
    count = values.size
    if count <= 0:
        return 0.0, 0.0, 0.0
    ranks = np.empty(6, dtype=np.int64)
    lower_low, lower_fraction = _write_quantile_rank_pair(count, 0.25, ranks, 0)
    median_low, median_fraction = _write_quantile_rank_pair(count, 0.5, ranks, 2)
    upper_low, upper_fraction = _write_quantile_rank_pair(count, 0.75, ranks, 4)
    partitioned = np.partition(values, ranks)
    return (
        _quantile_from_partitioned_rank_pair(
            partitioned,
            lower_low,
            lower_fraction,
        ),
        _quantile_from_partitioned_rank_pair(
            partitioned,
            median_low,
            median_fraction,
        ),
        _quantile_from_partitioned_rank_pair(
            partitioned,
            upper_low,
            upper_fraction,
        ),
    )


@njit(cache=True)
def _median_absolute_deviation_from_dense_group_partition(
    values: np.ndarray,
    median: float,
    fraction: float,
) -> float:
    deviations = np.empty(values.size, dtype=np.float64)
    for index in range(values.size):
        deviations[index] = abs(float(values[index]) - median)
    return _quantile_from_dense_group_partition(deviations, fraction)


@njit(cache=True)
def _write_quantile_rank_pair(
    count: int,
    fraction: float,
    ranks: np.ndarray,
    offset: int,
) -> tuple[int, float]:
    qindex = count * fraction
    low = int(qindex)
    qfraction = qindex - low
    last = count - 1
    if low >= last:
        ranks[offset] = last
        ranks[offset + 1] = last
        return low, 0.0
    ranks[offset] = low
    ranks[offset + 1] = low + 1
    return low, qfraction


@njit(cache=True)
def _quantile_from_partitioned_rank_pair(
    partitioned: np.ndarray,
    low: int,
    qfraction: float,
) -> float:
    last = partitioned.size - 1
    if low >= last:
        return float(partitioned[last])
    low_value = float(partitioned[low])
    high_value = float(partitioned[low + 1])
    return low_value * (1.0 - qfraction) + high_value * qfraction


@njit(cache=True)
def _object_intensity_quantiles_3d_batch_numba(
    images: np.ndarray,
    labels: np.ndarray,
    label_to_index: np.ndarray,
    counts: np.ndarray,
    mad_fraction: float,
) -> ObjectIntensity3DQuantileResult:
    image_count, z_size, y_size, x_size = images.shape
    object_count = counts.shape[1]
    lower = np.zeros((image_count, object_count), dtype=np.float64)
    median = np.zeros((image_count, object_count), dtype=np.float64)
    upper = np.zeros((image_count, object_count), dtype=np.float64)
    mad = np.zeros((image_count, object_count), dtype=np.float64)

    total_count = 0
    for image_index in range(image_count):
        for object_index in range(object_count):
            total_count += int(counts[image_index, object_index])
    if total_count <= 0:
        return lower, median, upper, mad

    offsets = np.empty((image_count, object_count + 1), dtype=np.int64)
    cursor = 0
    for image_index in range(image_count):
        offsets[image_index, 0] = cursor
        for object_index in range(object_count):
            cursor += int(counts[image_index, object_index])
            offsets[image_index, object_index + 1] = cursor

    write_offsets = offsets[:, :-1].copy()
    values = np.empty(total_count, dtype=np.float64)
    for z_index in range(z_size):
        for y_index in range(y_size):
            for x_index in range(x_size):
                label = int(labels[z_index, y_index, x_index])
                if label <= 0 or label >= label_to_index.size:
                    continue
                object_index = int(label_to_index[label])
                if object_index < 0:
                    continue
                for image_index in range(image_count):
                    value = float(images[image_index, z_index, y_index, x_index])
                    if not np.isfinite(value):
                        continue
                    offset = write_offsets[image_index, object_index]
                    values[offset] = value
                    write_offsets[image_index, object_index] = offset + 1

    for image_index in range(image_count):
        for object_index in range(object_count):
            start = int(offsets[image_index, object_index])
            count = int(counts[image_index, object_index])
            if count <= 0:
                continue
            group = values[start : start + count]
            (
                lower[image_index, object_index],
                median[image_index, object_index],
                upper[image_index, object_index],
            ) = _quartiles_from_dense_group_partition(group)
            mad[image_index, object_index] = (
                _median_absolute_deviation_from_dense_group_partition(
                    group,
                    median[image_index, object_index],
                    mad_fraction,
                )
            )

    return lower, median, upper, mad


@njit(cache=True)
def _object_intensity_quantiles_3d_sparse_batch_numba(
    images: np.ndarray,
    z_indices: np.ndarray,
    y_indices: np.ndarray,
    x_indices: np.ndarray,
    object_indexes: np.ndarray,
    counts: np.ndarray,
    mad_fraction: float,
) -> ObjectIntensity3DQuantileResult:
    image_count = images.shape[0]
    object_count = counts.shape[1]
    lower = np.zeros((image_count, object_count), dtype=np.float64)
    median = np.zeros((image_count, object_count), dtype=np.float64)
    upper = np.zeros((image_count, object_count), dtype=np.float64)
    mad = np.zeros((image_count, object_count), dtype=np.float64)

    total_count = 0
    for image_index in range(image_count):
        for object_index in range(object_count):
            total_count += int(counts[image_index, object_index])
    if total_count <= 0:
        return lower, median, upper, mad

    offsets = np.empty((image_count, object_count + 1), dtype=np.int64)
    cursor = 0
    for image_index in range(image_count):
        offsets[image_index, 0] = cursor
        for object_index in range(object_count):
            cursor += int(counts[image_index, object_index])
            offsets[image_index, object_index + 1] = cursor

    write_offsets = offsets[:, :-1].copy()
    values = np.empty(total_count, dtype=np.float64)
    for foreground_index in range(object_indexes.size):
        object_index = int(object_indexes[foreground_index])
        z_index = int(z_indices[foreground_index])
        y_index = int(y_indices[foreground_index])
        x_index = int(x_indices[foreground_index])
        for image_index in range(image_count):
            value = float(images[image_index, z_index, y_index, x_index])
            if not np.isfinite(value):
                continue
            offset = write_offsets[image_index, object_index]
            values[offset] = value
            write_offsets[image_index, object_index] = offset + 1

    for image_index in range(image_count):
        for object_index in range(object_count):
            start = int(offsets[image_index, object_index])
            count = int(counts[image_index, object_index])
            if count <= 0:
                continue
            group = values[start : start + count]
            (
                lower[image_index, object_index],
                median[image_index, object_index],
                upper[image_index, object_index],
            ) = _quartiles_from_dense_group_partition(group)
            mad[image_index, object_index] = (
                _median_absolute_deviation_from_dense_group_partition(
                    group,
                    median[image_index, object_index],
                    mad_fraction,
                )
            )

    return lower, median, upper, mad
