from __future__ import annotations

import logging
import time
from abc import abstractmethod
from dataclasses import dataclass
from typing import ClassVar, TypeAlias

import numpy as np
from arraypipe.object_labels.object_label_domain_strategies import ConsecutiveObjectLabelIdProjection
from arraypipe.object_labels.object_label_storage import object_label_dense_array
from arraypipe.object_labels.runtime_object_label_domains import (
    dense_object_label_measurement_row_domain,
)
from arraypipe.object_labels.runtime_object_labels import (
    ObjectLabelValue,
)
from arraypipe.payload.runtime_image_values import (
    ImageMetadataPayload,
    ImagePayload,
    MaskedImagePayload,
)
from arraypipe.payload.runtime_profile import RuntimeProfileLogger
from arraypipe.payload.runtime_tabular_values import MeasurementObjectRowIdentity
from metaclass_registry import AutoRegisterMeta

from arraybridge.types import MemoryType
from openhcs.processing.backends.cellprofiler.shared._preparation import (
    warmup_image_and_labels,
    warmup_label_payload,
)
from openhcs.processing.backends.cellprofiler.intensity_family.intensity_object_quantiles_numba import (
    ObjectIntensityArrays,
    _object_intensity_quantiles,
    _object_intensity_quantiles_3d_batch_numba,
    _object_intensity_quantiles_3d_sparse_batch_numba,
)
from openhcs.processing.backends.cellprofiler.intensity_family.intensity_object_quantiles_numba import ObjectIntensity3DScanResult
from openhcs.processing.backends.cellprofiler.intensity_family.intensity_object_scan_numba import (
    _accumulate_3d_batch_variance_voxel_numba,
    _accumulate_3d_batch_voxel_numba,
    _finalize_3d_batch_means_numba,
    _finalize_3d_batch_stds_numba,
    _init_3d_batch_accumulators_numba,
)
from openhcs.processing.backends.cellprofiler.intensity_family.intensity_object_scan_numba import (
    ObjectIntensityForegroundIndex,
    _object_intensity_scan_3d_batch_numba,
    _object_intensity_scan_numba,
)
from openhcs.processing.backends.cellprofiler.measurements.shape_backend import ShapeMeasurementBackendStrategy
from openhcs.processing.backends.cellprofiler.shared._backend import (
    DEFAULT_CELLPROFILER_BACKEND_SELECTION,
    BackendProviderInput,
    CellProfilerBackendStrategyMixin,
    NumbaNumpyDefaultBackend,
)
from openhcs.processing.backends.cellprofiler.shared.numpy124_sorting import _numpy124_ordered_label_maximum_indices


def _object_intensity_std_3d_sparse_batch_numba(
    images: np.ndarray,
    z_indices: np.ndarray,
    y_indices: np.ndarray,
    x_indices: np.ndarray,
    object_indexes: np.ndarray,
    edge_flags: np.ndarray,
    means: np.ndarray,
    edge_means: np.ndarray,
) -> tuple[np.ndarray, np.ndarray]:
    shape = (images.shape[0], means.shape[1])
    var_accum = (
        np.zeros(shape, dtype=np.float64),
        np.zeros(shape, dtype=np.float64),
        np.zeros(shape, dtype=np.float64),
        np.zeros(shape, dtype=np.float64),
    )
    for foreground_index in range(object_indexes.size):
        _accumulate_3d_batch_variance_voxel_numba(
            images,
            int(z_indices[foreground_index]),
            int(y_indices[foreground_index]),
            int(x_indices[foreground_index]),
            int(object_indexes[foreground_index]),
            bool(edge_flags[foreground_index]),
            means,
            edge_means,
            var_accum,
        )
    return _finalize_3d_batch_stds_numba(var_accum)

def _object_intensity_scan_3d_sparse_batch_numba(
    images: np.ndarray,
    z_indices: np.ndarray,
    y_indices: np.ndarray,
    x_indices: np.ndarray,
    object_indexes: np.ndarray,
    edge_flags: np.ndarray,
    object_count: int,
) -> ObjectIntensity3DScanResult:
    accum = _init_3d_batch_accumulators_numba(images.shape[0], object_count)
    for foreground_index in range(object_indexes.size):
        _accumulate_3d_batch_voxel_numba(
            images,
            int(z_indices[foreground_index]),
            int(y_indices[foreground_index]),
            int(x_indices[foreground_index]),
            int(object_indexes[foreground_index]),
            bool(edge_flags[foreground_index]),
            accum,
        )
    means, edge_means, mass_displacement, center_mass_x, center_mass_y, center_mass_z = (
        _finalize_3d_batch_means_numba(accum)
    )
    stds, edge_stds = _object_intensity_std_3d_sparse_batch_numba(
        images,
        z_indices,
        y_indices,
        x_indices,
        object_indexes,
        edge_flags,
        means,
        edge_means,
    )
    return (
        accum[0],
        accum[1],
        means,
        stds,
        accum[2],
        accum[3],
        accum[11],
        edge_means,
        edge_stds,
        accum[12],
        accum[13],
        mass_displacement,
        center_mass_x,
        center_mass_y,
        center_mass_z,
    )


logger = logging.getLogger(__name__)


ImageIntensityOutput: TypeAlias = np.ndarray | ImageMetadataPayload | MaskedImagePayload


ObjectIntensityLabelInput = ObjectLabelValue | np.ndarray


@dataclass(frozen=True)
class ObjectIntensityPreparedLabels:
    """Prepared object-label domain reused across same-label intensity images."""

    source: ObjectIntensityLabelInput
    dense_labels: np.ndarray
    object_domain: tuple[int, ...]
    projection: ConsecutiveObjectLabelIdProjection
    relabeled_labels: np.ndarray
    label_to_index: np.ndarray
    foreground_index: ObjectIntensityForegroundIndex | None = None

    @classmethod
    def from_source(
        cls, labels: ObjectIntensityLabelInput, dense_labels: np.ndarray
    ) -> ObjectIntensityPreparedLabels:
        label_array = np.ascontiguousarray(dense_labels, dtype=np.int32)
        projection = ConsecutiveObjectLabelIdProjection.from_dense_array(label_array)
        relabeled_labels = np.ascontiguousarray(
            projection.relabel_numpy_array(dtype=np.int32), dtype=np.int32
        )
        label_to_index = cls.label_to_index_for_projection(projection)
        foreground_index = (
            ObjectIntensityForegroundIndex.from_3d_labels(
                relabeled_labels, label_to_index
            )
            if relabeled_labels.ndim == 3
            else None
        )
        return cls(
            source=labels,
            dense_labels=label_array,
            object_domain=dense_object_label_measurement_row_domain(
                labels, projection.positive_label_ids
            ),
            projection=projection,
            relabeled_labels=relabeled_labels,
            label_to_index=label_to_index,
            foreground_index=foreground_index,
        )

    @classmethod
    def from_measurement(
        cls, *, image: object, labels: ObjectIntensityLabelInput, slice_index: int
    ) -> ObjectIntensityPreparedLabels:
        del image, slice_index
        return cls.from_source(
            labels,
            object_label_dense_array(labels, dtype=np.int32),
        )

    @staticmethod
    def label_to_index_for_projection(
        projection: ConsecutiveObjectLabelIdProjection,
    ) -> np.ndarray:
        label_to_index = np.full(projection.object_count + 1, -1, dtype=np.int64)
        if projection.has_objects:
            label_to_index[1:] = np.arange(projection.object_count, dtype=np.int64)
        return label_to_index

    @property
    def object_labels(self) -> np.ndarray:
        return self.projection.positive_label_ids.astype(np.int32, copy=False)

    @property
    def object_count(self) -> int:
        return self.projection.object_count

    @classmethod
    def coerce_optional(cls, raw: object) -> ObjectIntensityPreparedLabels | None:
        """Validate an optional prepared-labels carrier from runtime kwargs."""
        if raw is None or isinstance(raw, cls):
            return raw
        raise TypeError(
            f"object_intensity_prepared_labels must be ObjectIntensityPreparedLabels or None; got {type(raw).__name__}."
        )

    def maximum_intensity_positions(
        self,
        image: np.ndarray,
        *,
        backend_provider: BackendProviderInput,
    ) -> tuple[np.ndarray, ...]:
        """Return CellProfiler 4.2 maximum positions in this label domain."""
        label_ids = np.arange(1, self.object_count + 1, dtype=np.int32)
        valid_foreground = (self.relabeled_labels > 0) & np.isfinite(image)
        shape_backend = ShapeMeasurementBackendStrategy.for_memory_type(
            MemoryType.NUMPY,
            backend_provider=backend_provider,
        )
        positions = shape_backend.maximum_position_of_labels(
            image,
            self.relabeled_labels,
            label_ids,
            mask=valid_foreground,
        )
        if not bool(np.any(valid_foreground)):
            return positions
        measured_labels = np.unique(self.relabeled_labels[valid_foreground])
        unmeasured = ~np.isin(label_ids, measured_labels)
        if not bool(np.any(unmeasured)):
            return positions
        first_foreground_position = np.argwhere(valid_foreground)[0]
        return tuple(
            np.where(unmeasured, first_foreground_position[axis], coordinates)
            for axis, coordinates in enumerate(positions)
        )

    @property
    def measurement_row_identity(self) -> MeasurementObjectRowIdentity | None:
        """Return the row identity declared by the prepared label plane domain."""
        return ImagePayload.of(self.source).prepared_measurement_row_identity(
            MeasurementObjectRowIdentity.LABEL_ID
        )


class ObjectIntensityBackendStrategy(
    CellProfilerBackendStrategyMixin,
    metaclass=AutoRegisterMeta,
):
    """Object-intensity operations keyed by OpenHCS memory type/provider."""

    @abstractmethod
    def measure_prepared(
        self, image: np.ndarray, labels: ObjectIntensityPreparedLabels
    ) -> ObjectIntensityArrays:
        """Measure object intensity arrays with a prepared label domain."""

    def measure_prepared_batch(
        self, images: tuple[np.ndarray, ...], labels: ObjectIntensityPreparedLabels
    ) -> tuple[ObjectIntensityArrays, ...]:
        """Measure multiple images that share one prepared label domain."""
        return tuple((self.measure_prepared(image, labels) for image in images))


class NumbaNumpyObjectIntensityBackendStrategy(NumbaNumpyDefaultBackend, ObjectIntensityBackendStrategy):
    """Numba-accelerated NumPy object-intensity backend."""

    sparse_foreground_max_fraction: ClassVar[float] = 0.6

    def maximum_intensity_positions_batch(
        self,
        images: np.ndarray,
        labels: ObjectIntensityPreparedLabels,
    ) -> tuple[tuple[np.ndarray, ...], ...]:
        """Return exact maximum positions without repeating foreground scans."""
        if not bool(np.all(np.isfinite(images))):
            return tuple(
                labels.maximum_intensity_positions(
                    image,
                    backend_provider=self.backend_provider,
                )
                for image in images
            )

        foreground_index = labels.foreground_index
        image_batch = np.asarray(images)
        image_shape = image_batch.shape[1:]
        if foreground_index is None or not foreground_index.matches_shape(image_shape):
            raise ValueError(
                "Batched 3-D maximum positions require a matching prepared "
                "foreground index."
            )

        z_indices = foreground_index.z_indices
        y_indices = foreground_index.y_indices
        x_indices = foreground_index.x_indices
        source_positions = (
            z_indices * (image_shape[1] * image_shape[2])
            + y_indices * image_shape[2]
            + x_indices
        )
        flat_images = image_batch.reshape((image_batch.shape[0], -1))
        requested_indexes = np.arange(labels.object_count, dtype=np.int64)
        positions: list[tuple[np.ndarray, ...]] = []
        for flat_image in flat_images:
            order = _numpy124_ordered_label_maximum_indices(
                flat_image[source_positions],
                foreground_index.object_indexes,
                requested_indexes,
                labels.object_count - 1,
            )
            maximum_positions = np.zeros(labels.object_count, dtype=np.int64)
            maximum_positions[foreground_index.object_indexes[order]] = (
                source_positions[order]
            )
            positions.append(
                tuple(
                    np.asarray(coordinates, dtype=np.float64)
                    for coordinates in np.unravel_index(
                        maximum_positions,
                        image_shape,
                    )
                )
            )
        return tuple(positions)

    def measure_prepared(
        self, image: np.ndarray, labels: ObjectIntensityPreparedLabels
    ) -> ObjectIntensityArrays:
        image_array = np.ascontiguousarray(image)
        label_array = labels.dense_labels
        if image_array.ndim != 2 or label_array.ndim != 2:
            if image_array.ndim == 3 and label_array.ndim == 3:
                return self._measure_3d_prepared(image_array, labels)
            raise NotImplementedError(
                "NumPy object-intensity requires prepared labels in the exact image "
                f"domain; got image shape {image_array.shape!r} and label shape "
                f"{label_array.shape!r}."
            )
        if image_array.shape != label_array.shape:
            raise ValueError("image and labels must have matching shapes.")
        object_labels = labels.object_labels
        object_count = labels.object_count
        if object_count == 0:
            return ObjectIntensityArrays.empty(object_labels)
        arrays = _object_intensity_scan_numba(
            image_array, labels.relabeled_labels, object_labels, labels.label_to_index
        )
        quantiles = _object_intensity_quantiles(
            image_array,
            labels.relabeled_labels,
            object_labels,
            labels.label_to_index,
            arrays[0].astype(np.int64, copy=False),
        )
        return ObjectIntensityArrays.from_2d_scan_result(
            object_labels=object_labels,
            scan_result=arrays,
            quantile_result=quantiles,
        ).with_max_intensity_positions(
            labels.maximum_intensity_positions(
                image_array,
                backend_provider=self.backend_provider,
            )
        )

    def measure_prepared_batch(
        self, images: tuple[np.ndarray, ...], labels: ObjectIntensityPreparedLabels
    ) -> tuple[ObjectIntensityArrays, ...]:
        """Measure a homogeneous 3-D image batch against one label domain."""
        if not images:
            return ()
        image_arrays = tuple((np.ascontiguousarray(image) for image in images))
        if not all((image.ndim == 3 for image in image_arrays)):
            return super().measure_prepared_batch(images, labels)
        image_shape = image_arrays[0].shape
        if any((image.shape != image_shape for image in image_arrays)):
            raise ValueError("Batched object-intensity images must share shape.")
        relabeled_labels = labels.relabeled_labels
        if relabeled_labels.ndim != 3:
            return super().measure_prepared_batch(images, labels)
        if image_shape != relabeled_labels.shape:
            raise ValueError("image and labels must have matching shapes.")
        object_labels = labels.object_labels
        if labels.object_count == 0:
            return tuple(
                (ObjectIntensityArrays.empty(object_labels) for _image in images)
            )
        image_batch = np.ascontiguousarray(np.stack(image_arrays, axis=0))
        label_array = np.ascontiguousarray(relabeled_labels, dtype=np.int32)
        sparse_foreground_index = self._sparse_foreground_index_for_batch(
            labels, image_shape
        )
        if sparse_foreground_index is not None:
            measured_arrays = self._measure_sparse_prepared_batch(
                image_batch, labels, sparse_foreground_index
            )
        else:
            scan_started_at = time.perf_counter()
            scan_result = _object_intensity_scan_3d_batch_numba(
                image_batch, label_array, object_labels, labels.label_to_index
            )
            RuntimeProfileLogger.log(
                logger,
                "object_intensity_scan_3d_batch",
                time.perf_counter() - scan_started_at,
                images=len(images),
                objects=labels.object_count,
                voxels=image_arrays[0].size,
            )
            quantile_started_at = time.perf_counter()
            quantile_result = _object_intensity_quantiles_3d_batch_numba(
                image_batch,
                label_array,
                labels.label_to_index,
                scan_result[0].astype(np.int64, copy=False),
                1.0 / 3.0,
            )
            RuntimeProfileLogger.log(
                logger,
                "object_intensity_quantiles_3d_batch",
                time.perf_counter() - quantile_started_at,
                images=len(images),
                objects=labels.object_count,
                voxels=image_arrays[0].size,
            )
            measured_arrays = tuple(
                ObjectIntensityArrays.from_3d_scan_batch_result(
                    object_labels=object_labels,
                    scan_result=scan_result,
                    quantile_result=quantile_result,
                    image_index=image_index,
                )
                for image_index in range(len(images))
            )
        maximum_positions = self.maximum_intensity_positions_batch(
            image_batch,
            labels,
        )
        return tuple(
            measured.with_max_intensity_positions(positions)
            for measured, positions in zip(
                measured_arrays,
                maximum_positions,
                strict=True,
            )
        )

    def _sparse_foreground_index_for_batch(
        self, labels: ObjectIntensityPreparedLabels, image_shape: tuple[int, ...]
    ) -> ObjectIntensityForegroundIndex | None:
        """Return the prepared sparse index when it is cheaper than dense scan."""
        if len(image_shape) != 3:
            return None
        foreground_index = labels.foreground_index
        if foreground_index is None:
            return None
        shape_3d = (int(image_shape[0]), int(image_shape[1]), int(image_shape[2]))
        if not foreground_index.matches_shape(shape_3d):
            return None
        if foreground_index.foreground_fraction() > self.sparse_foreground_max_fraction:
            return None
        return foreground_index

    def _measure_sparse_prepared_batch(
        self,
        image_batch: np.ndarray,
        labels: ObjectIntensityPreparedLabels,
        foreground_index: ObjectIntensityForegroundIndex,
    ) -> tuple[ObjectIntensityArrays, ...]:
        """Measure sparse 3-D foreground voxels for a prepared label domain."""
        scan_started_at = time.perf_counter()
        scan_result = _object_intensity_scan_3d_sparse_batch_numba(
            image_batch,
            foreground_index.z_indices,
            foreground_index.y_indices,
            foreground_index.x_indices,
            foreground_index.object_indexes,
            foreground_index.edge_flags,
            labels.object_count,
        )
        RuntimeProfileLogger.log(
            logger,
            "object_intensity_scan_3d_sparse_batch",
            time.perf_counter() - scan_started_at,
            images=image_batch.shape[0],
            objects=labels.object_count,
            foreground_voxels=foreground_index.voxel_count,
        )
        quantile_started_at = time.perf_counter()
        quantile_result = _object_intensity_quantiles_3d_sparse_batch_numba(
            image_batch,
            foreground_index.z_indices,
            foreground_index.y_indices,
            foreground_index.x_indices,
            foreground_index.object_indexes,
            scan_result[0].astype(np.int64, copy=False),
            1.0 / 3.0,
        )
        RuntimeProfileLogger.log(
            logger,
            "object_intensity_quantiles_3d_sparse_batch",
            time.perf_counter() - quantile_started_at,
            images=image_batch.shape[0],
            objects=labels.object_count,
            foreground_voxels=foreground_index.voxel_count,
        )
        object_labels = labels.object_labels
        return tuple(
            (
                ObjectIntensityArrays.from_3d_scan_batch_result(
                    object_labels=object_labels,
                    scan_result=scan_result,
                    quantile_result=quantile_result,
                    image_index=image_index,
                )
                for image_index in range(image_batch.shape[0])
            )
        )

    def _measure_3d_prepared(
        self, image_array: np.ndarray, labels: ObjectIntensityPreparedLabels
    ) -> ObjectIntensityArrays:
        if image_array.shape != labels.relabeled_labels.shape:
            raise ValueError("image and labels must have matching shapes.")
        if labels.object_count == 0:
            return ObjectIntensityArrays.empty(labels.object_labels)
        return self.measure_prepared_batch((image_array,), labels)[0]

    def prepare_backend(self) -> None:
        """Compile object-intensity kernels outside measured execution."""
        image, labels = warmup_image_and_labels(
            (32, 32),
            ((slice(4, 16), slice(4, 16)), (slice(16, 28), slice(16, 28))),
        )
        self.measure_prepared(
            image,
            ObjectIntensityPreparedLabels.from_source(
                warmup_label_payload(labels, declared_object_ids=(1, 2)),
                labels,
            ),
        )
        image_3d, labels_3d = warmup_image_and_labels(
            (8, 16, 16),
            (
                (slice(1, 4), slice(3, 9), slice(3, 9)),
                (slice(4, 7), slice(7, 14), slice(7, 14)),
            ),
        )
        prepared_3d = ObjectIntensityPreparedLabels.from_source(
            warmup_label_payload(labels_3d, declared_object_ids=(1, 2)),
            labels_3d,
        )
        self.measure_prepared(image_3d, prepared_3d)
        self.measure_prepared_batch(
            (image_3d, np.ascontiguousarray(1.0 - image_3d)), prepared_3d
        )
        # Labels filling most of the volume take the dense scan, not the sparse one.
        dense_labels_3d = np.ones(image_3d.shape, dtype=np.int32)
        dense_labels_3d[4:] = 2
        self.measure_prepared(
            image_3d,
            ObjectIntensityPreparedLabels.from_source(
                warmup_label_payload(dense_labels_3d, declared_object_ids=(1, 2)),
                dense_labels_3d,
            ),
        )


def object_intensity_backend(
    *, backend_provider: BackendProviderInput = DEFAULT_CELLPROFILER_BACKEND_SELECTION
) -> ObjectIntensityBackendStrategy:
    """Return the selected object-intensity backend."""
    return ObjectIntensityBackendStrategy.for_memory_type(
        MemoryType.NUMPY, backend_provider=backend_provider
    )
