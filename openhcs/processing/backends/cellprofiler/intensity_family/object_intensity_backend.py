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
    ObjectLabelDomain,
    dense_object_label_measurement_row_domain,
)
from arraypipe.object_labels.runtime_object_labels import (
    ObjectLabelPayload,
    ObjectLabelValue,
    ObjectLabelVariantData,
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
from openhcs.processing.backends.cellprofiler.intensity_family.intensity_object_quantiles_numba import (
    ObjectIntensityArrays,
    _object_intensity_quantiles,
    _object_intensity_quantiles_3d_batch_numba,
    _object_intensity_quantiles_3d_sparse_batch_numba,
)
from openhcs.processing.backends.cellprofiler.intensity_family.intensity_object_scan_3d_sparse_numba import _object_intensity_scan_3d_sparse_batch_numba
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
            projection.relabel_numpy_array(label_array, dtype=np.int32), dtype=np.int32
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

    def with_relabeled_labels(
        self, relabeled_labels: np.ndarray
    ) -> ObjectIntensityPreparedLabels:
        relabeled = np.ascontiguousarray(relabeled_labels, dtype=np.int32)
        foreground_index = (
            ObjectIntensityForegroundIndex.from_3d_labels(
                relabeled, self.label_to_index
            )
            if relabeled.ndim == 3
            else None
        )
        return type(self)(
            source=self.source,
            dense_labels=self.dense_labels,
            object_domain=self.object_domain,
            projection=self.projection,
            relabeled_labels=relabeled,
            label_to_index=self.label_to_index,
            foreground_index=foreground_index,
        )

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
    def measure(
        self, image: np.ndarray, labels: ObjectIntensityLabelInput
    ) -> ObjectIntensityArrays:
        """Measure object intensity arrays for one image plane."""

    def measure_prepared(
        self, image: np.ndarray, labels: ObjectIntensityPreparedLabels
    ) -> ObjectIntensityArrays:
        """Measure object intensity arrays with a prepared label domain."""
        return self.measure(image, labels.source)

    def measure_prepared_batch(
        self, images: tuple[np.ndarray, ...], labels: ObjectIntensityPreparedLabels
    ) -> tuple[ObjectIntensityArrays, ...]:
        """Measure multiple images that share one prepared label domain."""
        return tuple((self.measure_prepared(image, labels) for image in images))


class NumbaNumpyObjectIntensityBackendStrategy(NumbaNumpyDefaultBackend, ObjectIntensityBackendStrategy):
    """Numba-accelerated NumPy object-intensity backend."""

    sparse_foreground_max_fraction: ClassVar[float] = 0.6

    def maximum_intensity_positions(
        self,
        image: np.ndarray,
        labels: ObjectIntensityPreparedLabels,
    ) -> tuple[np.ndarray, ...]:
        """Return CellProfiler 4.2 maximum positions in the label domain."""
        label_ids = np.arange(1, labels.object_count + 1, dtype=np.int32)
        valid_foreground = (labels.relabeled_labels > 0) & np.isfinite(image)
        shape_backend = ShapeMeasurementBackendStrategy.for_memory_type(
            MemoryType.NUMPY,
            backend_provider=self.backend_provider,
        )
        positions = shape_backend.maximum_position_of_labels(
            image,
            labels.relabeled_labels,
            label_ids,
            mask=valid_foreground,
        )
        if not bool(np.any(valid_foreground)):
            return positions
        measured_labels = np.unique(labels.relabeled_labels[valid_foreground])
        unmeasured = ~np.isin(label_ids, measured_labels)
        if not bool(np.any(unmeasured)):
            return positions
        first_foreground_position = np.argwhere(valid_foreground)[0]
        return tuple(
            np.where(unmeasured, first_foreground_position[axis], coordinates)
            for axis, coordinates in enumerate(positions)
        )

    def maximum_intensity_positions_batch(
        self,
        images: np.ndarray,
        labels: ObjectIntensityPreparedLabels,
    ) -> tuple[tuple[np.ndarray, ...], ...]:
        """Return exact maximum positions without repeating foreground scans."""
        if not bool(np.all(np.isfinite(images))):
            return tuple(
                self.maximum_intensity_positions(image, labels) for image in images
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

    def measure(
        self, image: np.ndarray, labels: ObjectIntensityLabelInput
    ) -> ObjectIntensityArrays:
        image_array = np.ascontiguousarray(image)
        label_array = np.ascontiguousarray(
            object_label_dense_array(labels, dtype=np.int32)
        )
        if image_array.ndim != 2 or label_array.ndim != 2:
            if image_array.ndim == 3 and label_array.ndim == 3:
                return self._measure_3d_prepared(
                    image_array,
                    ObjectIntensityPreparedLabels.from_source(labels, label_array),
                )
            raise NotImplementedError(
                "NumPy object-intensity requires image and labels already projected "
                "into the same 2-D or 3-D domain; got image shape "
                f"{image_array.shape!r} and label shape {label_array.shape!r}."
            )
        if image_array.shape != label_array.shape:
            raise ValueError("image and labels must have matching shapes.")
        return self.measure_prepared(
            image_array,
            ObjectIntensityPreparedLabels.from_source(labels, label_array),
        )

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
            self.maximum_intensity_positions(image_array, labels)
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
        image = np.linspace(0.0, 1.0, 32 * 32, dtype=np.float32).reshape((32, 32))
        labels = np.zeros(image.shape, dtype=np.int32)
        labels[4:16, 4:16] = 1
        labels[16:28, 16:28] = 2
        label_payload = ObjectLabelPayload(
            variant_data=ObjectLabelVariantData(labels=labels),
            domain=ObjectLabelDomain(declared_object_ids=(1, 2)),
        )
        self.measure(image, label_payload)
        image_3d = np.linspace(0.0, 1.0, 8 * 16 * 16, dtype=np.float32).reshape(
            (8, 16, 16)
        )
        labels_3d = np.zeros(image_3d.shape, dtype=np.int32)
        labels_3d[1:4, 3:9, 3:9] = 1
        labels_3d[4:7, 7:14, 7:14] = 2
        label_payload_3d = ObjectLabelPayload(
            variant_data=ObjectLabelVariantData(labels=labels_3d),
            domain=ObjectLabelDomain(declared_object_ids=(1, 2)),
        )
        self.measure(image_3d, label_payload_3d)
        prepared_3d = ObjectIntensityPreparedLabels.from_source(
            label_payload_3d,
            labels_3d,
        )
        self.measure_prepared_batch(
            (image_3d, np.ascontiguousarray(1.0 - image_3d)), prepared_3d
        )
        # Labels filling most of the volume take the dense scan, not the sparse one.
        dense_labels_3d = np.ones(image_3d.shape, dtype=np.int32)
        dense_labels_3d[4:] = 2
        self.measure(
            image_3d,
            ObjectLabelPayload(
                variant_data=ObjectLabelVariantData(labels=dense_labels_3d),
                domain=ObjectLabelDomain(declared_object_ids=(1, 2)),
            ),
        )


def object_intensity_backend(
    *, backend_provider: BackendProviderInput = DEFAULT_CELLPROFILER_BACKEND_SELECTION
) -> ObjectIntensityBackendStrategy:
    """Return the selected object-intensity backend."""
    return ObjectIntensityBackendStrategy.for_memory_type(
        MemoryType.NUMPY, backend_provider=backend_provider
    )
