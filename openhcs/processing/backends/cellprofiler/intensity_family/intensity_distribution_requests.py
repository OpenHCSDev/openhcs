from __future__ import annotations

from dataclasses import dataclass

import numpy as np
from arraypipe.util.numba_runtime import njit
from metaclass_registry.caches import ProcessLocalBoundedCache

from openhcs.processing.backends.cellprofiler.intensity_family.intensity_distribution_module import BinCountWantsScaledMixin
from openhcs.processing.backends.cellprofiler.segmentation.secondary_backends import SecondaryPropagationBackendStrategy
from openhcs.processing.backends.cellprofiler.shared._backend import ArrayContentIdentity
from openhcs.processing.backends.cellprofiler.shared.field_mixins import ImageLabelsFieldsMixin


@dataclass
class RadialLabelGeometryCache(
    ProcessLocalBoundedCache[
        "RadialLabelGeometryCacheKey", "RadialLabelGeometry"
    ]
):
    """Process-local numerical geometry with shared bounded storage."""

    max_entries: int = 16


@dataclass(frozen=True, kw_only=True)
class CenterLabelsCentersIMixin:
    """Shared center_labels, centers_i, centers_j declarations."""

    center_labels: np.ndarray
    centers_i: np.ndarray
    centers_j: np.ndarray


@dataclass(frozen=True, kw_only=True)
class RadialCenterDistanceFields(CenterLabelsCentersIMixin):
    """CellProfiler center-propagation fields for radial measurements."""

    d_from_center: np.ndarray


@dataclass(frozen=True, kw_only=True)
class RadialCenterPropagationRequest(CenterLabelsCentersIMixin):
    """Nearest-center propagation for radial intensity-distribution geometry."""

    object_labels: np.ndarray
    propagation_backend: SecondaryPropagationBackendStrategy

    def fields(self) -> tuple[np.ndarray, np.ndarray]:
        """Use exact octile paths where unobstructed; propagate obstructed labels."""
        labels = np.ascontiguousarray(self.object_labels, dtype=np.int32)
        (
            d_from_center,
            propagated_center_labels,
            obstructed,
            min_rows,
            min_columns,
            max_rows,
            max_columns,
        ) = _radial_unobstructed_center_fields(
            labels,
            np.asarray(self.centers_i, dtype=np.float64),
            np.asarray(self.centers_j, dtype=np.float64),
        )
        seed_labels = np.asarray(self.center_labels, dtype=np.int32)
        for label in np.flatnonzero(obstructed):
            if min_rows[label] > max_rows[label]:
                continue
            row_start, row_stop = int(min_rows[label]), int(max_rows[label]) + 1
            column_start, column_stop = (
                int(min_columns[label]),
                int(max_columns[label]) + 1,
            )
            local_labels = labels[row_start:row_stop, column_start:column_stop]
            mask = np.ascontiguousarray(local_labels == label)
            local_seeds = np.where(
                mask,
                seed_labels[row_start:row_stop, column_start:column_stop],
                0,
            ).astype(np.int32, copy=False)
            propagation = self.propagation_backend.propagate_zero_image_result(
                local_seeds, mask, 1
            )
            local_distances = d_from_center[
                row_start:row_stop, column_start:column_stop
            ]
            local_propagated = propagated_center_labels[
                row_start:row_stop, column_start:column_stop
            ]
            local_distances[mask] = propagation.distances[mask]
            local_propagated[mask] = propagation.labels[mask]
        return (d_from_center, propagated_center_labels)


@njit(cache=True)
def _radial_unobstructed_center_fields(
    labels: np.ndarray,
    centers_i: np.ndarray,
    centers_j: np.ndarray,
) -> tuple[
    np.ndarray,
    np.ndarray,
    np.ndarray,
    np.ndarray,
    np.ndarray,
    np.ndarray,
    np.ndarray,
]:
    """Find labels with an octile shortest path from every pixel to its seed."""
    height, width = labels.shape
    object_count = centers_i.size
    distances = np.zeros((height, width), dtype=np.float64)
    propagated = np.zeros((height, width), dtype=np.int32)
    obstructed = np.zeros(object_count + 1, dtype=np.bool_)
    min_rows = np.full(object_count + 1, height, dtype=np.int32)
    min_columns = np.full(object_count + 1, width, dtype=np.int32)
    max_rows = np.zeros(object_count + 1, dtype=np.int32)
    max_columns = np.zeros(object_count + 1, dtype=np.int32)
    diagonal_extra = np.sqrt(2.0) - 1.0
    for row in range(height):
        for column in range(width):
            label = labels[row, column]
            if label <= 0 or label > object_count:
                continue
            if row < min_rows[label]:
                min_rows[label] = row
            if column < min_columns[label]:
                min_columns[label] = column
            if row > max_rows[label]:
                max_rows[label] = row
            if column > max_columns[label]:
                max_columns[label] = column
            if not np.isfinite(centers_i[label - 1]) or not np.isfinite(
                centers_j[label - 1]
            ):
                obstructed[label] = True
                continue
            center_row = int(centers_i[label - 1])
            center_column = int(centers_j[label - 1])
            if (
                not (0 <= center_row < height)
                or not (0 <= center_column < width)
                or labels[center_row, center_column] != label
            ):
                obstructed[label] = True
                continue
            row_delta = center_row - row
            column_delta = center_column - column
            row_distance = abs(row_delta)
            column_distance = abs(column_delta)
            row_step = 1 if row_delta > 0 else -1 if row_delta < 0 else 0
            column_step = 1 if column_delta > 0 else -1 if column_delta < 0 else 0
            has_predecessor = row_distance == 0 and column_distance == 0
            if (
                row_distance > 0
                and column_distance > 0
                and labels[row + row_step, column + column_step] == label
            ):
                has_predecessor = True
            if (
                row_distance > column_distance
                and labels[row + row_step, column] == label
            ):
                has_predecessor = True
            if (
                column_distance > row_distance
                and labels[row, column + column_step] == label
            ):
                has_predecessor = True
            if not has_predecessor:
                obstructed[label] = True
            if row_distance > column_distance:
                distances[row, column] = row_distance + diagonal_extra * column_distance
            else:
                distances[row, column] = column_distance + diagonal_extra * row_distance
            propagated[row, column] = label
    return (
        distances,
        propagated,
        obstructed,
        min_rows,
        min_columns,
        max_rows,
        max_columns,
    )


@dataclass(frozen=True)
class RadialLabelGeometryCacheKey(ArrayContentIdentity):
    """Content identity for radial geometry derived only from object labels."""

    @classmethod
    def from_labels(cls, labels: np.ndarray) -> RadialLabelGeometryCacheKey:
        return cls.from_array(labels, dtype=np.int32)


@dataclass(frozen=True)
class RadialLabelGeometry:
    """Label-only radial geometry shared by all intensity images for a label plane."""

    d_to_edge: np.ndarray
    center_fields: RadialCenterDistanceFields


@dataclass(frozen=True, kw_only=True)
class RadialDistributionMeasureRequest(
    ImageLabelsFieldsMixin,
    BinCountWantsScaledMixin,
    CenterLabelsCentersIMixin,
):
    """Complete per-plane radial-distribution measurement request."""

    d_to_edge: np.ndarray
    d_from_center: np.ndarray

    @classmethod
    def from_geometry(
        cls,
        image: np.ndarray,
        labels: np.ndarray,
        geometry: RadialLabelGeometry,
        *,
        bin_count: int,
        wants_scaled: bool,
        maximum_radius: int,
    ) -> RadialDistributionMeasureRequest:
        """Project a measurement request from the shared label geometry."""
        return cls(
            image=image,
            labels=labels,
            d_to_edge=geometry.d_to_edge,
            d_from_center=geometry.center_fields.d_from_center,
            center_labels=geometry.center_fields.center_labels,
            centers_i=geometry.center_fields.centers_i,
            centers_j=geometry.center_fields.centers_j,
            bin_count=bin_count,
            wants_scaled=wants_scaled,
            maximum_radius=maximum_radius,
        )

    def arrays(
        self,
    ) -> tuple[
        np.ndarray,
        np.ndarray,
        np.ndarray,
        np.ndarray,
        np.ndarray,
        np.ndarray,
        np.ndarray,
    ]:
        """Return validated dense arrays for radial backend execution."""
        image_array = np.ascontiguousarray(self.image)
        labels_array = np.ascontiguousarray(self.labels, dtype=np.int32)
        d_to_edge_array = np.ascontiguousarray(self.d_to_edge, dtype=np.float64)
        d_from_center_array = np.ascontiguousarray(self.d_from_center, dtype=np.float64)
        center_labels_array = np.ascontiguousarray(self.center_labels, dtype=np.int32)
        centers_i_array = np.ascontiguousarray(self.centers_i, dtype=np.float64)
        centers_j_array = np.ascontiguousarray(self.centers_j, dtype=np.float64)
        if image_array.ndim != 2 or labels_array.ndim != 2:
            raise NotImplementedError(
                f"CellProfiler radial intensity distribution currently supports 2-D NumPy planes, got image {image_array.shape!r} and labels {labels_array.shape!r}."
            )
        if labels_array.shape != image_array.shape:
            raise ValueError(
                f"Radial distribution labels must match the image shape; got labels {labels_array.shape!r} for image {image_array.shape!r}."
            )
        if any(
            array.shape != image_array.shape
            for array in (d_to_edge_array, d_from_center_array, center_labels_array)
        ):
            raise ValueError("Radial distribution geometry must match the image shape.")
        if centers_i_array.ndim != 1 or centers_i_array.shape != centers_j_array.shape:
            raise ValueError(
                "Radial distribution center coordinates must be equal-length vectors."
            )
        if int(center_labels_array.max(initial=0)) > centers_i_array.size:
            raise ValueError(
                "Radial distribution center labels exceed the declared center coordinates."
            )
        if self.bin_count <= 0:
            raise ValueError(f"bin_count must be positive, got {self.bin_count!r}.")
        return (
            image_array,
            labels_array,
            d_to_edge_array,
            d_from_center_array,
            center_labels_array,
            centers_i_array,
            centers_j_array,
        )
