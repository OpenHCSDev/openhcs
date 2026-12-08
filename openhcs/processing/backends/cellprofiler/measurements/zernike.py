"""Zernike backend strategies for CellProfiler-compatible measurements."""

from __future__ import annotations

from metaclass_registry.caches import ProcessLocalBoundedCache


from abc import abstractmethod
from collections.abc import Sequence
from dataclasses import dataclass
import logging
import os
from pathlib import Path
import pickle
import time
from typing import TypeAlias

import numpy as np
from metaclass_registry import AutoRegisterMeta
from openhcs.processing.backends.cellprofiler.measurements.zernike_descriptors import (
    IntensityZernikeFeatureAuthority,
    IntensityZernikeMeasurementFeature,
    ObjectIntensityZernikeMeasurementColumnarRows,
    ShapeZernikeFeatureAuthority,
    ShapeZernikeMeasurementFeature,
)
from openhcs.processing.backends.cellprofiler.shared._backend import (
    DEFAULT_CELLPROFILER_BACKEND_SELECTION,
    ArrayContentIdentity,
    BackendProvider,
    BackendProviderInput,
    CellProfilerBackendStrategyMixin,
)
from openhcs.constants.constants import MemoryType
from openhcs.core.payload.runtime_tabular_values import MeasurementObjectRowIdentity
from openhcs.core.payload.runtime_tabular_values import (
    ColumnarRows,
)
from openhcs.core.payload.runtime_image_values import (
    project_image_mask_to_data_domain,
)
from openhcs.core.payload.runtime_profile import RuntimeProfiler

_INTENSITY_DEBUG_TRACE_DIR_ENV = "OPENHCS_ZERNIKE_INTENSITY_DEBUG_TRACE_DIR"
logger = logging.getLogger(__name__)
runtime_profiler = RuntimeProfiler(logger)


ZernikeMomentIndexes: TypeAlias = tuple[tuple[int, int], ...]
ShapeZernikeMoments: TypeAlias = tuple[ZernikeMomentIndexes, np.ndarray]
IntensityZernikeMoments: TypeAlias = tuple[
    ZernikeMomentIndexes,
    np.ndarray,
    np.ndarray,
]


ShapeZernikeFeatureAuthority.MeasurementFeature = ShapeZernikeMeasurementFeature


IntensityZernikeFeatureAuthority.MeasurementFeature = IntensityZernikeMeasurementFeature


@dataclass(frozen=True, kw_only=True)
class _ZernikeLabelCoordinatesFields:
    """Shared per-object centers, radii, coordinates, and label values for Zernike moments."""

    centers: np.ndarray
    radii: np.ndarray
    y_coords: np.ndarray
    x_coords: np.ndarray
    label_values: np.ndarray


@dataclass(frozen=True, kw_only=True)
class _ZernikeLabelGeometry(_ZernikeLabelCoordinatesFields):
    raw_label_values: np.ndarray


@dataclass(frozen=True)
class ZernikeIntensityDebugArrayTrace(ArrayContentIdentity):
    """Content identity for one array role in an intensity-Zernike debug trace."""


@dataclass(frozen=True, kw_only=True)
class ZernikeIntensityDebugTrace(_ZernikeLabelCoordinatesFields):
    """Object-indexed Zernike state emitted only when debug tracing is enabled."""

    backend_provider: type[BackendProvider]
    image: ZernikeIntensityDebugArrayTrace
    labels: ZernikeIntensityDebugArrayTrace
    max_order: int
    object_ids: np.ndarray
    zernike_numbers: tuple[tuple[int, int], ...]
    areas: np.ndarray
    pixel_values: np.ndarray
    magnitudes: np.ndarray
    phases: np.ndarray

    @classmethod
    def from_intensity_measurement(
        cls,
        *,
        backend_provider: type[BackendProvider],
        image: np.ndarray,
        labels: np.ndarray,
        max_order: int,
        object_ids: np.ndarray,
        zernike_numbers: tuple[tuple[int, int], ...],
        centers: np.ndarray,
        radii: np.ndarray,
        areas: np.ndarray,
        y_coords: np.ndarray,
        x_coords: np.ndarray,
        label_values: np.ndarray,
        pixel_values: np.ndarray,
        magnitudes: np.ndarray,
        phases: np.ndarray,
    ) -> ZernikeIntensityDebugTrace:
        return cls(
            backend_provider=backend_provider,
            image=ZernikeIntensityDebugArrayTrace.from_array(image),
            labels=ZernikeIntensityDebugArrayTrace.from_array(labels),
            max_order=int(max_order),
            object_ids=np.ascontiguousarray(object_ids, dtype=np.int32),
            zernike_numbers=zernike_numbers,
            centers=np.ascontiguousarray(centers, dtype=np.float64),
            radii=np.ascontiguousarray(radii, dtype=np.float64),
            areas=np.ascontiguousarray(areas, dtype=np.float64),
            y_coords=np.ascontiguousarray(y_coords, dtype=np.int64),
            x_coords=np.ascontiguousarray(x_coords, dtype=np.int64),
            label_values=np.ascontiguousarray(label_values, dtype=np.int32),
            pixel_values=np.ascontiguousarray(pixel_values, dtype=np.float64),
            magnitudes=np.ascontiguousarray(magnitudes, dtype=np.float64),
            phases=np.ascontiguousarray(phases, dtype=np.float64),
        )

    def write_if_enabled(self) -> Path | None:
        trace_dir_text = os.environ.get(_INTENSITY_DEBUG_TRACE_DIR_ENV)
        if trace_dir_text is None or not trace_dir_text.strip():
            return None
        trace_dir = Path(trace_dir_text)
        trace_dir.mkdir(parents=True, exist_ok=True)
        filename = (
            f"zernike_intensity_{os.getpid()}_{time.time_ns()}_"
            f"{self.backend_provider.selection_name}_{self.object_ids.size}_"
            f"{self.max_order}_{self.image.digest.hex()}_"
            f"{self.labels.digest.hex()}.pkl"
        )
        path = trace_dir / filename
        with path.open("wb") as handle:
            pickle.dump(self, handle, protocol=pickle.HIGHEST_PROTOCOL)
        return path


@dataclass(frozen=True, slots=True)
class IntensityZernikeMeasurementRowsRequest:
    """Backend request for wide intensity-Zernike measurement columns."""

    image: np.ndarray
    labels: np.ndarray
    max_order: int
    include_phase: bool
    source_image_name: str
    image_mask: np.ndarray | None = None
    object_ids: Sequence[int] | None = None
    slice_index: int | None = None
    row_identity: MeasurementObjectRowIdentity | None = None
    backend_provider: BackendProviderInput = DEFAULT_CELLPROFILER_BACKEND_SELECTION

    def rows(self) -> ColumnarRows:
        labels_array = np.asarray(self.labels, dtype=np.int32)
        object_ids = (
            np.asarray(
                tuple(int(object_id) for object_id in self.object_ids), dtype=np.int32
            )
            if self.object_ids is not None
            else np.arange(
                1,
                (int(labels_array.max()) if labels_array.size else 0) + 1,
                dtype=np.int32,
            )
        )
        if object_ids.size <= 0:
            return ObjectIntensityZernikeMeasurementColumnarRows.empty(
                source_image_name=self.source_image_name,
                slice_index=self.slice_index,
                object_row_identity=self.row_identity,
            )

        zernike_indexes, magnitudes, phases = intensity_zernike_moments(
            self.image,
            labels_array,
            object_ids,
            image_mask=self.image_mask,
            max_order=int(self.max_order),
            backend_provider=self.backend_provider,
        )
        return ObjectIntensityZernikeMeasurementColumnarRows(
            object_ids=object_ids,
            zernike_indexes=zernike_indexes,
            magnitudes=magnitudes,
            phases=phases,
            include_phase=self.include_phase,
            source_image_name=self.source_image_name,
            phase_zero_extent=int(labels_array.max(initial=0)),
            slice_index=self.slice_index,
            object_row_identity=self.row_identity,
        )


@dataclass
class ZernikeLabelGeometryCache(
    ProcessLocalBoundedCache[
        tuple[str, tuple[int, ...], bytes, str, tuple[int, ...], bytes],
        _ZernikeLabelGeometry,
    ]
):
    """Process-local numerical geometry with shared bounded storage."""

    max_entries: int = 16


class ShapeZernikeBackendStrategy(
    CellProfilerBackendStrategyMixin,
    metaclass=AutoRegisterMeta,
):
    """Shape Zernike moment backends keyed by OpenHCS memory type."""


    @abstractmethod
    def shape_zernike_moments(
        self,
        labels: np.ndarray,
        measured_labels: np.ndarray,
        *,
        max_order: int,
    ) -> ShapeZernikeMoments:
        """Return Zernike indexes and dense-label moment values."""

    @abstractmethod
    def intensity_zernike_moments(
        self,
        image: np.ndarray,
        labels: np.ndarray,
        measured_labels: np.ndarray,
        *,
        image_mask: np.ndarray,
        max_order: int,
    ) -> IntensityZernikeMoments:
        """Return intensity-weighted Zernike magnitudes and phases."""


def shape_zernike_moments(
    labels: np.ndarray,
    measured_labels: np.ndarray,
    *,
    max_order: int,
    backend_provider: BackendProviderInput = DEFAULT_CELLPROFILER_BACKEND_SELECTION,
) -> ShapeZernikeMoments:
    """Return shape Zernike moments through the selected backend."""
    return ShapeZernikeBackendStrategy.for_memory_type(
        MemoryType.NUMPY,
        backend_provider=backend_provider,
    ).shape_zernike_moments(
        labels,
        measured_labels,
        max_order=max_order,
    )


def intensity_zernike_moments(
    image: np.ndarray,
    labels: np.ndarray,
    measured_labels: np.ndarray,
    *,
    image_mask: np.ndarray | None = None,
    max_order: int,
    backend_provider: BackendProviderInput = DEFAULT_CELLPROFILER_BACKEND_SELECTION,
) -> IntensityZernikeMoments:
    """Return intensity-weighted Zernike moments through the selected backend."""
    image_array = np.asarray(image, dtype=np.float64)
    resolved_mask = (
        np.ones(image_array.shape, dtype=bool)
        if image_mask is None
        else _project_intensity_zernike_image_mask(image_mask, image_array)
    )
    return ShapeZernikeBackendStrategy.for_memory_type(
        MemoryType.NUMPY,
        backend_provider=backend_provider,
    ).intensity_zernike_moments(
        image_array,
        labels,
        measured_labels,
        image_mask=resolved_mask,
        max_order=max_order,
    )


def _project_intensity_zernike_image_mask(
    image_mask: np.ndarray,
    image: np.ndarray,
) -> np.ndarray:
    projected = project_image_mask_to_data_domain(image_mask, image)
    if projected is None:
        raise ValueError(
            f"Intensity Zernike image mask cannot be projected into image domain; got mask {np.shape(image_mask)!r} for image {np.shape(image)!r}."
        )
    return np.asarray(projected, dtype=bool)


def _zernike_indexes_array(max_order: int) -> np.ndarray:
    indexes: list[tuple[int, int]] = []
    for n_value in range(0, int(max_order) + 1):
        for m_value in range(n_value % 2, n_value + 1, 2):
            indexes.append((n_value, m_value))
    return np.asarray(indexes, dtype=np.int32).reshape(-1, 2)
