from __future__ import annotations

import numpy as np
from arraypipe.util.numba_runtime import njit

from openhcs.processing.backends.cellprofiler.intensity_family.intensity_object_quantiles_numba import ObjectIntensity3DScanResult
from openhcs.processing.backends.cellprofiler.intensity_family.intensity_object_scan_numba import (
    _accumulate_3d_batch_variance_voxel_numba,
    _accumulate_3d_batch_voxel_numba,
    _finalize_3d_batch_means_numba,
    _finalize_3d_batch_stds_numba,
    _init_3d_batch_accumulators_numba,
)


@njit(cache=True)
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


@njit(cache=True)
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
