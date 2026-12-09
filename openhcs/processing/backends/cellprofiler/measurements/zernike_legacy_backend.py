"""Numba-accelerated legacy fast shape/intensity Zernike backend strategy."""

from __future__ import annotations

import math
import time

import numpy as np

from openhcs.core.util.numba_runtime import njit
from openhcs.processing.backends.cellprofiler.measurements.zernike import (
    IntensityZernikeMoments,
    ShapeZernikeBackendStrategy,
    ShapeZernikeMoments,
    ZernikeIntensityDebugTrace,
    ZernikeLabelGeometryCache,
    _zernike_indexes_array,
    _ZernikeLabelGeometry,
    runtime_profiler,
)
from openhcs.processing.backends.cellprofiler.shared._backend import (
    ArrayContentIdentity,
    LegacyFastNumpyBackend,
)
from openhcs.processing.backends.cellprofiler.shared.label_geometry import minimum_enclosing_circle_from_labels


class LegacyFastNumpyShapeZernikeBackendStrategy(
    LegacyFastNumpyBackend,
    ShapeZernikeBackendStrategy,
):
    """Default shape-Zernike backend using shared label geometry."""

    @staticmethod
    def zernike_label_geometry(
        labels: np.ndarray,
        object_ids: np.ndarray,
    ) -> _ZernikeLabelGeometry:
        """Return exact cached label geometry shared by shape/intensity Zernikes."""
        total_started_at = time.perf_counter()
        labels_array = np.ascontiguousarray(labels, dtype=np.int32)
        object_ids_array = np.ascontiguousarray(object_ids, dtype=np.int32)
        key_started_at = time.perf_counter()
        key = (
            ArrayContentIdentity.from_array(labels_array),
            ArrayContentIdentity.from_array(object_ids_array),
        )
        runtime_profiler.log(
            "zernike_geometry_key",
            time.perf_counter() - key_started_at,
            objects=object_ids_array.size,
        )
        entry = ZernikeLabelGeometryCache.process_cache().cached_value(key)
        if entry is not None:
            runtime_profiler.log(
                "zernike_geometry_cache_hit",
                time.perf_counter() - total_started_at,
                objects=object_ids_array.size,
            )
            return entry

        circle_started_at = time.perf_counter()
        centers, radii = minimum_enclosing_circle_from_labels(
            labels_array,
            object_ids_array,
        )
        runtime_profiler.log(
            "zernike_geometry_min_enclosing_circle",
            time.perf_counter() - circle_started_at,
            objects=object_ids_array.size,
        )
        compact_started_at = time.perf_counter()
        y_coords, x_coords = np.nonzero(labels_array > 0)
        label_to_row = np.zeros(int(labels_array.max(initial=0)) + 1, dtype=np.int32)
        valid_object_ids = object_ids_array[
            (object_ids_array > 0) & (object_ids_array < label_to_row.size)
        ]
        label_to_row[valid_object_ids] = np.arange(
            1,
            valid_object_ids.size + 1,
            dtype=np.int32,
        )
        label_values = label_to_row[labels_array[y_coords, x_coords]]
        raw_label_values = np.ascontiguousarray(
            labels_array[y_coords, x_coords],
            dtype=np.int32,
        )
        runtime_profiler.log(
            "zernike_geometry_compact_pixels",
            time.perf_counter() - compact_started_at,
            pixels=label_values.size,
        )
        geometry = _ZernikeLabelGeometry(
            centers=np.ascontiguousarray(centers, dtype=np.float64),
            radii=np.ascontiguousarray(radii, dtype=np.float64),
            y_coords=np.ascontiguousarray(y_coords, dtype=np.float64),
            x_coords=np.ascontiguousarray(x_coords, dtype=np.float64),
            label_values=np.ascontiguousarray(label_values, dtype=np.int32),
            raw_label_values=raw_label_values,
        )
        ZernikeLabelGeometryCache.process_cache().store_value(key, geometry)
        runtime_profiler.log(
            "zernike_geometry_total",
            time.perf_counter() - total_started_at,
            objects=object_ids_array.size,
            pixels=label_values.size,
        )
        return geometry

    @staticmethod
    def zernike_radial_terms(
        zernike_numbers: np.ndarray,
    ) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
        """Return radial-polynomial coefficients in Numba-friendly dense arrays."""
        numbers = np.asarray(zernike_numbers, dtype=np.int64)
        max_terms = 1
        for n_value, m_value in numbers:
            max_terms = max(max_terms, (int(n_value) - abs(int(m_value))) // 2 + 1)

        coefficients = np.zeros((numbers.shape[0], max_terms), dtype=np.float64)
        exponents = np.zeros((numbers.shape[0], max_terms), dtype=np.int64)
        term_counts = np.zeros(numbers.shape[0], dtype=np.int64)
        for zernike_index, (n_value, m_value) in enumerate(numbers):
            n = int(n_value)
            m = abs(int(m_value))
            term_count = (n - m) // 2 + 1
            term_counts[zernike_index] = term_count
            for s in range(term_count):
                coefficients[zernike_index, s] = (
                    (-1.0 if s % 2 else 1.0)
                    * float(math.factorial(n - s))
                    / (
                        float(math.factorial(s))
                        * float(math.factorial((n + m) // 2 - s))
                        * float(math.factorial((n - m) // 2 - s))
                    )
                )
                exponents[zernike_index, s] = n - 2 * s
        return (
            np.ascontiguousarray(coefficients),
            np.ascontiguousarray(exponents),
            np.ascontiguousarray(term_counts),
        )

    def shape_zernike_moments(
        self,
        labels: np.ndarray,
        measured_labels: np.ndarray,
        *,
        max_order: int,
    ) -> ShapeZernikeMoments:
        labels_array = np.asarray(labels, dtype=np.int32)
        measured_label_ids = np.asarray(measured_labels, dtype=np.int32)
        zernike_numbers_array = _zernike_indexes_array(int(max_order))
        zernike_numbers = tuple((int(n), int(m)) for n, m in zernike_numbers_array)
        if measured_label_ids.size == 0:
            return zernike_numbers, np.zeros(
                (0, len(zernike_numbers)),
                dtype=float,
            )
        if labels_array.size == 0 or int(labels_array.max()) <= 0:
            return zernike_numbers, np.zeros(
                (measured_label_ids.size, len(zernike_numbers)),
                dtype=float,
            )
        if not zernike_numbers:
            return zernike_numbers, np.zeros((measured_label_ids.size, 0), dtype=float)
        centers, radii = minimum_enclosing_circle_from_labels(
            labels_array,
            measured_label_ids,
        )
        score_started_at = time.perf_counter()
        y_coords, x_coords = np.nonzero(labels_array > 0)
        label_to_row = np.zeros(int(labels_array.max(initial=0)) + 1, dtype=np.int32)
        valid_measured_positions = np.nonzero(
            (measured_label_ids > 0) & (measured_label_ids < label_to_row.size)
        )[0]
        label_to_row[measured_label_ids[valid_measured_positions]] = (
            valid_measured_positions.astype(np.int32) + 1
        )
        label_values = label_to_row[labels_array[y_coords, x_coords]]
        valid_pixels = label_values > 0
        coefficients, exponents, term_counts = self.zernike_radial_terms(
            zernike_numbers_array
        )
        score_context = (
            np.ascontiguousarray(centers, dtype=np.float64),
            np.ascontiguousarray(radii, dtype=np.float64),
            np.ascontiguousarray(zernike_numbers_array, dtype=np.int64),
            coefficients,
            exponents,
            term_counts,
            int(measured_label_ids.size),
        )
        values = _score_zernike_moments_direct_numba(
            np.ascontiguousarray(label_values[valid_pixels], dtype=np.int32),
            np.ascontiguousarray(y_coords[valid_pixels], dtype=np.int64),
            np.ascontiguousarray(x_coords[valid_pixels], dtype=np.int64),
            score_context,
            np.ascontiguousarray(np.pi * np.square(radii), dtype=np.float64),
        )
        runtime_profiler.log(
            "zernike_shape_score",
            time.perf_counter() - score_started_at,
            objects=int(measured_label_ids.size),
            orders=len(zernike_numbers),
        )
        return zernike_numbers, np.asarray(values, dtype=np.float64)

    def intensity_zernike_moments(
        self,
        image: np.ndarray,
        labels: np.ndarray,
        measured_labels: np.ndarray,
        *,
        image_mask: np.ndarray,
        max_order: int,
    ) -> IntensityZernikeMoments:
        image_array = np.asarray(image, dtype=np.float64)
        labels_array = np.asarray(labels, dtype=np.int32)
        image_mask_array = np.asarray(image_mask, dtype=bool)
        measured_label_ids = np.asarray(measured_labels, dtype=np.int32)
        zernike_numbers_array = _zernike_indexes_array(int(max_order))
        zernike_numbers = tuple((int(n), int(m)) for n, m in zernike_numbers_array)
        if measured_label_ids.size == 0 or zernike_numbers_array.size == 0:
            return (
                zernike_numbers,
                np.zeros((measured_label_ids.size, len(zernike_numbers)), dtype=float),
                np.zeros((measured_label_ids.size, len(zernike_numbers)), dtype=float),
            )

        geometry = self.zernike_label_geometry(
            labels_array,
            measured_label_ids,
        )
        if geometry.y_coords.size == 0:
            return (
                zernike_numbers,
                np.full((measured_label_ids.size, len(zernike_numbers)), np.nan),
                np.full((measured_label_ids.size, len(zernike_numbers)), np.nan),
            )

        centers = geometry.centers
        radii = geometry.radii
        y_coords = geometry.y_coords.astype(np.int64, copy=False)
        x_coords = geometry.x_coords.astype(np.int64, copy=False)
        label_values = geometry.label_values
        in_bounds = (
            (y_coords >= 0)
            & (x_coords >= 0)
            & (y_coords < image_array.shape[0])
            & (x_coords < image_array.shape[1])
        )
        in_bounds[in_bounds] &= image_mask_array[
            y_coords[in_bounds], x_coords[in_bounds]
        ]
        valid = (
            (label_values > 0)
            & (label_values <= measured_label_ids.size)
            & np.isfinite(radii[label_values - 1])
            & (radii[label_values - 1] > 0)
            & in_bounds
        )
        y_coords = np.ascontiguousarray(y_coords[valid], dtype=np.int64)
        x_coords = np.ascontiguousarray(x_coords[valid], dtype=np.int64)
        label_values = np.ascontiguousarray(label_values[valid], dtype=np.int32)
        if y_coords.size == 0:
            return (
                zernike_numbers,
                np.full((measured_label_ids.size, len(zernike_numbers)), np.nan),
                np.full((measured_label_ids.size, len(zernike_numbers)), np.nan),
            )

        coefficients, exponents, term_counts = self.zernike_radial_terms(
            zernike_numbers_array
        )
        score_started_at = time.perf_counter()
        score_context = (
            np.ascontiguousarray(centers, dtype=np.float64),
            np.ascontiguousarray(radii, dtype=np.float64),
            np.ascontiguousarray(zernike_numbers_array, dtype=np.int64),
            coefficients,
            exponents,
            term_counts,
            int(measured_label_ids.size),
        )
        magnitudes, phases = _score_intensity_zernike_moments_direct_numba(
            np.ascontiguousarray(image_array, dtype=np.float64),
            label_values,
            y_coords,
            x_coords,
            score_context,
        )
        runtime_profiler.log(
            "zernike_intensity_score",
            time.perf_counter() - score_started_at,
            objects=int(measured_label_ids.size),
            pixels=int(y_coords.size),
            orders=zernike_numbers_array.shape[0],
        )
        ZernikeIntensityDebugTrace.from_intensity_measurement(
            backend_provider=self.backend_provider,
            image=image_array,
            labels=labels_array,
            max_order=max_order,
            object_ids=measured_label_ids,
            zernike_numbers=zernike_numbers,
            centers=centers,
            radii=radii,
            areas=np.bincount(
                label_values,
                minlength=measured_label_ids.size + 1,
            )[
                1:
            ].astype(np.float64),
            y_coords=y_coords,
            x_coords=x_coords,
            label_values=label_values,
            pixel_values=image_array[y_coords, x_coords],
            magnitudes=magnitudes,
            phases=phases,
        ).write_if_enabled()
        return zernike_numbers, magnitudes, phases


@njit(cache=True)
def _zernike_max_order_numba(zernike_numbers: np.ndarray) -> int:
    zernike_count = zernike_numbers.shape[0]
    max_order = 0
    for zernike_index in range(zernike_count):
        n_value = int(zernike_numbers[zernike_index, 0])
        m_value = abs(int(zernike_numbers[zernike_index, 1]))
        if n_value > max_order:
            max_order = n_value
        if m_value > max_order:
            max_order = m_value
    return max_order


@njit(cache=True)
def _prepare_zernike_pixel_basis_numba(
    normalized_y: float,
    normalized_x: float,
    max_order: int,
    rho_powers: np.ndarray,
    cos_by_m: np.ndarray,
    sin_by_m: np.ndarray,
) -> bool:
    rho_squared = normalized_x * normalized_x + normalized_y * normalized_y
    if rho_squared > 1.0:
        return False
    rho = np.sqrt(rho_squared)
    rho_powers[0] = 1.0
    for order in range(1, max_order + 1):
        rho_powers[order] = rho_powers[order - 1] * rho

    cos_by_m[0] = 1.0
    sin_by_m[0] = 0.0
    if max_order > 0:
        if rho > 0.0:
            cos_theta = normalized_y / rho
            sin_theta = normalized_x / rho
        else:
            cos_theta = 1.0
            sin_theta = 0.0
        cos_by_m[1] = cos_theta
        sin_by_m[1] = sin_theta
        for order in range(2, max_order + 1):
            cos_by_m[order] = (
                cos_by_m[order - 1] * cos_theta - sin_by_m[order - 1] * sin_theta
            )
            sin_by_m[order] = (
                sin_by_m[order - 1] * cos_theta + cos_by_m[order - 1] * sin_theta
            )
    return True


@njit(cache=True)
def _accumulate_zernike_projection_numba(
    object_index: int,
    weight: float,
    zernike_numbers: np.ndarray,
    coefficients: np.ndarray,
    exponents: np.ndarray,
    term_counts: np.ndarray,
    rho_powers: np.ndarray,
    cos_by_m: np.ndarray,
    sin_by_m: np.ndarray,
    real_sums: np.ndarray,
    imag_sums: np.ndarray,
) -> None:
    zernike_count = zernike_numbers.shape[0]
    for zernike_index in range(zernike_count):
        radial = 0.0
        for term_index in range(term_counts[zernike_index]):
            radial += (
                coefficients[zernike_index, term_index]
                * rho_powers[exponents[zernike_index, term_index]]
            )
        m = abs(zernike_numbers[zernike_index, 1])
        real_sums[object_index, zernike_index] += weight * radial * cos_by_m[m]
        imag_sums[object_index, zernike_index] += weight * radial * sin_by_m[m]


@njit(cache=True)
def _score_zernike_moments_direct_numba(
    label_values: np.ndarray,
    y_coords: np.ndarray,
    x_coords: np.ndarray,
    score_context: tuple,
    denominators: np.ndarray,
) -> np.ndarray:
    (
        centers,
        radii,
        zernike_numbers,
        coefficients,
        exponents,
        term_counts,
        object_count,
    ) = score_context
    zernike_count = zernike_numbers.shape[0]
    real_sums = np.zeros((object_count, zernike_count), dtype=np.float64)
    imag_sums = np.zeros((object_count, zernike_count), dtype=np.float64)
    max_order = _zernike_max_order_numba(zernike_numbers)
    rho_powers = np.empty(max_order + 1, dtype=np.float64)
    cos_by_m = np.empty(max_order + 1, dtype=np.float64)
    sin_by_m = np.empty(max_order + 1, dtype=np.float64)
    for pixel_index in range(label_values.size):
        object_index = label_values[pixel_index] - 1
        if object_index < 0 or object_index >= object_count:
            continue
        radius = radii[object_index]
        if not np.isfinite(radius) or radius <= 0.0:
            continue
        normalized_y = (y_coords[pixel_index] - centers[object_index, 0]) / radius
        normalized_x = (x_coords[pixel_index] - centers[object_index, 1]) / radius
        if _prepare_zernike_pixel_basis_numba(
            normalized_y,
            normalized_x,
            max_order,
            rho_powers,
            cos_by_m,
            sin_by_m,
        ):
            _accumulate_zernike_projection_numba(
                object_index,
                1.0,
                zernike_numbers,
                coefficients,
                exponents,
                term_counts,
                rho_powers,
                cos_by_m,
                sin_by_m,
                real_sums,
                imag_sums,
            )

    output = np.empty((object_count, zernike_count), dtype=np.float64)
    for object_index in range(object_count):
        denominator = denominators[object_index]
        if not np.isfinite(denominator) or denominator <= 0.0:
            for zernike_index in range(zernike_count):
                output[object_index, zernike_index] = np.nan
            continue
        for zernike_index in range(zernike_count):
            real_value = real_sums[object_index, zernike_index]
            imag_value = imag_sums[object_index, zernike_index]
            output[object_index, zernike_index] = (
                np.sqrt(real_value * real_value + imag_value * imag_value) / denominator
            )
    return output


@njit(cache=True)
def _score_intensity_zernike_moments_direct_numba(
    image: np.ndarray,
    label_values: np.ndarray,
    y_coords: np.ndarray,
    x_coords: np.ndarray,
    score_context: tuple,
) -> tuple[np.ndarray, np.ndarray]:
    (
        centers,
        radii,
        zernike_numbers,
        coefficients,
        exponents,
        term_counts,
        object_count,
    ) = score_context
    zernike_count = zernike_numbers.shape[0]
    real_sums = np.zeros((object_count, zernike_count), dtype=np.float64)
    imag_sums = np.zeros((object_count, zernike_count), dtype=np.float64)
    areas = np.zeros(object_count, dtype=np.float64)
    max_order = _zernike_max_order_numba(zernike_numbers)
    rho_powers = np.empty(max_order + 1, dtype=np.float64)
    cos_by_m = np.empty(max_order + 1, dtype=np.float64)
    sin_by_m = np.empty(max_order + 1, dtype=np.float64)
    for pixel_index in range(label_values.size):
        object_index = label_values[pixel_index] - 1
        if object_index < 0 or object_index >= object_count:
            continue
        radius = radii[object_index]
        if not np.isfinite(radius) or radius <= 0.0:
            continue
        y = y_coords[pixel_index]
        x = x_coords[pixel_index]
        areas[object_index] += 1.0
        normalized_y = (y - centers[object_index, 0]) / radius
        normalized_x = (x - centers[object_index, 1]) / radius
        if _prepare_zernike_pixel_basis_numba(
            normalized_y,
            normalized_x,
            max_order,
            rho_powers,
            cos_by_m,
            sin_by_m,
        ):
            _accumulate_zernike_projection_numba(
                object_index,
                image[y, x],
                zernike_numbers,
                coefficients,
                exponents,
                term_counts,
                rho_powers,
                cos_by_m,
                sin_by_m,
                real_sums,
                imag_sums,
            )

    magnitudes = np.empty((object_count, zernike_count), dtype=np.float64)
    phases = np.empty((object_count, zernike_count), dtype=np.float64)
    for object_index in range(object_count):
        area = areas[object_index]
        for zernike_index in range(zernike_count):
            real_value = real_sums[object_index, zernike_index]
            imag_value = imag_sums[object_index, zernike_index]
            if area <= 0.0:
                magnitudes[object_index, zernike_index] = np.nan
                phases[object_index, zernike_index] = np.nan
            else:
                magnitudes[object_index, zernike_index] = (
                    np.sqrt(real_value * real_value + imag_value * imag_value) / area
                )
                phases[object_index, zernike_index] = np.arctan2(
                    real_value,
                    imag_value,
                )

    return magnitudes, phases
