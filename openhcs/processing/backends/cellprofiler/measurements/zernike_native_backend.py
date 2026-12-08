"""Native NumPy shape/intensity Zernike polynomial backend strategy."""

from __future__ import annotations

import math

import numpy as np

from openhcs.processing.backends.cellprofiler.measurements.zernike import (
    IntensityZernikeMoments,
    ShapeZernikeBackendStrategy,
    ShapeZernikeMoments,
    ZernikeIntensityDebugTrace,
    _zernike_indexes_array,
)
from openhcs.processing.backends.cellprofiler.shared._backend import NativeNumpyBackend
from openhcs.processing.backends.cellprofiler.shared.label_geometry import minimum_enclosing_circle_from_labels


class NativeNumpyShapeZernikeBackendStrategy(NativeNumpyBackend, ShapeZernikeBackendStrategy):
    """CellProfiler-source Zernike backend for parity-sensitive measurements."""

    is_default_backend = True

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
                dtype=np.float64,
            )
        if labels_array.size == 0 or int(labels_array.max(initial=0)) <= 0:
            return zernike_numbers, np.zeros(
                (measured_label_ids.size, len(zernike_numbers)),
                dtype=np.float64,
            )
        centers, radii = minimum_enclosing_circle_from_labels(
            labels_array,
            measured_label_ids,
        )
        values = _shape_zernike_moments_with_geometry(
            zernike_numbers_array,
            labels_array,
            measured_label_ids,
            centers,
            radii,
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
        """Execute CellProfiler 4.2.8.1 intensity-Zernike semantics exactly."""
        import scipy.ndimage

        image_array = np.asarray(image, dtype=np.float64)
        labels_array = np.asarray(labels, dtype=np.int32)
        measured_label_ids = np.asarray(measured_labels, dtype=np.int32)
        zernike_numbers_array = _zernike_indexes_array(int(max_order))
        zernike_numbers = tuple(
            (int(degree), int(repetition))
            for degree, repetition in zernike_numbers_array
        )
        result_shape = (measured_label_ids.size, len(zernike_numbers))
        if measured_label_ids.size == 0 or zernike_numbers_array.size == 0:
            empty = np.zeros(result_shape, dtype=np.float64)
            return zernike_numbers, empty, empty.copy()
        if labels_array.size == 0 or int(labels_array.max(initial=0)) <= 0:
            missing = np.full(result_shape, np.nan, dtype=np.float64)
            return zernike_numbers, missing, missing.copy()

        centers, radii = minimum_enclosing_circle_from_labels(
            labels_array,
            measured_label_ids,
        )
        y_coords, x_coords = np.nonzero(labels_array > 0)
        raw_label_values = labels_array[y_coords, x_coords]
        label_to_row = np.full(
            max(
                int(labels_array.max(initial=0)),
                int(measured_label_ids.max(initial=0)),
            )
            + 1,
            -1,
            dtype=np.int32,
        )
        label_to_row[measured_label_ids] = np.arange(
            measured_label_ids.size,
            dtype=np.int32,
        )
        measured_pixels = label_to_row[raw_label_values] >= 0
        y_coords = y_coords[measured_pixels]
        x_coords = x_coords[measured_pixels]
        raw_label_values = raw_label_values[measured_pixels]
        row_indices = label_to_row[raw_label_values]
        with np.errstate(divide="ignore", invalid="ignore"):
            normalized_yx = (
                np.column_stack((y_coords, x_coords)) - centers[row_indices]
            ) / radii[row_indices, np.newaxis]
        zernike_polynomials = _construct_cellprofiler_4281_zernike_polynomials(
            normalized_yx[:, 1],
            normalized_yx[:, 0],
            zernike_numbers_array,
        )

        selected = (y_coords < image_array.shape[0]) & (x_coords < image_array.shape[1])
        image_mask_array = np.asarray(image_mask, dtype=bool)
        selected[selected] = image_mask_array[
            y_coords[selected],
            x_coords[selected],
        ]
        y_coords = y_coords[selected]
        x_coords = x_coords[selected]
        raw_label_values = raw_label_values[selected]
        zernike_polynomials = zernike_polynomials[selected]
        if raw_label_values.size == 0:
            empty = np.zeros(result_shape, dtype=np.float64)
            return zernike_numbers, empty, empty.copy()

        pixel_values = image_array[y_coords, x_coords]
        areas = np.asarray(
            scipy.ndimage.sum(
                np.ones(raw_label_values.shape, dtype=int),
                labels=raw_label_values,
                index=measured_label_ids,
            ),
            dtype=np.float64,
        )
        magnitudes = np.empty(result_shape, dtype=np.float64)
        phases = np.empty(result_shape, dtype=np.float64)
        for zernike_index in range(len(zernike_numbers)):
            real = np.asarray(
                scipy.ndimage.sum(
                    pixel_values * zernike_polynomials[:, zernike_index].real,
                    labels=raw_label_values,
                    index=measured_label_ids,
                ),
                dtype=np.float64,
            )
            imaginary = np.asarray(
                scipy.ndimage.sum(
                    pixel_values * zernike_polynomials[:, zernike_index].imag,
                    labels=raw_label_values,
                    index=measured_label_ids,
                ),
                dtype=np.float64,
            )
            with np.errstate(divide="ignore", invalid="ignore"):
                magnitudes[:, zernike_index] = (
                    np.sqrt(real * real + imaginary * imaginary) / areas
                )
            phases[:, zernike_index] = np.arctan2(real, imaginary)

        ZernikeIntensityDebugTrace.from_intensity_measurement(
            backend_provider=self.backend_provider,
            image=image_array,
            labels=labels_array,
            max_order=max_order,
            object_ids=measured_label_ids,
            zernike_numbers=zernike_numbers,
            centers=centers,
            radii=radii,
            areas=areas,
            y_coords=y_coords,
            x_coords=x_coords,
            label_values=label_to_row[raw_label_values] + 1,
            pixel_values=pixel_values,
            magnitudes=magnitudes,
            phases=phases,
        ).write_if_enabled()
        return zernike_numbers, magnitudes, phases


def _construct_cellprofiler_4281_zernike_polynomials(
    x: np.ndarray,
    y: np.ndarray,
    zernike_indexes: np.ndarray,
) -> np.ndarray:
    """Preserve the NumPy complex-square semantics used by CP 4.2.8.1."""
    result = _construct_zernike_polynomials(
        x,
        y,
        zernike_indexes,
    )
    square_columns = np.flatnonzero(zernike_indexes[:, 1] == 2)
    if square_columns.size == 0:
        return result

    radial_coefficients = _construct_zernike_lookup_table(zernike_indexes)
    radius_squared = np.square(x)
    np.add(radius_squared, np.square(y), out=radius_squared)
    complex_square = np.empty(x.shape, dtype=complex)
    complex_square.real = y * y - x * x
    complex_square.imag = 2 * y * x
    radial = np.empty_like(x)
    for column in square_columns:
        degree, repetition = zernike_indexes[column]
        radial.fill(0)
        for coefficient_index in range((degree - repetition) // 2 + 1):
            radial *= radius_squared
            radial += radial_coefficients[column, coefficient_index]
        radial[radius_squared > 1] = 0
        np.multiply(radial, complex_square, out=result[:, column])
    return result


def _shape_zernike_moments_with_geometry(
    zernike_numbers: np.ndarray,
    labels: np.ndarray,
    indexes: np.ndarray,
    centers: np.ndarray,
    radii: np.ndarray,
) -> np.ndarray:
    """Score shape Zernikes with CP-compatible geometry and CP's scorer."""
    order = np.argsort(indexes)
    sorted_indexes = indexes[order]
    insertion_points = np.searchsorted(sorted_indexes, labels)
    in_range = insertion_points < sorted_indexes.size
    mask = np.zeros(labels.shape, dtype=bool)
    mask[in_range] = sorted_indexes[insertion_points[in_range]] == labels[in_range]

    y, x = np.asarray(
        np.mgrid[
            0 : labels.shape[0] - 1 : complex(0, labels.shape[0]),
            0 : labels.shape[1] - 1 : complex(0, labels.shape[1]),
        ],
        dtype=float,
    )
    x_masked = x[mask]
    y_masked = y[mask]
    label_masked = labels[mask]
    row_indexes = order[np.searchsorted(sorted_indexes, label_masked)]
    y_masked -= centers[row_indexes, 0]
    y_masked /= radii[row_indexes]
    x_masked -= centers[row_indexes, 1]
    x_masked /= radii[row_indexes]

    normalized_x = np.zeros_like(x)
    normalized_y = np.zeros_like(y)
    normalized_x[mask] = x_masked
    normalized_y[mask] = y_masked
    zernike_functions = _construct_zernike_polynomials(
        normalized_x,
        normalized_y,
        zernike_numbers,
        mask,
    )
    return np.asarray(
        _score_zernike(
            zernike_functions,
            radii,
            labels,
            indexes,
        ),
        dtype=np.float64,
    )


def _construct_zernike_lookup_table(zernike_indexes: np.ndarray) -> np.ndarray:
    indexes = np.asarray(zernike_indexes, dtype=np.int32).reshape(-1, 2)
    if indexes.size == 0:
        return np.zeros((0, 0), dtype=np.float64)
    width = int(np.max(indexes[:, 0])) // 2 + 1
    result = np.zeros((len(indexes), width), dtype=np.float64)
    for row, (degree_value, repetition_value) in enumerate(indexes):
        degree = int(degree_value)
        repetition = abs(int(repetition_value))
        for coefficient_index in range((degree - repetition) // 2 + 1):
            result[row, coefficient_index] = (
                (-1.0 if coefficient_index % 2 else 1.0)
                * float(math.factorial(degree - coefficient_index))
                / (
                    float(math.factorial(coefficient_index))
                    * float(
                        math.factorial((degree + repetition) // 2 - coefficient_index)
                    )
                    * float(
                        math.factorial((degree - repetition) // 2 - coefficient_index)
                    )
                )
            )
    return result


def _construct_zernike_polynomials(
    x: np.ndarray,
    y: np.ndarray,
    zernike_indexes: np.ndarray,
    mask: np.ndarray | None = None,
    weight: np.ndarray | None = None,
) -> np.ndarray:
    x_array = np.asarray(x)
    y_array = np.asarray(y)
    if x_array.shape != y_array.shape:
        raise ValueError("Zernike coordinate arrays must have matching shapes.")
    mask_array = None if mask is None else np.asarray(mask, dtype=bool)
    if mask_array is not None and mask_array.shape != x_array.shape:
        raise ValueError("Zernike mask must match the coordinate shape.")
    weight_array = None if weight is None else np.asarray(weight)
    if weight_array is not None and weight_array.shape != x_array.shape:
        raise ValueError("Zernike weight must match the coordinate shape.")

    active_x = x_array if mask_array is None else x_array[mask_array]
    active_y = y_array if mask_array is None else y_array[mask_array]
    active_weight = (
        weight_array
        if mask_array is None or weight_array is None
        else weight_array[mask_array]
    )
    indexes = np.asarray(zernike_indexes, dtype=np.int32).reshape(-1, 2)
    output_shape = active_x.shape + (len(indexes),)
    active_result = np.zeros(output_shape, dtype=np.complex128)
    if indexes.size:
        radius_squared = np.square(active_x)
        np.add(radius_squared, np.square(active_y), out=radius_squared)
        coordinate = np.empty(active_x.shape, dtype=np.complex128)
        coordinate.real = active_y
        coordinate.imag = active_x
        coefficients = _construct_zernike_lookup_table(indexes)
        powers: dict[int, np.ndarray | complex] = {0: 1.0 + 0.0j, 1: coordinate}
        for column, (degree_value, repetition_value) in enumerate(indexes):
            degree = int(degree_value)
            repetition = int(repetition_value)
            radial = np.zeros(active_x.shape, dtype=np.result_type(active_x, float))
            for coefficient_index in range((degree - repetition) // 2 + 1):
                radial *= radius_squared
                radial += coefficients[column, coefficient_index]
            radial[radius_squared > 1] = 0
            if active_weight is not None:
                radial *= active_weight.astype(radial.dtype, copy=False)
            if repetition not in powers:
                powers[repetition] = coordinate**repetition
            active_result[..., column] = radial * powers[repetition]

    if mask_array is None:
        return active_result
    result = np.zeros(x_array.shape + (len(indexes),), dtype=np.complex128)
    result[mask_array] = active_result
    return result


def _score_zernike(
    zernike_functions: np.ndarray,
    radii: np.ndarray,
    labels: np.ndarray,
    indexes: np.ndarray | None = None,
) -> np.ndarray:
    import scipy.ndimage

    label_array = np.asarray(labels)
    if indexes is None:
        indexes = np.arange(1, int(label_array.max(initial=0)) + 1, dtype=np.int32)
    index_array = np.asarray(indexes, dtype=np.int32)
    areas = np.pi * np.square(np.asarray(radii, dtype=np.float64))
    result = np.zeros((len(index_array), zernike_functions.shape[-1]), dtype=np.float64)
    for column in range(zernike_functions.shape[-1]):
        values = zernike_functions[..., column]
        real = np.atleast_1d(
            scipy.ndimage.sum(values.real, label_array, index_array)
        ).astype(float, copy=False)
        imaginary = np.atleast_1d(
            scipy.ndimage.sum(values.imag, label_array, index_array)
        ).astype(float, copy=False)
        np.square(real, out=real)
        np.square(imaginary, out=imaginary)
        magnitude = real + imaginary
        np.sqrt(magnitude, out=magnitude)
        magnitude /= areas
        result[:, column] = magnitude
    return result
