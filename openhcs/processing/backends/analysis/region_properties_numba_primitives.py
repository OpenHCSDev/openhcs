from __future__ import annotations

import numpy as np
from arraypipe.util.numba_runtime import NUMBA_RUNTIME, njit

from openhcs.processing.backends.numpy_runtime import numpy_avx512_skx_svml_symbol_available

_NUMPY_124_SVML_POW_AVAILABLE = (
    NUMBA_RUNTIME.is_available
    and numpy_avx512_skx_svml_symbol_available("__svml_pow8")
)


@njit(cache=True, inline="always")
def _native_power_two(value: float) -> float:
    """Return the portable one-operation square used without NumPy SVML."""
    return value * value


if _NUMPY_124_SVML_POW_AVAILABLE:
    _intrinsic, _numba_types, _llvmlite_ir = NUMBA_RUNTIME.intrinsic_types_ir()

    @_intrinsic
    def _numpy_124_svml_power_two_intrinsic(typing_context, value):
        """Emit the NumPy 1.24 AVX-512 power operation used by CP 4.2.8.1."""

        del typing_context, value
        signature = _numba_types.float64(_numba_types.float64)

        def codegen(context, builder, resolved_signature, arguments):
            del context, resolved_signature
            double_type = _llvmlite_ir.DoubleType()
            vector_type = _llvmlite_ir.VectorType(double_type, 8)
            function_type = _llvmlite_ir.FunctionType(
                vector_type,
                (vector_type, vector_type),
            )
            if "__svml_pow8" in builder.module.globals:
                power_function = builder.module.globals["__svml_pow8"]
            else:
                power_function = _llvmlite_ir.Function(
                    builder.module,
                    function_type,
                    name="__svml_pow8",
                )
            base_vector = _llvmlite_ir.Constant(
                vector_type,
                (_llvmlite_ir.Constant(double_type, 1.0),) * 8,
            )
            exponent_vector = _llvmlite_ir.Constant(
                vector_type,
                (_llvmlite_ir.Constant(double_type, 2.0),) * 8,
            )
            lane_zero = _llvmlite_ir.Constant(_llvmlite_ir.IntType(32), 0)
            base_vector = builder.insert_element(
                base_vector,
                arguments[0],
                lane_zero,
            )
            result = builder.call(
                power_function,
                (base_vector, exponent_vector),
            )
            return builder.extract_element(result, lane_zero)

        return signature, codegen

    @njit(cache=True, inline="always")
    def _numpy_124_svml_power_two(value: float) -> float:
        """Return the NumPy 1.24 AVX-512 power operation."""
        return _numpy_124_svml_power_two_intrinsic(value)

    _numpy_124_power_two = _numpy_124_svml_power_two
else:
    _numpy_124_svml_power_two = None
    _numpy_124_power_two = _native_power_two


@njit(cache=True)
def _label_border_pixels_4(labels: np.ndarray) -> np.ndarray:
    """Return a padded label-aware map of 4-neighborhood border pixels."""
    height, width = labels.shape
    border_labels = np.zeros((height + 2, width + 2), dtype=np.int32)
    for row in range(height):
        for col in range(width):
            label_id = int(labels[row, col])
            if label_id <= 0:
                continue
            on_row_edge = row == 0 or row + 1 == height
            on_col_edge = col == 0 or col + 1 == width
            if on_row_edge or on_col_edge:
                border_labels[row + 1, col + 1] = label_id
                continue
            row_neighbor_differs = (
                int(labels[row - 1, col]) != label_id
                or int(labels[row + 1, col]) != label_id
            )
            col_neighbor_differs = (
                int(labels[row, col - 1]) != label_id
                or int(labels[row, col + 1]) != label_id
            )
            if row_neighbor_differs or col_neighbor_differs:
                border_labels[row + 1, col + 1] = label_id
    return border_labels


@njit(cache=True)
def _label_perimeter_from_border_pixels_2d(
    border_labels: np.ndarray,
    label_id: int,
    min_y: int,
    min_x: int,
    max_y: int,
    max_x: int,
) -> float:
    """Return skimage-compatible 4-neighborhood Crookes perimeter."""
    total = 0.0
    for row in range(min_y, max_y):
        for col in range(min_x, max_x):
            config = 0
            if int(border_labels[row, col]) == int(label_id):
                config += 10
            if int(border_labels[row, col + 1]) == int(label_id):
                config += 2
            if int(border_labels[row, col + 2]) == int(label_id):
                config += 10
            if int(border_labels[row + 1, col]) == int(label_id):
                config += 2
            if int(border_labels[row + 1, col + 1]) == int(label_id):
                config += 1
            if int(border_labels[row + 1, col + 2]) == int(label_id):
                config += 2
            if int(border_labels[row + 2, col]) == int(label_id):
                config += 10
            if int(border_labels[row + 2, col + 1]) == int(label_id):
                config += 2
            if int(border_labels[row + 2, col + 2]) == int(label_id):
                config += 10
            total += _perimeter_weight_for_config_numba(config)
    return total


@njit(cache=True)
def _label_euler_number_2d(
    labels: np.ndarray,
    label_id: int,
    min_y: int,
    min_x: int,
    max_y: int,
    max_x: int,
) -> int:
    """Return skimage-compatible 2-D Euler number for one label crop."""
    coefs = np.array(
        (0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0, 0, 0, -1, 0),
        dtype=np.int64,
    )
    total = 0
    for row in range(min_y - 1, max_y + 1):
        for col in range(min_x - 1, max_x + 1):
            config = 0
            if _label_pixel_at(labels, label_id, row, col):
                config += 1
            if _label_pixel_at(labels, label_id, row, col + 1):
                config += 4
            if _label_pixel_at(labels, label_id, row + 1, col):
                config += 2
            if _label_pixel_at(labels, label_id, row + 1, col + 1):
                config += 8
            total += coefs[config]
    return int(total)


@njit(cache=True)
def _label_second_central_moments_2d(
    labels: np.ndarray,
    label_id: int,
    min_y: int,
    min_x: int,
    max_y: int,
    max_x: int,
    m00: float,
) -> tuple[float, float, float]:
    """Return CP 4.2.8.1 local-crop second moments for a dense label."""
    local_height = max_y - min_y
    local_width = max_x - min_x

    sum_y = 0.0
    sum_x = 0.0
    for row in range(min_y, max_y):
        for col in range(min_x, max_x):
            if int(labels[row, col]) == int(label_id):
                sum_y += float(row - min_y)
                sum_x += float(col - min_x)
    centroid_y = sum_y / m00
    centroid_x = sum_x / m00

    powers_y = np.empty((local_height, 3), dtype=np.float64)
    for row in range(local_height):
        delta_y = float(row) - centroid_y
        powers_y[row, 0] = 1.0
        powers_y[row, 1] = delta_y
        powers_y[row, 2] = _numpy_124_power_two(delta_y)

    local_image = np.zeros((local_height, local_width), dtype=np.float64)
    for col in range(local_width):
        for row in range(local_height):
            if int(labels[min_y + row, min_x + col]) == int(label_id):
                local_image[row, col] = 1.0

    powers_x = np.empty((local_width, 3), dtype=np.float64)
    for col in range(local_width):
        delta_x = float(col) - centroid_x
        powers_x[col, 0] = 1.0
        powers_x[col, 1] = delta_x
        powers_x[col, 2] = _numpy_124_power_two(delta_x)

    reduced_y = np.dot(local_image.T, powers_y)
    moments = np.dot(reduced_y.T, powers_x)
    return moments[2, 0], moments[0, 2], moments[1, 1]


@njit(cache=True)
def _orientation_from_second_central_moments_2d(
    mu20: float,
    mu02: float,
    mu11: float,
    m00: float,
) -> float:
    diagonal_sum = mu20 + mu02
    orientation_a = (diagonal_sum - mu20) / m00
    orientation_b = -mu11 / m00
    orientation_c = (diagonal_sum - mu02) / m00
    if orientation_a - orientation_c == 0.0:
        return -0.25 * np.pi if orientation_b < 0.0 else 0.25 * np.pi
    return 0.5 * np.arctan2(
        -2.0 * orientation_b,
        orientation_c - orientation_a,
    )


@njit(cache=True)
def _label_pixel_at(
    labels: np.ndarray,
    label_id: int,
    row: int,
    col: int,
) -> bool:
    return (
        row >= 0
        and col >= 0
        and row < labels.shape[0]
        and col < labels.shape[1]
        and int(labels[row, col]) == int(label_id)
    )


@njit(cache=True)
def _binary_area_perimeter_2d_numba(mask: np.ndarray) -> tuple[float, float]:
    height, width = mask.shape
    area = 0.0
    min_y = height
    min_x = width
    max_y = 0
    max_x = 0
    for row in range(height):
        for col in range(width):
            if not mask[row, col]:
                continue
            area += 1.0
            if row < min_y:
                min_y = row
            if col < min_x:
                min_x = col
            if row + 1 > max_y:
                max_y = row + 1
            if col + 1 > max_x:
                max_x = col + 1
    if area == 0.0:
        return 0.0, 0.0

    configs = np.zeros((max_y - min_y, max_x - min_x), dtype=np.uint8)
    config_height, config_width = configs.shape
    for row in range(min_y, max_y):
        local_row = row - min_y
        for col in range(min_x, max_x):
            if not _binary_border_pixel_4(mask, row, col):
                continue
            local_col = col - min_x
            if local_row + 1 < config_height:
                if local_col + 1 < config_width:
                    configs[local_row + 1, local_col + 1] += 10
                configs[local_row + 1, local_col] += 2
                if local_col > 0:
                    configs[local_row + 1, local_col - 1] += 10
            if local_col + 1 < config_width:
                configs[local_row, local_col + 1] += 2
            configs[local_row, local_col] += 1
            if local_col > 0:
                configs[local_row, local_col - 1] += 2
            if local_row > 0:
                if local_col + 1 < config_width:
                    configs[local_row - 1, local_col + 1] += 10
                configs[local_row - 1, local_col] += 2
                if local_col > 0:
                    configs[local_row - 1, local_col - 1] += 10

    perimeter = 0.0
    for row in range(config_height):
        for col in range(config_width):
            perimeter += _perimeter_weight_for_config_numba(int(configs[row, col]))
    return area, perimeter


@njit(cache=True)
def _perimeter_weight_for_config_numba(config: int) -> float:
    if (
        config == 5
        or config == 7
        or config == 15
        or config == 17
        or config == 25
        or config == 27
    ):
        return 1.0
    if config == 21 or config == 33:
        return np.sqrt(2.0)
    if config == 13 or config == 23:
        return (1.0 + np.sqrt(2.0)) / 2.0
    return 0.0


@njit(cache=True)
def _binary_border_pixel_4(mask: np.ndarray, row: int, col: int) -> bool:
    if not _binary_pixel_at(mask, row, col):
        return False
    return not (
        _binary_pixel_at(mask, row - 1, col)
        and _binary_pixel_at(mask, row + 1, col)
        and _binary_pixel_at(mask, row, col - 1)
        and _binary_pixel_at(mask, row, col + 1)
    )


@njit(cache=True)
def _binary_pixel_at(mask: np.ndarray, row: int, col: int) -> bool:
    return (
        row >= 0
        and col >= 0
        and row < mask.shape[0]
        and col < mask.shape[1]
        and bool(mask[row, col])
    )
