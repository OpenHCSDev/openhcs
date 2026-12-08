"""Native label-geometry kernels shared by CellProfiler-compatible backends."""

from __future__ import annotations

import math
from dataclasses import dataclass

import numpy as np

from openhcs.processing.backends.numpy_runtime import (
    numpy_avx512_skx_svml_symbol_available,
)
from openhcs.utils.numba_runtime import NUMBA_RUNTIME, njit

_NUMPY_124_SVML_ACOS_AVAILABLE = (
    NUMBA_RUNTIME.is_available
    and numpy_avx512_skx_svml_symbol_available("__svml_acos8")
)


if _NUMPY_124_SVML_ACOS_AVAILABLE:
    _intrinsic, _numba_types, _llvmlite_ir = NUMBA_RUNTIME.intrinsic_types_ir()

    @_intrinsic
    def _numpy_124_scalar_arccos(typing_context, value):
        """Emit the standard SVML arccos operation used by NumPy 1.24."""

        del typing_context, value
        signature = _numba_types.float64(_numba_types.float64)

        def codegen(context, builder, resolved_signature, arguments):
            del context, resolved_signature
            double_type = _llvmlite_ir.DoubleType()
            vector_type = _llvmlite_ir.VectorType(double_type, 8)
            function_type = _llvmlite_ir.FunctionType(vector_type, (vector_type,))
            if "__svml_acos8" in builder.module.globals:
                arccos_function = builder.module.globals["__svml_acos8"]
            else:
                arccos_function = _llvmlite_ir.Function(
                    builder.module,
                    function_type,
                    name="__svml_acos8",
                )
            input_vector = _llvmlite_ir.Constant(
                vector_type,
                (_llvmlite_ir.Constant(double_type, 0.0),) * 8,
            )
            lane_zero = _llvmlite_ir.Constant(_llvmlite_ir.IntType(32), 0)
            input_vector = builder.insert_element(
                input_vector,
                arguments[0],
                lane_zero,
            )
            result = builder.call(arccos_function, (input_vector,))
            return builder.extract_element(result, lane_zero)

        return signature, codegen

    # Defined only where it can run: a kernel that exists is one preparation compiles.
    @njit(cache=True)
    def _numpy_124_svml_arccos(values: np.ndarray) -> np.ndarray:
        """Return NumPy 1.24 standard-SVML arccos values for a flat array."""
        result = np.empty(values.size, dtype=np.float64)
        for index in range(values.size):
            result[index] = _numpy_124_scalar_arccos(values[index])
        return result


_DEKKER_SPLITTER = 134217729.0  # 2**27 + 1
_HALF_PI_PARTS = (1.5707963267948966, 6.123233995736766e-17, -1.4973849048591698e-33)
_ARCSINE_SERIES_TERMS = 24
_SINE_COSINE_SERIES_TERMS = 15
_ARCCOS_NEWTON_STEP_LIMIT = 8


@njit(cache=True, inline="always")
def _exact_sum(left: float, right: float) -> tuple[float, float]:
    """Return the rounded sum and its exact rounding error."""
    total = left + right
    right_part = total - left
    return total, (left - (total - right_part)) + (right - right_part)


@njit(cache=True, inline="always")
def _exact_product(left: float, right: float) -> tuple[float, float]:
    """Return the rounded product and its exact rounding error, without fused multiply-add."""
    product = left * right
    scaled = _DEKKER_SPLITTER * left
    left_high = scaled - (scaled - left)
    left_low = left - left_high
    scaled = _DEKKER_SPLITTER * right
    right_high = scaled - (scaled - right)
    right_low = right - right_high
    error = (
        (left_high * right_high - product) + left_high * right_low + left_low * right_high
    ) + left_low * right_low
    return product, error


@njit(cache=True, inline="always")
def _pair_sum(
    left_high: float, left_low: float, right_high: float, right_low: float
) -> tuple[float, float]:
    """Add two (high, low) double pairs."""
    total, error = _exact_sum(left_high, right_high)
    return _exact_sum(total, error + (left_low + right_low))


@njit(cache=True, inline="always")
def _pair_product(
    left_high: float, left_low: float, right_high: float, right_low: float
) -> tuple[float, float]:
    """Multiply two (high, low) double pairs."""
    product, error = _exact_product(left_high, right_high)
    return _exact_sum(product, error + (left_high * right_low + left_low * right_high))


@njit(cache=True, inline="always")
def _pair_quotient(
    left_high: float, left_low: float, right_high: float, right_low: float
) -> tuple[float, float]:
    """Divide two (high, low) double pairs."""
    first = left_high / right_high
    product_high, product_low = _pair_product(right_high, right_low, first, 0.0)
    rest_high, rest_low = _pair_sum(left_high, left_low, -product_high, -product_low)
    second = rest_high / right_high
    product_high, product_low = _pair_product(right_high, right_low, second, 0.0)
    rest_high, rest_low = _pair_sum(rest_high, rest_low, -product_high, -product_low)
    third = rest_high / right_high
    quotient_high, quotient_low = _exact_sum(first, second)
    return _pair_sum(quotient_high, quotient_low, third, 0.0)


@njit(cache=True)
def _sine_cosine_pairs(angle: float) -> tuple[float, float, float, float]:
    """Return sin and cos of an angle in [0, pi], each as a (high, low) double pair."""
    quarter_turns = 0
    if angle >= 2.356194490192345:
        quarter_turns = 2
    elif angle >= 0.7853981633974483:
        quarter_turns = 1
    reduced_high, reduced_low = _exact_sum(angle, -quarter_turns * _HALF_PI_PARTS[0])
    reduced_high, reduced_low = _pair_sum(
        reduced_high,
        reduced_low,
        -quarter_turns * _HALF_PI_PARTS[1],
        -quarter_turns * _HALF_PI_PARTS[2],
    )
    square_high, square_low = _pair_product(
        reduced_high, reduced_low, reduced_high, reduced_low
    )
    sine_high, sine_low = reduced_high, reduced_low
    sine_term_high, sine_term_low = reduced_high, reduced_low
    cosine_high, cosine_low = 1.0, 0.0
    cosine_term_high, cosine_term_low = 1.0, 0.0
    for term in range(1, _SINE_COSINE_SERIES_TERMS + 1):
        cosine_term_high, cosine_term_low = _pair_product(
            cosine_term_high, cosine_term_low, square_high, square_low
        )
        cosine_term_high, cosine_term_low = _pair_quotient(
            cosine_term_high, cosine_term_low, -float((2 * term - 1) * (2 * term)), 0.0
        )
        cosine_high, cosine_low = _pair_sum(
            cosine_high, cosine_low, cosine_term_high, cosine_term_low
        )
        sine_term_high, sine_term_low = _pair_product(
            sine_term_high, sine_term_low, square_high, square_low
        )
        sine_term_high, sine_term_low = _pair_quotient(
            sine_term_high, sine_term_low, -float((2 * term) * (2 * term + 1)), 0.0
        )
        sine_high, sine_low = _pair_sum(sine_high, sine_low, sine_term_high, sine_term_low)
    if quarter_turns == 0:
        return sine_high, sine_low, cosine_high, cosine_low
    if quarter_turns == 1:
        return cosine_high, cosine_low, -sine_high, -sine_low
    return -sine_high, -sine_low, -cosine_high, -cosine_low


@njit(cache=True)
def _arcsine_series(value: float) -> float:
    """Return a plain-double arcsine estimate for |value| <= sqrt(1/2)."""
    square = value * value
    term = value
    total = value
    for index in range(_ARCSINE_SERIES_TERMS):
        odd = 2.0 * index + 1.0
        term = term * square * (odd * odd) / ((odd + 1.0) * (odd + 2.0))
        total += term
    return total


@njit(cache=True)
def _platform_independent_arccos(value: float) -> float:
    """Return arccos rounded to nearest using only IEEE add, multiply, divide and sqrt.

    Every platform computes the same bits, because no math-library function and
    no fused multiply-add takes part: a series estimate is refined by Newton
    steps on ``cos(angle) - value`` in double-pair arithmetic until the rounded
    angle stops changing.
    """
    if value != value or value > 1.0 or value < -1.0:
        return np.nan
    if value == 1.0:
        return 0.0
    if value == -1.0:
        return 2.0 * _HALF_PI_PARTS[0]
    if value > 0.5:
        angle = 2.0 * _arcsine_series(np.sqrt((1.0 - value) / 2.0))
    elif value < -0.5:
        angle = 2.0 * _HALF_PI_PARTS[0] - 2.0 * _arcsine_series(
            np.sqrt((1.0 + value) / 2.0)
        )
    else:
        angle = _HALF_PI_PARTS[0] - _arcsine_series(value)
    for _step in range(_ARCCOS_NEWTON_STEP_LIMIT):
        sine_high, sine_low, cosine_high, cosine_low = _sine_cosine_pairs(angle)
        excess_high, excess_low = _pair_sum(cosine_high, cosine_low, -value, 0.0)
        step_high, step_low = _pair_quotient(excess_high, excess_low, sine_high, sine_low)
        refined, remainder = _exact_sum(angle, step_high)
        refined, remainder = _exact_sum(refined, remainder + step_low)
        if refined == angle:
            break
        angle = refined
    return angle


@njit(cache=True)
def _numpy_124_portable_arccos(values: np.ndarray) -> np.ndarray:
    """Return arccos values that are the same bits on every platform."""
    result = np.empty(values.size, dtype=np.float64)
    for index in range(values.size):
        result[index] = _platform_independent_arccos(values[index])
    return result


def _numpy_124_arccos(values: np.ndarray) -> np.ndarray:
    """Return the NumPy 1.24 angle primitive available on this architecture."""
    value_array = np.asarray(values, dtype=np.float64)
    if _NUMPY_124_SVML_ACOS_AVAILABLE:
        return _numpy_124_svml_arccos(value_array)
    return _numpy_124_portable_arccos(value_array)


def prepare_arccos_kernels() -> None:
    """Compile the arccos kernel this CPU uses, and the portable one.

    A process started with AVX-512 disabled shares the Numba cache and uses the
    portable kernel, so it is compiled on every machine.
    """
    values = np.zeros(1, dtype=np.float64)
    _numpy_124_arccos(values)
    _numpy_124_portable_arccos(values)


def feret_diameters_from_labels(
    labels: np.ndarray,
    label_ids: np.ndarray,
) -> tuple[np.ndarray, np.ndarray]:
    """Return CP-compatible minimum and maximum Feret diameters."""
    label_array = np.asarray(labels, dtype=np.int32)
    if label_array.ndim != 2:
        raise ValueError(
            f"Feret diameters require 2-D labels, got {label_array.ndim}D."
        )
    return _feret_diameters_from_labels_numba(
        np.ascontiguousarray(label_array),
        np.asarray(label_ids, dtype=np.int32),
    )


def minimum_enclosing_circle_from_labels(
    labels: np.ndarray,
    label_ids: np.ndarray,
) -> tuple[np.ndarray, np.ndarray]:
    """Return circles using CellProfiler 4.2.8.1 vertex ordering."""
    import scipy.ndimage

    label_array = np.asarray(labels, dtype=np.int32)
    if label_array.ndim != 2:
        raise ValueError(
            "Minimum enclosing circle requires 2-D labels, got " f"{label_array.ndim}D."
        )
    requested_indexes = np.asarray(label_ids, dtype=np.int32)
    indexes = np.arange(1, requested_indexes.size + 1, dtype=np.int32)
    if indexes.size == 0:
        return np.zeros((0, 2), dtype=float), np.zeros(0, dtype=float)

    label_hull = CellProfilerLabelHull.from_requested_positions(
        label_array, requested_indexes
    )
    hull, point_count = label_hull.vertices()
    centers = np.zeros((indexes.size, 2), dtype=float)
    radii = np.zeros(indexes.size, dtype=float)
    point_index = np.zeros(indexes.size, dtype=int)
    point_index[1:] = np.cumsum(point_count[:-1])

    centers[point_count == 0] = np.nan
    if np.all(point_count == 0):
        return centers, radii
    singletons = point_count == 1
    centers[singletons] = hull[point_index[singletons], 1:]
    pairs = point_count == 2
    centers[pairs] = (
        hull[point_index[pairs], 1:] + hull[point_index[pairs] + 1, 1:]
    ) / 2
    distance = centers[pairs] - hull[point_index[pairs], 1:]
    radii[pairs] = np.sqrt(distance[:, 0] ** 2 + distance[:, 1] ** 2)

    active = point_count > 2
    s0_idx = point_index.copy()
    s1_idx = s0_idx + 1
    anti_indexes = np.zeros(int(np.max(indexes)) + 1, dtype=int)
    anti_indexes[indexes] = np.arange(indexes.size)
    anti_indexes_per_point = anti_indexes[hull[:, 0]]
    within_label_indexes = (
        np.arange(hull.shape[0]) - point_index[anti_indexes_per_point]
    )

    while np.any(active):
        labels_to_consider = indexes[active]
        anti_indexes_to_consider = np.zeros(
            int(np.max(labels_to_consider)) + 1,
            dtype=int,
        )
        anti_indexes_to_consider[labels_to_consider] = np.arange(
            labels_to_consider.size
        )
        active_vertices = active[anti_indexes_per_point] & (within_label_indexes >= 2)
        vertices = hull[active_vertices, 1:]
        vertex_labels = hull[active_vertices, 0]
        vertex_indexes = np.flatnonzero(active_vertices).astype(np.int32)
        considered_vertex_indexes = anti_indexes_to_consider[vertex_labels]
        s0 = hull[s0_idx[active], 1:][considered_vertex_indexes]
        s1 = hull[s1_idx[active], 1:][considered_vertex_indexes]

        s01 = (s0 - s1).astype(float)
        vs0 = (vertices - s0).astype(float)
        vs1 = (vertices - s1).astype(float)
        angle_vs1s0 = np.abs(
            _numpy_124_arccos(
                np.sum(s01 * vs1, axis=1)
                / np.sqrt(np.sum(s01**2, axis=1) * np.sum(vs1**2, axis=1))
            )
        )
        angle_vs0s1 = np.abs(
            _numpy_124_arccos(
                np.sum(-s01 * vs0, axis=1)
                / np.sqrt(np.sum(s01**2, axis=1) * np.sum(vs0**2, axis=1))
            )
        )
        angle_s0vs1 = np.pi - angle_vs1s0 - angle_vs0s1
        if np.any(angle_s0vs1 < 0):
            raise RuntimeError("Minimum enclosing circle produced a negative angle.")

        min_angle = np.asarray(
            scipy.ndimage.minimum(
                angle_s0vs1,
                vertex_labels,
                labels_to_consider,
            )
        ).reshape(-1)
        min_position = _grouped_minimum_positions(
            angle_s0vs1,
            vertex_labels,
            indexes,
        )
        vertex_counts = np.asarray(
            scipy.ndimage.sum(
                active_vertices,
                hull[:, 0],
                labels_to_consider,
            )
        ).reshape(-1)

        case_1 = (min_angle >= np.pi / 2) | (vertex_counts == 0)
        if np.any(case_1):
            finished = np.zeros(indexes.size, dtype=bool)
            finished[anti_indexes[labels_to_consider[case_1]]] = True
            finished_s0 = hull[s0_idx[finished], 1:].astype(float)
            finished_s1 = hull[s1_idx[finished], 1:].astype(float)
            centers[finished] = (finished_s0 + finished_s1) / 2
            radii[finished] = (
                np.sqrt(np.sum((finished_s0 - finished_s1) ** 2, axis=1)) / 2
            )
            active[finished] = False

        case_2 = active.copy()
        case_2[angle_vs1s0[min_position] > np.pi / 2] = False
        case_2[angle_vs0s1[min_position] > np.pi / 2] = False
        case_2[angle_s0vs1[min_position] > np.pi / 2] = False
        if np.any(case_2):
            case_s0 = hull[s0_idx[case_2], 1:].astype(float)
            case_s1 = hull[s1_idx[case_2], 1:].astype(float)
            case_vertex = vertices[min_position[case_2]].astype(float)
            y_axis, x_axis = 0, 1
            denominator = 2 * (
                case_s0[:, x_axis] * (case_s1[:, y_axis] - case_vertex[:, y_axis])
                + case_s1[:, x_axis] * (case_vertex[:, y_axis] - case_s0[:, y_axis])
                + case_vertex[:, x_axis] * (case_s0[:, y_axis] - case_s1[:, y_axis])
            )
            centers[case_2, x_axis] = (
                np.sum(case_s0**2, axis=1)
                * (case_s1[:, y_axis] - case_vertex[:, y_axis])
                + np.sum(case_s1**2, axis=1)
                * (case_vertex[:, y_axis] - case_s0[:, y_axis])
                + np.sum(case_vertex**2, axis=1)
                * (case_s0[:, y_axis] - case_s1[:, y_axis])
            ) / denominator
            centers[case_2, y_axis] = (
                np.sum(case_s0**2, axis=1)
                * (case_vertex[:, x_axis] - case_s1[:, x_axis])
                + np.sum(case_s1**2, axis=1)
                * (case_s0[:, x_axis] - case_vertex[:, x_axis])
                + np.sum(case_vertex**2, axis=1)
                * (case_s1[:, x_axis] - case_s0[:, x_axis])
            ) / denominator
            radii[case_2] = np.sqrt(np.sum((case_s0 - centers[case_2]) ** 2, axis=1))
            active[case_2] = False

        if np.any(active):
            labels_to_consider = indexes[active]
            indexes_to_consider = anti_indexes[labels_to_consider]
            obtuse_vertex_indexes = vertex_indexes[min_position[active]]
            angle_vs0s1_to_consider = angle_vs0s1[min_position[active]]
            s0_is_obtuse = angle_vs0s1_to_consider > np.pi / 2
            if np.any(s0_is_obtuse):
                selected_vertices = obtuse_vertex_indexes[s0_is_obtuse]
                selected_s0 = s0_idx[indexes_to_consider[s0_is_obtuse]]
                within_label_indexes[selected_s0] = within_label_indexes[
                    selected_vertices
                ]
                s0_idx[indexes_to_consider[s0_is_obtuse]] = selected_vertices
                within_label_indexes[selected_vertices] = 0
            s1_is_obtuse = ~s0_is_obtuse
            if np.any(s1_is_obtuse):
                selected_vertices = obtuse_vertex_indexes[s1_is_obtuse]
                selected_s1 = s1_idx[indexes_to_consider[s1_is_obtuse]]
                within_label_indexes[selected_s1] = within_label_indexes[
                    selected_vertices
                ]
                s1_idx[indexes_to_consider[s1_is_obtuse]] = selected_vertices
                within_label_indexes[selected_vertices] = 1
    return centers, radii


@dataclass(frozen=True, slots=True)
class CellProfilerLabelHull:
    """Grouped outline geometry with CellProfiler's exact envelope ordering."""

    label_ids: np.ndarray
    point_offsets: np.ndarray
    point_rows: np.ndarray
    point_columns: np.ndarray

    @classmethod
    def from_labels(
        cls, labels: np.ndarray, label_ids: np.ndarray
    ) -> CellProfilerLabelHull:
        """Group outline pixels in the caller's original label-ID domain."""
        indexes = np.asarray(label_ids, dtype=np.int32)
        _counts, offsets, rows, columns = _outline_points_by_label_numba(
            np.ascontiguousarray(labels, dtype=np.int32), indexes
        )
        return cls(indexes, offsets, rows, columns)

    @classmethod
    def from_requested_positions(
        cls, labels: np.ndarray, requested_indexes: np.ndarray
    ) -> CellProfilerLabelHull:
        """Project outlines onto CP's requested row ordinals without a new frame."""
        requested = np.asarray(requested_indexes, dtype=np.int32)
        positive_positions = np.flatnonzero(requested > 0)
        sorted_positions = positive_positions[np.argsort(requested[positive_positions])]
        _counts, offsets, rows, columns = _outline_points_at_positions_numba(
            np.ascontiguousarray(labels, dtype=np.int32),
            requested[sorted_positions],
            sorted_positions,
            requested.size,
        )
        indexes = np.arange(1, requested.size + 1, dtype=np.int32)
        return cls(indexes, offsets, rows, columns)

    def vertices(self) -> tuple[np.ndarray, np.ndarray]:
        """Return exact ordered vertex rows and per-label counts."""
        return _cellprofiler_hull_vertices_numba(
            self.label_ids, self.point_offsets, self.point_rows, self.point_columns
        )


@njit(cache=True)
def _outline_points_at_positions_numba(
    labels: np.ndarray,
    sorted_labels: np.ndarray,
    sorted_positions: np.ndarray,
    object_count: int,
) -> tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
    """Group selected outlines directly in their original row-major order."""
    counts = np.zeros(object_count, np.int64)
    offsets = np.zeros(object_count + 1, np.int64)
    if sorted_labels.size == 0:
        return counts, offsets, np.empty(0, np.int64), np.empty(0, np.int64)
    height, width = labels.shape
    for y in range(height):
        for x in range(width):
            label = int(labels[y, x])
            if label <= 0 or not _is_label_outline_pixel_numba(labels, y, x, label):
                continue
            index = np.searchsorted(sorted_labels, label)
            if index < sorted_labels.size and int(sorted_labels[index]) == label:
                counts[sorted_positions[index]] += 1
    for i in range(object_count):
        offsets[i + 1] = offsets[i] + counts[i]
    ys = np.empty(offsets[-1], np.int64)
    xs = np.empty(offsets[-1], np.int64)
    cursor = offsets.copy()
    for y in range(height):
        for x in range(width):
            label = int(labels[y, x])
            if label <= 0 or not _is_label_outline_pixel_numba(labels, y, x, label):
                continue
            index = np.searchsorted(sorted_labels, label)
            if index >= sorted_labels.size or int(sorted_labels[index]) != label:
                continue
            object_index = sorted_positions[index]
            position = cursor[object_index]
            ys[position] = y
            xs[position] = x
            cursor[object_index] += 1
    return counts, offsets, ys, xs


@njit(cache=True)
def _cellprofiler_column_envelope_vertices_numba(
    row_minimum: np.ndarray,
    row_maximum: np.ndarray,
    column_offset: int,
    vertices: np.ndarray,
) -> int:
    """Fill caller-owned vertices using CP's exact ordered envelope walk."""
    columns = np.flatnonzero(row_minimum != np.iinfo(np.int64).max)
    vertex_count = 0
    for k in range(2 * columns.size):
        if k < columns.size:
            col = columns[k]
            y = row_minimum[col]
        else:
            col = columns[2 * columns.size - 1 - k]
            y = row_maximum[col]
        x = col + column_offset
        if (
            vertex_count
            and vertices[vertex_count - 1, 0] == y
            and vertices[vertex_count - 1, 1] == x
        ):
            continue
        while vertex_count >= 2:
            previous_y = vertices[vertex_count - 2, 0]
            previous_x = vertices[vertex_count - 2, 1]
            middle_y = vertices[vertex_count - 1, 0]
            middle_x = vertices[vertex_count - 1, 1]
            cross = (middle_x - previous_x) * (y - middle_y) - (x - middle_x) * (
                middle_y - previous_y
            )
            if cross > 0 or (cross == 0 and middle_x > previous_x and middle_x > x):
                break
            vertex_count -= 1
        vertices[vertex_count, 0] = y
        vertices[vertex_count, 1] = x
        vertex_count += 1
    if (
        vertex_count > 1
        and vertices[vertex_count - 1, 0] == vertices[0, 0]
        and vertices[vertex_count - 1, 1] == vertices[0, 1]
    ):
        vertex_count -= 1
    return vertex_count


@njit(cache=True)
def _cellprofiler_hull_vertices_numba(
    indexes: np.ndarray,
    offsets: np.ndarray,
    point_y: np.ndarray,
    point_x: np.ndarray,
) -> tuple[np.ndarray, np.ndarray]:
    """Project column envelopes through the exact CP ordered stack walk."""
    hull_counts = np.zeros(indexes.size, np.int32)
    # Each occupied column contributes at most two input candidates.
    output = np.empty((2 * point_y.size, 3), np.int32)
    output_count = 0
    for object_index in range(indexes.size):
        start = offsets[object_index]
        stop = offsets[object_index + 1]
        if start == stop:
            continue
        first = point_x[start]
        last = first
        for p in range(start + 1, stop):
            first = min(first, point_x[p])
            last = max(last, point_x[p])
        row_minimum = np.full(last - first + 1, np.iinfo(np.int64).max, np.int64)
        row_maximum = np.full(last - first + 1, np.iinfo(np.int64).min, np.int64)
        for p in range(start, stop):
            col = point_x[p] - first
            y = point_y[p]
            row_minimum[col] = min(row_minimum[col], y)
            row_maximum[col] = max(row_maximum[col], y)
        column_count = np.count_nonzero(row_minimum != np.iinfo(np.int64).max)
        vertices = np.empty((2 * column_count, 2), np.int64)
        vertex_count = _cellprofiler_column_envelope_vertices_numba(
            row_minimum, row_maximum, first, vertices
        )
        hull_counts[object_index] = vertex_count
        for p in range(vertex_count):
            output[output_count, 0] = indexes[object_index]
            output[output_count, 1] = vertices[p, 0]
            output[output_count, 2] = vertices[p, 1]
            output_count += 1
    return output[:output_count].copy(), hull_counts


def _grouped_minimum_positions(
    values: np.ndarray,
    labels: np.ndarray,
    indexes: np.ndarray,
) -> np.ndarray:
    """Return SciPy minimum positions with NumPy 1.24 quicksort tie ordering."""
    value_array = np.asarray(values)
    label_array = np.asarray(labels)
    index_array = np.asarray(indexes, dtype=int)
    max_label = int(np.max(label_array)) if label_array.size else 0
    requested = index_array.ravel().copy()
    found = (requested >= 0) & (requested <= max_label)
    requested[~found] = max_label + 1
    order = _numpy124_aquicksort_indices(value_array.ravel())
    sorted_labels = label_array.ravel()[order]
    sorted_positions = np.arange(value_array.size, dtype=int)[order]
    minimum_positions = np.zeros(max_label + 2, dtype=int)
    minimum_positions[sorted_labels[::-1]] = sorted_positions[::-1]
    return minimum_positions[requested].reshape(index_array.shape)


@njit(cache=True)
def _numpy124_msb_numba(value: int) -> int:
    depth_limit = 0
    while value >> 1:
        value >>= 1
        depth_limit += 1
    return depth_limit


@njit(cache=True)
def _numpy124_aheapsort_indices_numba(
    values: np.ndarray, indices: np.ndarray, start: int, count: int
) -> None:
    n = count
    level = n >> 1
    while level > 0:
        temporary = indices[start + level - 1]
        parent = level
        child = level << 1
        while child <= n:
            if (
                child < n
                and values[indices[start + child - 1]] < values[indices[start + child]]
            ):
                child += 1
            if values[temporary] < values[indices[start + child - 1]]:
                indices[start + parent - 1] = indices[start + child - 1]
                parent = child
                child += child
            else:
                break
        indices[start + parent - 1] = temporary
        level -= 1
    while n > 1:
        temporary = indices[start + n - 1]
        indices[start + n - 1] = indices[start]
        n -= 1
        parent = 1
        child = 2
        while child <= n:
            if (
                child < n
                and values[indices[start + child - 1]] < values[indices[start + child]]
            ):
                child += 1
            if values[temporary] < values[indices[start + child - 1]]:
                indices[start + parent - 1] = indices[start + child - 1]
                parent = child
                child += child
            else:
                break
        indices[start + parent - 1] = temporary


_EMPTY_RETAINED_MASK = np.empty(0, dtype=np.bool_)


@njit(cache=True, inline="always")
def _numpy124_partition_has_retained(
    indices: np.ndarray, retained: np.ndarray, left: int, right: int
) -> bool:
    """A full ordering retains every partition; a selection owns its interest."""
    if retained.size == 0:
        return True
    for position in range(left, right + 1):
        if retained[indices[position]]:
            return True
    return False


@njit(cache=True)
def _numpy124_partition_indices_numba(
    values: np.ndarray, retained: np.ndarray
) -> np.ndarray:
    count = values.size
    indices = np.arange(count, dtype=np.int64)
    if count < 2:
        return indices
    stack_left = np.empty(128, dtype=np.int64)
    stack_right = np.empty(128, dtype=np.int64)
    stack_depth = np.empty(128, dtype=np.int64)
    stack_size = 0
    left = 0
    right = count - 1
    current_depth = _numpy124_msb_numba(count) * 2
    while True:
        active = _numpy124_partition_has_retained(indices, retained, left, right)
        if not active:
            if stack_size == 0:
                break
            stack_size -= 1
            left = stack_left[stack_size]
            right = stack_right[stack_size]
            current_depth = stack_depth[stack_size]
            continue
        if current_depth < 0:
            _numpy124_aheapsort_indices_numba(values, indices, left, right - left + 1)
            if stack_size == 0:
                break
            stack_size -= 1
            left = stack_left[stack_size]
            right = stack_right[stack_size]
            current_depth = stack_depth[stack_size]
            continue
        while right - left > 15:
            if not _numpy124_partition_has_retained(indices, retained, left, right):
                active = False
                break
            middle = left + (right - left >> 1)
            if values[indices[middle]] < values[indices[left]]:
                indices[middle], indices[left] = (indices[left], indices[middle])
            if values[indices[right]] < values[indices[middle]]:
                indices[right], indices[middle] = (indices[middle], indices[right])
            if values[indices[middle]] < values[indices[left]]:
                indices[middle], indices[left] = (indices[left], indices[middle])
            pivot_value = values[indices[middle]]
            scan_left = left
            scan_right = right - 1
            indices[middle], indices[scan_right] = (
                indices[scan_right],
                indices[middle],
            )
            while True:
                scan_left += 1
                while values[indices[scan_left]] < pivot_value:
                    scan_left += 1
                scan_right -= 1
                while pivot_value < values[indices[scan_right]]:
                    scan_right -= 1
                if scan_left >= scan_right:
                    break
                indices[scan_left], indices[scan_right] = (
                    indices[scan_right],
                    indices[scan_left],
                )
            pivot_slot = right - 1
            indices[scan_left], indices[pivot_slot] = (
                indices[pivot_slot],
                indices[scan_left],
            )
            if scan_left - left < right - scan_left:
                stack_left[stack_size] = scan_left + 1
                stack_right[stack_size] = right
                stack_size += 1
                right = scan_left - 1
            else:
                stack_left[stack_size] = left
                stack_right[stack_size] = scan_left - 1
                stack_size += 1
                left = scan_left + 1
            current_depth -= 1
            stack_depth[stack_size - 1] = current_depth
        insertion_index = left + 1
        while active and insertion_index <= right:
            current_index = indices[insertion_index]
            current_value = values[current_index]
            target = insertion_index
            previous = insertion_index - 1
            while target > left and current_value < values[indices[previous]]:
                indices[target] = indices[previous]
                target -= 1
                previous -= 1
            indices[target] = current_index
            insertion_index += 1
        if stack_size == 0:
            break
        stack_size -= 1
        left = stack_left[stack_size]
        right = stack_right[stack_size]
        current_depth = stack_depth[stack_size]
    return indices


def _numpy124_aquicksort_indices(values: np.ndarray) -> np.ndarray:
    return _numpy124_partition_indices_numba(
        np.asarray(values), _EMPTY_RETAINED_MASK
    )


@njit(cache=True)
def _feret_diameters_from_labels_numba(
    labels: np.ndarray,
    label_ids: np.ndarray,
) -> tuple[np.ndarray, np.ndarray]:
    object_count = label_ids.size
    min_diameters = np.zeros(object_count, dtype=np.float64)
    max_diameters = np.zeros(object_count, dtype=np.float64)
    if object_count == 0:
        return min_diameters, max_diameters

    counts, offsets, point_y, point_x = _outline_points_by_label_numba(
        labels,
        label_ids,
    )
    if point_y.size == 0:
        return min_diameters, max_diameters

    for object_index in range(object_count):
        count = counts[object_index]
        if count <= 1:
            continue
        hull_y = np.empty(count * 2, dtype=np.int64)
        hull_x = np.empty(count * 2, dtype=np.int64)
        hull_count = _monotone_label_hull_numba(
            point_y,
            point_x,
            offsets[object_index],
            count,
            hull_y,
            hull_x,
        )
        min_diameter, max_diameter = _feret_diameters_from_hull_numba(
            hull_y,
            hull_x,
            hull_count,
        )
        min_diameters[object_index] = min_diameter
        max_diameters[object_index] = max_diameter
    return min_diameters, max_diameters


@njit(cache=True)
def _outline_points_by_label_numba(
    labels: np.ndarray,
    label_ids: np.ndarray,
) -> tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
    """Derive raw-label output positions for the shared outline projection."""
    sorted_output_indexes = np.argsort(label_ids)
    return _outline_points_at_positions_numba(
        labels, label_ids[sorted_output_indexes], sorted_output_indexes, label_ids.size
    )


@njit(cache=True)
def _is_label_outline_pixel_numba(
    labels: np.ndarray,
    y: int,
    x: int,
    label_id: int,
) -> bool:
    if y == 0 or x == 0 or y == labels.shape[0] - 1 or x == labels.shape[1] - 1:
        return True
    for dy in range(-1, 2):
        for dx in range(-1, 2):
            if dy == 0 and dx == 0:
                continue
            if int(labels[y + dy, x + dx]) != label_id:
                return True
    return False


@njit(cache=True)
def _monotone_label_hull_numba(
    point_y: np.ndarray,
    point_x: np.ndarray,
    start: int,
    count: int,
    hull_y: np.ndarray,
    hull_x: np.ndarray,
) -> int:
    if count <= 1:
        if count == 1:
            hull_y[0] = point_y[start]
            hull_x[0] = point_x[start]
        return count

    hull_count = 0
    for offset in range(count):
        py = point_y[start + offset]
        px = point_x[start + offset]
        while (
            hull_count >= 2
            and _cross_label_hull_points_numba(
                hull_y[hull_count - 2],
                hull_x[hull_count - 2],
                hull_y[hull_count - 1],
                hull_x[hull_count - 1],
                py,
                px,
            )
            <= 0
        ):
            hull_count -= 1
        hull_y[hull_count] = py
        hull_x[hull_count] = px
        hull_count += 1

    lower_count = hull_count
    for offset in range(count - 2, -1, -1):
        py = point_y[start + offset]
        px = point_x[start + offset]
        while (
            hull_count > lower_count
            and _cross_label_hull_points_numba(
                hull_y[hull_count - 2],
                hull_x[hull_count - 2],
                hull_y[hull_count - 1],
                hull_x[hull_count - 1],
                py,
                px,
            )
            <= 0
        ):
            hull_count -= 1
        hull_y[hull_count] = py
        hull_x[hull_count] = px
        hull_count += 1

    if hull_count > 1:
        hull_count -= 1
    return hull_count


@njit(cache=True)
def _cross_label_hull_points_numba(
    ay: int,
    ax: int,
    by: int,
    bx: int,
    cy: int,
    cx: int,
) -> int:
    return (by - ay) * (cx - ax) - (bx - ax) * (cy - ay)


@njit(cache=True)
def _feret_diameters_from_hull_numba(
    hull_y: np.ndarray,
    hull_x: np.ndarray,
    hull_count: int,
) -> tuple[float, float]:
    if hull_count <= 1:
        return 0.0, 0.0

    max_distance_sq = 0.0
    for first_index in range(hull_count):
        first_y = float(hull_y[first_index])
        first_x = float(hull_x[first_index])
        for second_index in range(first_index + 1, hull_count):
            dy = float(hull_y[second_index]) - first_y
            dx = float(hull_x[second_index]) - first_x
            distance_sq = dy * dy + dx * dx
            if distance_sq > max_distance_sq:
                max_distance_sq = distance_sq

    if hull_count == 2:
        return 0.0, np.sqrt(max_distance_sq)

    min_width_sq = np.inf
    for edge_index in range(hull_count):
        next_index = 0 if edge_index == hull_count - 1 else edge_index + 1
        y0 = float(hull_y[edge_index])
        x0 = float(hull_x[edge_index])
        edge_y = float(hull_y[next_index]) - y0
        edge_x = float(hull_x[next_index]) - x0
        edge_length_sq = edge_y * edge_y + edge_x * edge_x
        if edge_length_sq == 0.0:
            continue

        edge_width_sq = 0.0
        for point_index in range(hull_count):
            point_y = float(hull_y[point_index]) - y0
            point_x = float(hull_x[point_index]) - x0
            cross = edge_y * point_x - edge_x * point_y
            distance_sq = (cross * cross) / edge_length_sq
            if distance_sq > edge_width_sq:
                edge_width_sq = distance_sq
        if edge_width_sq < min_width_sq:
            min_width_sq = edge_width_sq

    if not np.isfinite(min_width_sq):
        min_width_sq = 0.0
    return np.sqrt(min_width_sq), np.sqrt(max_distance_sq)


__all__ = [
    "CellProfilerLabelHull",
    "feret_diameters_from_labels",
    "minimum_enclosing_circle_from_labels",
]


@njit(cache=True)
def _numpy124_label_maximum_retention(
    values: np.ndarray,
    labels: np.ndarray,
    requested_labels: np.ndarray,
    max_label: int,
) -> np.ndarray:
    """Retain possible winners without changing the complete-sort tie order.

    NaNs do not define the legacy comparator's ordinary maximum ordering. Keep
    that complete domain so its existing sort and last-position behavior remains.
    """
    needed = np.zeros(max_label + 2, dtype=np.bool_)
    for label in requested_labels:
        needed[label if 0 <= label <= max_label else 0] = True
    maxima = np.empty(max_label + 2, dtype=values.dtype)
    seen = np.zeros(max_label + 2, dtype=np.bool_)
    for index in range(values.size):
        value = values[index]
        if value != value:
            return np.ones(values.size, dtype=np.bool_)
        label = labels[index]
        if label < 0 or label > max_label or not needed[label]:
            continue
        if not seen[label] or value > maxima[label]:
            maxima[label] = value
            seen[label] = True
    retained = np.zeros(values.size, dtype=np.bool_)
    for index in range(values.size):
        label = labels[index]
        if label < 0 or label > max_label or not needed[label]:
            continue
        retained[index] = values[index] == maxima[label]
    return retained


def _numpy124_ordered_label_maximum_indices(
    values: np.ndarray,
    labels: np.ndarray,
    requested_labels: np.ndarray,
    max_label: int,
) -> np.ndarray:
    """Project requested maxima from the same partition mechanism as full sort.

    Disjoint partitions without a retained position cannot change the relative
    order of retained positions. Their sorting work may therefore be omitted.
    """
    retained = _numpy124_label_maximum_retention(
        values, labels, requested_labels, max_label
    )
    order = _numpy124_partition_indices_numba(values, retained)
    return order[retained[order]]
