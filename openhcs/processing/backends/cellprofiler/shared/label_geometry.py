"""Native label-geometry kernels shared by CellProfiler-compatible backends."""

from __future__ import annotations


import numpy as np

from openhcs.core.util.numba_runtime import NUMBA_RUNTIME, njit
from openhcs.processing.backends.cellprofiler.shared.label_hull_geometry import CellProfilerLabelHull
from openhcs.processing.backends.cellprofiler.shared.numpy124_sorting import _grouped_minimum_positions
from openhcs.processing.backends.numpy_runtime import (
    numpy_avx512_skx_svml_symbol_available,
)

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


__all__ = [
    'minimum_enclosing_circle_from_labels',
]
