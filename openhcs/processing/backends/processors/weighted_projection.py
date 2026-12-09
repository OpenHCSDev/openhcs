"""Shared NumPy/Numba weighted channel-projection kernel and preparation owner."""

from __future__ import annotations

import numpy as np
from metaclass_registry import AutoRegisterMeta

from openhcs.core.callable.callable_preparation import RegisteredNumbaKernelPreparation
from openhcs.core.util.numba_runtime import NUMBA_FLOAT_DTYPES, njit


@njit(cache=True)
def _weighted_projection_numba(values, indices, weights, output, cast):
    for coordinate in np.ndindex(output.shape):
        total = cast(0)
        for index in range(len(indices)):
            product = cast(values[(indices[index],) + coordinate]) * weights[index]
            total = cast(total + product)
        output[coordinate] = total


def _indexed_weighted_projection(
    values: np.ndarray,
    indices: np.ndarray,
    weights: np.ndarray,
    *,
    axis: int,
    preserve_numpy_sum_order: bool = False,
) -> np.ndarray:
    """Reduce selected channels without materializing their weighted image cube.

    Weights declare arithmetic precision. Float32 rounds each source value
    before multiplication, as create_composite historically does. Float64
    matches ColorToGray's explicit multiply/add recipe. The original NumPy
    reduction remains authoritative for its fast-axis pairwise ordering and
    numeric domains unsupported by the real-valued kernel.
    """
    members = np.moveaxis(values, axis, 0)
    if len(indices) != len(weights):
        raise ValueError("Selected channels and weights must have equal lengths")
    count = members.shape[0]
    if np.any(indices < -count) or np.any(indices >= count):
        raise IndexError("Selected channel index is outside the image domain")
    selected = np.where(indices < 0, indices + count, indices).astype(np.int64)
    dtype = weights.dtype
    # Registry preparation covers this entire accelerated signature domain.
    # Other numeric domains retain the original recipe without cold JIT work.
    supported = values.dtype in (np.dtype(np.float32), np.dtype(np.float64))
    supported = supported and values.ndim in (3, 4)
    output_size = int(np.prod(members.shape[1:], dtype=np.int64))
    # Composite's historical cast/multiply uses NumPy's K-order allocation;
    # only its ordinary C-order, non-fast-axis reduction is a sequential sum.
    pairwise = output_size == 1 or (
        preserve_numpy_sum_order and not values.flags.c_contiguous
    )
    if (
        not supported
        or pairwise
        or dtype not in (np.dtype(np.float32), np.dtype(np.float64))
    ):
        if preserve_numpy_sum_order:
            converted = members.astype(dtype)
            factors = weights.reshape((len(weights),) + (1,) * (members.ndim - 1))
            selected_members = (
                converted
                if np.array_equal(selected, np.arange(count))
                else converted[selected]
            )
            return np.sum(selected_members * factors, axis=0)
        if output_size == 1:
            factors = weights.reshape((len(weights),) + (1,) * (members.ndim - 1))
            return np.sum(members[selected] * factors, axis=0)
        result = np.zeros(members.shape[1:], dtype=np.result_type(values.dtype, dtype))
        product = np.empty_like(result)
        for channel, weight in zip(selected, weights, strict=True):
            np.multiply(members[channel], weight, dtype=result.dtype, out=product)
            np.add(result, product, out=result)
        return result
    result = np.empty(members.shape[1:], dtype=dtype)
    _weighted_projection_numba(members, selected, weights, result, dtype.type)
    return result


class NumpyWeightedProjectionKernelPreparation(
    RegisteredNumbaKernelPreparation, metaclass=AutoRegisterMeta
):
    """Prepare shared numerical projection signatures during registry warmup."""

    def execute(self) -> None:
        indices = np.arange(3, dtype=np.int64)
        for dtype in NUMBA_FLOAT_DTYPES:
            weights = np.full(3, 1 / 3, dtype=dtype)
            for source_dtype in NUMBA_FLOAT_DTYPES:
                for shape in ((3, 2, 2), (3, 2, 2, 2)):
                    values = np.ones(shape, dtype=source_dtype)
                    strided = np.moveaxis(
                        np.moveaxis(values, 0, -1).copy(),
                        -1,
                        0,
                    )
                    for members in (values, np.asfortranarray(values), strided):
                        for writable in (True, False):
                            members.flags.writeable = writable
                            _indexed_weighted_projection(
                                members, indices, weights, axis=0
                            )
