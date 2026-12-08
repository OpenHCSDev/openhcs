from __future__ import annotations

from abc import abstractmethod
from typing import Any

import numpy as np
from metaclass_registry import AutoRegisterMeta
from metaclass_registry.strategies import NominalTypeStrategyFamilyMixin

from openhcs.core.callable.preparation_cache_batch import PersistentNumbaKernelPreparation
from openhcs.core.payload.image_quantization_numba import quantize_image_uint8
from openhcs.core.payload.runtime_image_values import ImagePayload


class ImagePayloadUint8Strategy(
    NominalTypeStrategyFamilyMixin,
    PersistentNumbaKernelPreparation,
    metaclass=AutoRegisterMeta,
):
    """Nominal family for dtype-specific uint8 image conversion."""

    @classmethod
    def prepare_registered_family(cls) -> None:
        for strategy in cls.registered_strategy_types():
            strategy.prepare_substrate()

    @classmethod
    def prepare_substrate(cls) -> None:
        """Native NumPy conversions require no compiled numerical substrate."""

    @classmethod
    def for_dtype(cls, dtype: Any) -> ImagePayloadUint8Strategy:
        normalized = np.dtype(dtype)
        strategy_types = cls.strategy_types_for_nominal_type(normalized.type)
        if strategy_types:
            return strategy_types[0]()
        raise TypeError(f"No uint8 conversion is registered for dtype {normalized!r}.")

    @abstractmethod
    def prepare(self, array: np.ndarray) -> np.ndarray:
        """Return a uint8-compatible image array."""


class NativeUint8ImagePayloadStrategy(ImagePayloadUint8Strategy):
    """Uint8 arrays are already compatible with 8-bit raster formats."""

    value_type = np.uint8

    def prepare(self, array: np.ndarray) -> np.ndarray:
        return array


class BoolImagePayloadUint8Strategy(ImagePayloadUint8Strategy):
    """Boolean masks serialize as black/white 8-bit images."""

    value_type = np.bool_

    def prepare(self, array: np.ndarray) -> np.ndarray:
        return array.astype(np.uint8) * np.uint8(255)


class NumericImagePayloadUint8Strategy(ImagePayloadUint8Strategy):
    """Numeric images serialize through explicit clipping/scaling semantics."""

    value_type = np.number

    def prepare(self, array: np.ndarray) -> np.ndarray:
        values = _uint8_conversion_values(array)
        scale = _is_unit_interval(values)
        # Own the working pixels before reusing them through each conversion phase.
        working = values.copy(order="K") if values.dtype == array.dtype else values
        if scale:
            np.multiply(working, _scale_value(working, 255.0), out=working)
        np.nan_to_num(working, copy=False, nan=0.0, posinf=255.0, neginf=0.0)
        np.clip(working, 0.0, 255.0, out=working)
        np.rint(working, out=working)
        return working.astype(np.uint8)


class CompiledFloatImagePayloadUint8Strategy(NumericImagePayloadUint8Strategy):
    """Quantize plain NumPy pixels without floating working-pixel copies.

    The public payload conversion admits NumPy pixels with ``np.asarray``.
    Direct ``NumericImagePayloadUint8Strategy.prepare`` calls retain their NumPy
    hook behavior. Dtype-specific extensions replace the corresponding leaf in
    the existing nominal registry.
    """

    value_type = None
    value_type_label = None

    @classmethod
    def prepare_substrate(cls) -> None:
        scalar_type = cls.value_type
        for writeable in (True, False):
            values = np.asarray((0.0, 0.5, 1.0), dtype=scalar_type)
            values.flags.writeable = writeable
            quantize_image_uint8(
                values, np.empty(values.shape, dtype=np.uint8), scalar_type(255.0)
            )

    def prepare(self, array: np.ndarray) -> np.ndarray:
        # Normalize byte order only when demanded by the typed kernel ABI.
        values = np.asarray(array, dtype=array.dtype.type).ravel(order="K")
        output = np.empty_like(array, dtype=np.uint8, order="K")
        quantize_image_uint8(values, output.ravel(order="K"), array.dtype.type(255.0))
        return output


class Float32ImagePayloadUint8Strategy(CompiledFloatImagePayloadUint8Strategy):
    value_type = np.float32


class Float64ImagePayloadUint8Strategy(CompiledFloatImagePayloadUint8Strategy):
    value_type = np.float64


def image_payload_as_uint8(payload: Any) -> np.ndarray:
    """Convert numeric image payloads to uint8 using explicit file semantics."""
    array = np.asarray(ImagePayload.of(payload).data)
    return ImagePayloadUint8Strategy.for_dtype(array.dtype).prepare(array)


def _is_unit_interval(values: np.ndarray) -> bool:
    finite_values = values[np.isfinite(values)]
    if finite_values.size == 0:
        return True
    return float(finite_values.min()) >= 0.0 and float(finite_values.max()) <= 1.0


def _uint8_conversion_values(array: np.ndarray) -> np.ndarray:
    if np.issubdtype(array.dtype, np.floating):
        return array.astype(array.dtype, copy=False)
    return array.astype(np.float64, copy=False)


def _scale_value(values: np.ndarray, value: float) -> Any:
    if np.issubdtype(values.dtype, np.floating):
        return values.dtype.type(value)
    return value
