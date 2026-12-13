from __future__ import annotations

import dataclasses
from abc import ABC, abstractmethod
from collections.abc import Mapping
from dataclasses import dataclass
from enum import Enum
from typing import Callable, ClassVar, TypeAlias

import numpy as np
from metaclass_registry import AutoRegisterMeta
from metaclass_registry.strategies import (
    EnumKeyedStrategyMixin,
    RegisteredLeafClassSpec,
)

from arraybridge.types import MemoryType
from openhcs.processing.backends.cellprofiler.shared._backend import (
    DEFAULT_CELLPROFILER_BACKEND_SELECTION,
    BackendProviderInput,
    CellProfilerBackendStrategyMixin,
    MethodKeyedStrategy,
    NativeNumpyBackend,
    NumbaNumpyBackend,
    NumbaNumpyDefaultBackend,
)
from openhcs.processing.backends.cellprofiler.shared.distance_propagation_numba import (
    _distance_to_positive_labels_numba,
    _nearest_label_expansion_numba,
    _propagate_labels_and_distances_numba,
    _propagate_labels_and_distances_zero_image_numba,
)
from openhcs.processing.backends.cellprofiler.thresholding_family.threshold_primitives import (
    ThresholdPrimitiveBackendStrategy,
    threshold_primitives,
)

ClassNamespaceValue: TypeAlias = (
    str
    | bool
    | type
    | staticmethod
    | classmethod
    | property
    | Callable[..., float | str | None]
    | Enum
    | None
)


@dataclass(frozen=True)
class LabelPropagationResult:
    """Regularized propagation labels and cumulative distances."""

    labels: np.ndarray
    distances: np.ndarray

    @classmethod
    def empty_for(cls, label_array: np.ndarray) -> LabelPropagationResult:
        return cls(
            labels=label_array.copy(),
            distances=np.zeros(label_array.shape, dtype=np.float64),
        )

    @classmethod
    def from_arrays(
        cls,
        labels: np.ndarray,
        distances: np.ndarray,
    ) -> LabelPropagationResult:
        return cls(labels=labels, distances=distances)


class SecondaryDistanceTransformBackendStrategy(
    CellProfilerBackendStrategyMixin,
    metaclass=AutoRegisterMeta,
):
    """Distance transform operations used by secondary segmentation."""


    @abstractmethod
    def distance_to_foreground(self, labels: np.ndarray) -> np.ndarray:
        """Return Euclidean distance to the nearest positive label."""

    @abstractmethod
    def nearest_label_expansion(
        self, labels: np.ndarray, max_distance: float
    ) -> np.ndarray:
        """Expand labels to pixels within ``max_distance`` of a seed."""


class NumpySecondaryDistanceTransformBackendStrategy(
    NativeNumpyBackend, SecondaryDistanceTransformBackendStrategy
):
    """Reference NumPy/SciPy secondary distance-transform backend."""

    is_default_backend = True

    def distance_to_foreground(self, labels: np.ndarray) -> np.ndarray:
        from scipy.ndimage import distance_transform_edt

        return distance_transform_edt(np.asarray(labels) == 0)

    def nearest_label_expansion(
        self, labels: np.ndarray, max_distance: float
    ) -> np.ndarray:
        from scipy.ndimage import distance_transform_edt

        label_array = np.asarray(labels, dtype=np.int32)
        distances, indices = distance_transform_edt(
            label_array == 0, return_indices=True
        )
        output = np.zeros_like(label_array)
        mask = distances <= float(max_distance)
        output[mask] = label_array[indices[0][mask], indices[1][mask]]
        return output


class NumbaSecondaryDistanceTransformBackendStrategy(
    NumbaNumpyBackend,
    SecondaryDistanceTransformBackendStrategy,
):
    """Numba-accelerated exact 2-D Euclidean distance-transform backend."""

    def prepare_backend(self) -> None:
        labels = np.array([[0, 1, 0], [0, 0, 2], [0, 0, 0]], dtype=np.int32)
        self.distance_to_foreground(labels)
        self.nearest_label_expansion(labels, 2.0)

    def distance_to_foreground(self, labels: np.ndarray) -> np.ndarray:
        label_array = np.asarray(labels, dtype=np.int32)
        if label_array.ndim != 2:
            raise NotImplementedError(
                "Numba secondary distance backend currently supports 2-D labels."
            )
        return _distance_to_positive_labels_numba(np.ascontiguousarray(label_array))

    def nearest_label_expansion(
        self, labels: np.ndarray, max_distance: float
    ) -> np.ndarray:
        label_array = np.asarray(labels, dtype=np.int32)
        if label_array.ndim != 2:
            raise NotImplementedError(
                "Numba secondary distance backend currently supports 2-D labels."
            )
        return _nearest_label_expansion_numba(
            np.ascontiguousarray(label_array), float(max_distance)
        )


class SecondaryPropagationBackendStrategy(
    CellProfilerBackendStrategyMixin,
    metaclass=AutoRegisterMeta,
):
    """Regularized label propagation backend for secondary segmentation."""


    @abstractmethod
    def propagate_result(
        self,
        image: np.ndarray,
        labels: np.ndarray,
        mask: np.ndarray,
        regularization: float,
        *,
        max_distance: float | None = None,
    ) -> LabelPropagationResult:
        """Propagate seed labels through a mask and retain cumulative distances."""

    def propagate(
        self,
        image: np.ndarray,
        labels: np.ndarray,
        mask: np.ndarray,
        regularization: float,
        *,
        max_distance: float | None = None,
    ) -> np.ndarray:
        """Propagate seed labels through a mask."""
        result = self.propagate_result(
            image, labels, mask, regularization, max_distance=max_distance
        )
        propagated = np.asarray(result.labels, dtype=np.int32)
        if max_distance is None:
            return propagated
        filtered = propagated.copy()
        source_labels = np.asarray(labels, dtype=np.int32)
        filtered[
            np.asarray(result.distances, dtype=np.float64) > float(max_distance)
        ] = 0
        filtered[source_labels > 0] = source_labels[source_labels > 0]
        return filtered

    def propagate_zero_image_result(
        self,
        labels: np.ndarray,
        mask: np.ndarray,
        regularization: float,
        *,
        max_distance: float | None = None,
    ) -> LabelPropagationResult:
        """Propagate seed labels when the propagation image has uniform intensity."""
        label_array = np.asarray(labels, dtype=np.int32)
        return self.propagate_result(
            np.zeros(label_array.shape, dtype=np.float64),
            label_array,
            mask,
            regularization,
            max_distance=max_distance,
        )


class NumpySecondaryPropagation(SecondaryPropagationBackendStrategy):
    """Regularized secondary-label propagation shared by every NumPy provider.

    Declares no memory type, so it is not registered itself; each provider
    subclass adds its own provider mixin and default flag.
    """
    def prepare_backend(self) -> None:
        image = np.arange(9, dtype=np.float64).reshape((3, 3))
        labels = np.array([[1, 0, 0], [0, 0, 2], [0, 0, 0]], dtype=np.int32)
        mask = np.ones(labels.shape, dtype=np.bool_)
        self.propagate_result(image, labels, mask, 0.1)
        self.propagate_result(image, labels, mask, 1.0, max_distance=2.0)
        self.propagate_zero_image_result(labels, mask, 1.0)

    @staticmethod
    def _validate_2d_arrays(*arrays: np.ndarray, error_label: str) -> None:
        if any(array.ndim != 2 for array in arrays):
            raise NotImplementedError(
                "Numba secondary propagation backend currently supports 2-D arrays."
            )
        expected_shape = arrays[0].shape
        if any(array.shape != expected_shape for array in arrays[1:]):
            raise ValueError(f"{error_label} must have the same shape.")

    def propagate_result(
        self,
        image: np.ndarray,
        labels: np.ndarray,
        mask: np.ndarray,
        regularization: float,
        *,
        max_distance: float | None = None,
    ) -> LabelPropagationResult:
        image_array = np.asarray(image, dtype=np.float64)
        label_array = np.asarray(labels, dtype=np.int32)
        mask_array = np.asarray(mask, dtype=np.bool_)
        self._validate_2d_arrays(
            image_array,
            label_array,
            mask_array,
            error_label="image, labels, and mask",
        )
        if np.max(label_array) == 0:
            return LabelPropagationResult.empty_for(label_array)
        propagated, distances = _propagate_labels_and_distances_numba(
            np.ascontiguousarray(image_array),
            np.ascontiguousarray(label_array),
            np.ascontiguousarray(mask_array),
            float(regularization),
            -1.0 if max_distance is None else float(max_distance),
        )
        return LabelPropagationResult.from_arrays(propagated, distances)

    def propagate_zero_image_result(
        self,
        labels: np.ndarray,
        mask: np.ndarray,
        regularization: float,
        *,
        max_distance: float | None = None,
    ) -> LabelPropagationResult:
        label_array = np.asarray(labels, dtype=np.int32)
        mask_array = np.asarray(mask, dtype=np.bool_)
        self._validate_2d_arrays(
            label_array,
            mask_array,
            error_label="labels and mask",
        )
        if np.max(label_array) == 0:
            return LabelPropagationResult.empty_for(label_array)
        propagated, distances = _propagate_labels_and_distances_zero_image_numba(
            np.ascontiguousarray(label_array),
            np.ascontiguousarray(mask_array),
            float(regularization),
            -1.0 if max_distance is None else float(max_distance),
        )
        return LabelPropagationResult.from_arrays(propagated, distances)


class NumbaSecondaryPropagationBackendStrategy(NumbaNumpyDefaultBackend, NumpySecondaryPropagation):
    """Numba implementation of regularized secondary-label propagation."""


class NativeSecondaryPropagationBackendStrategy(NativeNumpyBackend, NumpySecondaryPropagation):
    """Native provider backed by the same absorbed propagation semantics."""


def secondary_propagation_backend(
    *, backend_provider: BackendProviderInput = DEFAULT_CELLPROFILER_BACKEND_SELECTION
) -> SecondaryPropagationBackendStrategy:
    """Return the selected secondary propagation backend."""
    return SecondaryPropagationBackendStrategy.for_memory_type(
        MemoryType.NUMPY, backend_provider=backend_provider
    )


class ThresholdMethod(Enum):
    OTSU = "otsu"
    LI = "li"
    MINIMUM = "minimum"
    TRIANGLE = "triangle"


class ThresholdCalculator(
    MethodKeyedStrategy,
    EnumKeyedStrategyMixin[ThresholdMethod], ABC,
    metaclass=AutoRegisterMeta,
):
    """Threshold strategy for one closed CellProfiler threshold method."""

    primitive: ClassVar[
        Callable[[ThresholdPrimitiveBackendStrategy, np.ndarray], float]
    ]

    def calculate(self, image: np.ndarray) -> float:
        """Calculate a threshold value for a normalized intensity image."""
        return type(self).primitive(threshold_primitives(), image)


@dataclass(frozen=True)
class ThresholdCalculatorDeclaration(RegisteredLeafClassSpec):
    """Typed declaration for metadata-only secondary threshold calculators."""

    method: ThresholdMethod
    primitive: Callable[[ThresholdPrimitiveBackendStrategy, np.ndarray], float]
    base_type: ClassVar[type[ThresholdCalculator]] = ThresholdCalculator

    @property
    def class_name(self) -> str:
        method_name = "".join((part.title() for part in self.method.name.split("_")))
        return f"{method_name}ThresholdCalculator"

    def class_attributes(self) -> Mapping[str, ClassNamespaceValue]:
        primitive = self.primitive

        def concrete_primitive(
            backend: ThresholdPrimitiveBackendStrategy, image: np.ndarray
        ) -> float:
            return primitive(backend, image)

        return {
            f.name: (
                staticmethod(concrete_primitive) if f.name == "primitive"
                else getattr(self, f.name)
            )
            for f in dataclasses.fields(self)
        }


THRESHOLD_CALCULATOR_DECLARATIONS = (
    ThresholdCalculatorDeclaration(
        ThresholdMethod.OTSU, ThresholdPrimitiveBackendStrategy.otsu_threshold
    ),
    ThresholdCalculatorDeclaration(
        ThresholdMethod.LI, ThresholdPrimitiveBackendStrategy.li_threshold
    ),
    ThresholdCalculatorDeclaration(
        ThresholdMethod.MINIMUM, ThresholdPrimitiveBackendStrategy.minimum_threshold
    ),
    ThresholdCalculatorDeclaration(
        ThresholdMethod.TRIANGLE, ThresholdPrimitiveBackendStrategy.triangle_threshold
    ),
)

for threshold_calculator_declaration in THRESHOLD_CALCULATOR_DECLARATIONS:
    threshold_calculator_declaration.declare_in(globals())
