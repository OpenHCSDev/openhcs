from __future__ import annotations

from abc import ABC, abstractmethod
from collections.abc import Callable, Mapping
from functools import lru_cache
from typing import Any, ClassVar

import numpy as np
from metaclass_registry import AutoRegisterMeta

from openhcs.core.measurements.concatenated_columnar_rows import ConcatenatedColumnarRows
from openhcs.core.measurements.measurement_row_materialization import MeasurementRowsAxisProjection
from openhcs.core.measurements.runtime_spatial_grid import SpatialGrid
from openhcs.core.object_labels.object_label_variants import ObjectLabelSet
from openhcs.core.object_labels.runtime_object_label_aggregation import ObjectLabelPure2DSliceAggregator
from openhcs.core.object_labels.runtime_object_labels import ObjectLabelPayload
from openhcs.core.payload.aligned_image_stacks import AlignedImageStack
from openhcs.core.payload.produced_image_stacks import (
    ImagePayloadSliceStack,
    ProducedImageStack,
)
from openhcs.core.payload.runtime_array_values import is_array_payload
from openhcs.core.payload.runtime_image_values import (
    ImageMetadataPayload,
    ImagePayload,
    MaskedImagePayload,
    PlainImagePayload,
)
from openhcs.core.payload.runtime_plane_projection import (
    RuntimePlaneAxis,
    RuntimePlaneAxisValueProjection,
    RuntimeSlicePlaneAxis,
)
from openhcs.core.payload.runtime_slice_alignment import RuntimeSliceAlignedValues
from openhcs.core.payload.runtime_slice_memory import (
    stack_runtime_slices,
    unplanned_device,
    unstack_runtime_slices,
)
from openhcs.core.payload.runtime_slice_projection import RuntimeSliceProjection
from openhcs.core.payload.runtime_tabular_values import ColumnarRows

PURE2D_VALUE_TYPE_REGISTRY_KEY = "value_type"


class Pure2DRegisteredStrategyFamily(ABC):
    """Shared cached registry-family mechanics for PURE_2D strategy ABCs."""

    __registry__: ClassVar[Mapping[Any, type[Pure2DRegisteredStrategyFamily]]]
    value_type: ClassVar[type[Any] | None] = None
    include_in_family: ClassVar[bool] = True

    @classmethod
    @abstractmethod
    def family_root(cls) -> type[Pure2DRegisteredStrategyFamily]:
        """Return the concrete AutoRegisterMeta root for this strategy family."""

    @classmethod
    @lru_cache(maxsize=None)
    def registered_families(cls) -> tuple[type[Pure2DRegisteredStrategyFamily], ...]:
        root_type = cls.family_root()
        family_types: list[type[Pure2DRegisteredStrategyFamily]] = []
        for strategy_type in root_type.__registry__.values():
            for candidate_type in strategy_type.mro():
                if candidate_type is root_type or not issubclass(candidate_type, root_type):
                    continue
                if not candidate_type.include_in_family or candidate_type in family_types:
                    continue
                family_types.append(candidate_type)
        return tuple(family_types)

    @classmethod
    @lru_cache(maxsize=None)
    def registered_strategies(cls) -> tuple[Pure2DRegisteredStrategyFamily, ...]:
        """Return cached nominal strategy instances."""
        return tuple(strategy_type() for strategy_type in cls.registered_families())

    @classmethod
    def nearest_registered_strategy(
        cls,
        strategy_type: type[Any],
        *,
        supports: Callable[[Any], bool],
        distance: Callable[[Any], int],
    ) -> Any | None:
        """Return the nearest registered strategy satisfying ``supports``."""
        candidates = [
            strategy
            for strategy in cls.registered_strategies()
            if isinstance(strategy, strategy_type) and supports(strategy)
        ]
        if not candidates:
            return None
        return min(candidates, key=distance)

    @classmethod
    @lru_cache(maxsize=None)
    def accepted_value_types(cls) -> tuple[type[Any], ...]:
        """Return nominal value types owned by this registered family."""
        root_type = cls.family_root()
        return tuple(_item for strategy_type in root_type.__registry__.values() for _item in strategy_type.for_strategy_type_accepted_value_types(cls))

    def type_distance(self, value: Any) -> int:
        """Return nearest nominal MRO distance for this strategy family."""
        declared_types = self.accepted_value_types()
        if not declared_types:
            return len(object.__mro__)
        return min(
            type(value).mro().index(declared_type)
            for declared_type in declared_types
            if isinstance(value, declared_type)
        )

    @classmethod
    def for_strategy_type_accepted_value_types(cls, owner: type[Pure2DRegisteredStrategyFamily]):
        """Handle strategy_type presence for Pure2DRegisteredStrategyFamily.accepted_value_types."""
        if cls.value_type is not None and issubclass(cls, owner):
            yield cls.value_type


class Pure2DInputSlicer(Pure2DRegisteredStrategyFamily, metaclass=AutoRegisterMeta):
    """Unstack a PURE_2D main-flow input into nominal per-slice values."""

    __registry_key__ = PURE2D_VALUE_TYPE_REGISTRY_KEY
    __registry__: ClassVar[dict[Any, type[Pure2DInputSlicer]]] = {}

    @classmethod
    def family_root(cls) -> type[Pure2DInputSlicer]:
        return Pure2DInputSlicer

    @classmethod
    def strategy_for_value(cls, value: Any) -> Pure2DInputSlicer:
        """Select the nearest registered slicer for a PURE_2D input value."""
        slicer = cls.nearest_registered_strategy(
            Pure2DInputSlicer,
            supports=lambda strategy: strategy.supports(value),
            distance=lambda strategy: strategy.type_distance(value),
        )
        if slicer is None:
            raise TypeError(
                "PURE_2D execution requires a registered input slicer for "
                f"{type(value).__name__}."
            )
        return slicer

    def supports(self, value: Any) -> bool:
        accepted_types = self.accepted_value_types()
        return bool(accepted_types) and isinstance(value, accepted_types)

    @abstractmethod
    def slice_value(self, value: Any, memory_type: str) -> tuple[Any, ...]:
        """Return nominal per-slice values for one PURE_2D input."""

    @abstractmethod
    def is_single_plane_value(self, value: Any) -> bool:
        """Return whether this value should bypass slice/restack execution."""


class NumPyPure2DInputSlicer(Pure2DInputSlicer):
    """Treat an unannotated ndarray as one image plane."""

    value_type = np.ndarray

    def is_single_plane_value(self, value: np.ndarray) -> bool:
        del value
        return True

    def slice_value(self, value: np.ndarray, memory_type: str) -> tuple[Any, ...]:
        del memory_type
        return (value,)


class ImagePayloadPure2DInputSlicer(Pure2DInputSlicer):
    """Slice image payloads while preserving per-slice image context."""

    value_type = None

    def is_single_plane_value(self, value: Any) -> bool:
        return value.metadata.plane_axis.leading_plane_dimensions == 0

    def slice_value(self, value: Any, memory_type: str) -> tuple[Any, ...]:
        data = value.data
        if self.is_single_plane_value(value):
            return (value,)
        metadata = value.metadata
        slices = unstack_runtime_slices(
            data,
            memory_type,
            unplanned_device(memory_type),
            expected_count=metadata.source_provenance.source_plane_count or None,
        )
        return tuple(
            value.slice_payload(slice_data, slice_index)
            for slice_index, slice_data in enumerate(slices)
        )


class ProducedImageStackPure2DInputSlicer(ImagePayloadPure2DInputSlicer):
    """Project literal image leaves through their existing declared axis owner."""

    value_type = ProducedImageStack

    def slice_value(self, value: ProducedImageStack, memory_type: str) -> tuple[Any, ...]:
        del memory_type
        return tuple(
            RuntimeSliceProjection.value_for_slice(
                value,
                RuntimePlaneAxisValueProjection.from_selected_plane(
                    axis=value.plane_axis,
                    source_aliases=value.metadata.source_image_names,
                    plane_index=index,
                    axis_size=len(value.slices),
                ),
            )
            for index in range(len(value.slices))
        )


class MaskedImagePayloadPure2DInputSlicer(ImagePayloadPure2DInputSlicer):
    """Register masked image payloads for PURE_2D input slicing."""

    value_type = MaskedImagePayload


class PlainImagePayloadPure2DInputSlicer(ImagePayloadPure2DInputSlicer):
    """Slice bare pixels wrapped at the boundary like any image payload."""

    value_type = PlainImagePayload


class ImageMetadataPayloadPure2DInputSlicer(ImagePayloadPure2DInputSlicer):
    """Register image metadata payloads for PURE_2D input slicing."""

    value_type = ImageMetadataPayload


class Pure2DAuxiliaryOutputAggregator(
    Pure2DRegisteredStrategyFamily,
    metaclass=AutoRegisterMeta,
):
    """Aggregate one auxiliary PURE_2D output position across slices."""

    __registry_key__ = PURE2D_VALUE_TYPE_REGISTRY_KEY
    __registry__: ClassVar[dict[Any, type[Pure2DAuxiliaryOutputAggregator]]] = {}

    @classmethod
    def family_root(cls) -> type[Pure2DAuxiliaryOutputAggregator]:
        return Pure2DAuxiliaryOutputAggregator

    @classmethod
    def aggregate(
        cls,
        values: list[Any],
        memory_type: str,
        *,
        plane_axis: type[RuntimePlaneAxis] = RuntimeSlicePlaneAxis,
    ) -> Any:
        if not values:
            raise ValueError("PURE_2D auxiliary aggregation requires output values.")
        aggregator = cls.nearest_registered_strategy(
            Pure2DAuxiliaryOutputAggregator,
            supports=lambda strategy: strategy.supports(values),
            distance=lambda strategy: strategy.type_distance(values),
        )
        if aggregator is not None:
            return aggregator.aggregate_values(
                values,
                memory_type,
                plane_axis=plane_axis,
            )
        if len(values) == 1:
            return values[0]
        raise TypeError(
            "PURE_2D auxiliary outputs spanning multiple slices require a "
            "registered nominal aggregator, got "
            f"{type(values[0]).__name__}."
        )

    def supports(self, values: list[Any]) -> bool:
        accepted_types = self.accepted_value_types()
        return bool(accepted_types) and all(
            isinstance(value, accepted_types) for value in values
        )

    def owns_mixed_values(self, values: list[Any]) -> bool:
        return False

    def type_distance(self, values: list[Any]) -> int:
        declared_types = self.accepted_value_types()
        if not declared_types:
            return len(object.__mro__)
        return max(
            min(
                type(value).mro().index(declared_type)
                for declared_type in declared_types
                if isinstance(value, declared_type)
            )
            for value in values
        )

    @abstractmethod
    def aggregate_values(
        self,
        values: list[Any],
        memory_type: str,
        *,
        plane_axis: type[RuntimePlaneAxis],
    ) -> Any:
        """Aggregate compatible per-slice auxiliary values."""


class SpatialGridPure2DOutputAggregator(Pure2DAuxiliaryOutputAggregator):
    """Preserve one declared spatial grid for each PURE_2D runtime slice."""

    value_type = SpatialGrid

    def aggregate_values(
        self,
        values: list[Any],
        memory_type: str,
        *,
        plane_axis: type[RuntimePlaneAxis],
    ) -> RuntimeSliceAlignedValues[SpatialGrid]:
        del memory_type, plane_axis
        return RuntimeSliceAlignedValues(tuple(values))


class AlignedImageStackPure2DOutputAggregator(Pure2DAuxiliaryOutputAggregator):
    """Transpose aligned image surfaces into declared output-plane stacks."""

    value_type = AlignedImageStack

    def aggregate_values(
        self,
        values: list[Any],
        memory_type: str,
        *,
        plane_axis: type[RuntimePlaneAxis],
    ) -> AlignedImageStack:
        aligned_values = tuple(values)
        first = aligned_values[0]
        output_count = len(first.slices)
        if any(len(value.slices) != output_count for value in aligned_values):
            raise ValueError(
                "Aligned main outputs must expose the same image surface count "
                "across every PURE_2D slice."
            )
        return first.with_slices(
            tuple(
                Pure2DAuxiliaryOutputAggregator.aggregate(
                    [value.slices[index] for value in aligned_values],
                    memory_type,
                    plane_axis=plane_axis,
                )
                for index in range(output_count)
            )
        )


class RuntimeArrayPure2DAuxiliaryOutputAggregator(Pure2DAuxiliaryOutputAggregator):
    """Stack nominal runtime array payloads through their concrete array data."""

    value_type = None
    include_in_family = True

    def supports(self, values: list[Any]) -> bool:
        return super().supports(values) or self.owns_mixed_values(values)

    def owns_mixed_values(self, values: list[Any]) -> bool:
        accepted_types = self.accepted_value_types()
        return (
            bool(accepted_types)
            and any(isinstance(value, accepted_types) for value in values)
            and all(self._accepts_mixed_value(value) for value in values)
        )

    def type_distance(self, values: list[Any]) -> int:
        if super().supports(values):
            return super().type_distance(values)
        if self.owns_mixed_values(values):
            return 0
        return super().type_distance(values)

    def _accepts_mixed_value(self, value: Any) -> bool:
        return isinstance(value, np.ndarray)

    def aggregate_values(
        self,
        values: list[Any],
        memory_type: str,
        *,
        plane_axis: type[RuntimePlaneAxis],
    ) -> Any:
        del values, memory_type, plane_axis
        raise NotImplementedError(
            "Concrete runtime-array aggregators must implement aggregate_values."
        )

    def stack_array_slices(self, values: list[Any], memory_type: str) -> Any:
        """Stack an explicitly collected dense runtime-slice sequence."""

        return stack_runtime_slices(values, memory_type, unplanned_device(memory_type))


class ImagePayloadSliceStackAggregatorMixin:
    """Aggregate PURE_2D slices through ImagePayloadSliceStack."""

    def aggregate_values(
        self,
        values: list[Any],
        memory_type: str,
        *,
        plane_axis: type[RuntimePlaneAxis],
    ) -> Any:
        return ImagePayloadSliceStack.from_output_slices(
            values, memory_type=memory_type, plane_axis=plane_axis,
        )


class ImagePayloadPure2DAuxiliaryOutputAggregator(
    ImagePayloadSliceStackAggregatorMixin,
    RuntimeArrayPure2DAuxiliaryOutputAggregator,
):
    """Stack image payload slices and reattach composed runtime image context."""

    value_type = ImagePayload

    def _accepts_mixed_value(self, value: Any) -> bool:
        accepted_types = self.accepted_value_types()
        return (
            bool(accepted_types) and isinstance(value, accepted_types)
        ) or super()._accepts_mixed_value(value)


class MaskedImagePayloadPure2DAuxiliaryOutputAggregator(
    ImagePayloadPure2DAuxiliaryOutputAggregator
):
    """Register masked image payloads for PURE_2D auxiliary aggregation."""

    value_type = MaskedImagePayload


class ImageMetadataPayloadPure2DAuxiliaryOutputAggregator(
    ImagePayloadPure2DAuxiliaryOutputAggregator
):
    """Register image metadata payloads for PURE_2D auxiliary aggregation."""

    value_type = ImageMetadataPayload


class ObjectLabelPayloadPure2DAuxiliaryOutputAggregator(
    RuntimeArrayPure2DAuxiliaryOutputAggregator
):
    """Delegate object-label slice aggregation to the runtime-value authority."""

    value_type = ObjectLabelPayload

    def _accepts_mixed_value(self, value: Any) -> bool:
        return isinstance(value, self.value_type)

    def aggregate_values(
        self,
        values: list[Any],
        memory_type: str,
        *,
        plane_axis: type[RuntimePlaneAxis],
    ) -> Any:
        return ObjectLabelPure2DSliceAggregator.aggregate(
            values,
            memory_type,
            plane_axis=plane_axis,
        )


class ObjectLabelSetPure2DAuxiliaryOutputAggregator(
    ObjectLabelPayloadPure2DAuxiliaryOutputAggregator
):
    """Register native object-label values for PURE_2D auxiliary aggregation."""

    value_type = ObjectLabelSet


class NumPyPure2DAuxiliaryOutputAggregator(
    ImagePayloadSliceStackAggregatorMixin,
    Pure2DAuxiliaryOutputAggregator,
):
    """Stack ndarray outputs from an explicitly declared PURE_2D slice batch."""

    value_type = np.ndarray


class ColumnarRowsPure2DAuxiliaryOutputAggregator(Pure2DAuxiliaryOutputAggregator):
    """Stamp nominal columnar measurement rows with their PURE_2D slice identity."""

    value_type = ColumnarRows

    def aggregate_values(
        self,
        values: list[Any],
        memory_type: str,
        *,
        plane_axis: type[RuntimePlaneAxis],
    ) -> ColumnarRows:
        del memory_type, plane_axis
        if len(values) == 1:
            return self.slice_projected_rows(values[0], 0)
        return ConcatenatedColumnarRows(
            tuple(
                self.slice_projected_rows(value, slice_index)
                for slice_index, value in enumerate(values)
            )
        )

    @staticmethod
    def slice_projected_rows(rows: ColumnarRows, slice_index: int) -> ColumnarRows:
        if not isinstance(rows, ColumnarRows):
            raise TypeError(
                "ColumnarRowsPure2DAuxiliaryOutputAggregator requires ColumnarRows, "
                f"got {type(rows).__name__}."
            )
        projected_rows = MeasurementRowsAxisProjection.from_rows(
            rows
        ).project_runtime_slice_index(slice_index)
        if not isinstance(projected_rows, ColumnarRows):
            raise TypeError(
                "ColumnarRows axis projection must return ColumnarRows, got "
                f"{type(projected_rows).__name__}."
            )
        return projected_rows


class FlatSequencePure2DAuxiliaryOutputAggregator(Pure2DAuxiliaryOutputAggregator):
    """Concatenate explicitly sequence-valued tuple/list auxiliary outputs."""

    value_type = None

    def supports(self, values: list[Any]) -> bool:
        return super().supports(values) and not any(
            is_array_payload(item) or ColumnarRows.matches_value(item)
            for value in values
            for item in value
        )

    def aggregate_values(
        self,
        values: list[Any],
        memory_type: str,
        *,
        plane_axis: type[RuntimePlaneAxis],
    ) -> Any:
        del memory_type, plane_axis
        flattened: list[Any] = []
        for value in values:
            flattened.extend(value)
        return flattened


class ListPure2DAuxiliaryOutputAggregator(FlatSequencePure2DAuxiliaryOutputAggregator):
    """Register list auxiliary outputs for PURE_2D sequence aggregation."""

    value_type = list


class TuplePure2DAuxiliaryOutputAggregator(FlatSequencePure2DAuxiliaryOutputAggregator):
    """Register tuple auxiliary outputs for PURE_2D sequence aggregation."""

    value_type = tuple
