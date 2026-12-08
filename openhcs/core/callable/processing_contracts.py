"""Processing contracts: how one callable executes over an image stack.

A contract is a nominal class in the ``ProcessingContract`` family; its
``execute`` owns the algorithm, written over a ``ContractCall`` that supplies
the invocation environment (library registry wrappers, CellProfiler modules).
The plane slicers, slice-output aggregators and the callable invocation
policy used by those algorithms live here too.
"""
from __future__ import annotations

from openhcs.core.callable.callable_contract import (
    CallableContract,
    ProcessingContractBase,
)

import inspect
from abc import ABC, abstractmethod
from collections.abc import Callable, Iterable, Mapping, MutableMapping
from dataclasses import dataclass, field
from functools import lru_cache
from typing import Any, ClassVar

import numpy as np
from arraybridge import SliceBySliceRuntimeParameter, detect_memory_type
from metaclass_registry import AutoRegisterMeta
from python_introspect import RuntimeParameterDeclarationABC

from openhcs.core.callable.object_label_execution_modes import ObjectLabelInputExecutionMode
from openhcs._registry import KeyedAutoRegistry
from openhcs.core.payload.aligned_image_payload import (
    AlignedImageStack,
    ImagePayloadSliceStack,
    PlaneSliceStackFields,
    ProducedImageStack,
    aligned_image_stack_kwargs,
)
from openhcs.core.measurements.measurement_row_materialization import (
    ConcatenatedColumnarRows,
    MeasurementRowsAxisProjection,
)
from openhcs.core.payload.runtime_slice_memory import (
    stack_runtime_slices,
    unplanned_device,
    unstack_runtime_slices,
)
from openhcs.core.payload.runtime_array_values import (
    RuntimeArrayPayload,
    is_array_payload,
)


from openhcs.core.payload.runtime_image_values import (
    ImageMetadataPayload,
    ImagePayload,
    MaskedImagePayload,
    PlainImagePayload,
    RuntimeSliceProjectionDeclarationError,
    as_runtime_value,
    owned_runtime_value,
)
from openhcs.core.object_labels.runtime_object_label_aggregation import (
    ObjectLabelPure2DSliceAggregator,
)
from openhcs.core.object_labels.runtime_object_labels import ObjectLabelPayload, ObjectLabelSet
from openhcs.core.payload.runtime_output_matching import (
    RuntimeOutputBundle,
    runtime_output_tuple,
)
from openhcs.core.payload.runtime_plane_projection import RuntimePlaneAxis, RuntimePlaneAxisValueProjection, RuntimeSlicePlaneAxis
from openhcs.core.payload.runtime_slice_alignment import RuntimeSliceAlignedValues
from openhcs.core.payload.runtime_slice_projection import RuntimeSliceProjection
from openhcs.core.measurements.runtime_spatial_grid import SpatialGrid
from openhcs.core.payload.runtime_tabular_values import ColumnarRows
from openhcs.core.callable.variable_component_stack_requirement import AlwaysRequiresVariableComponentStack, SemanticControlVariableComponentStackRequirement
from openhcs.core.callable.callable_contract import CallableDeclaration
from openhcs.core.callable.function_contract_metadata import FunctionContractAttribute


PURE2D_VALUE_TYPE_REGISTRY_KEY = "value_type"


# ---------------------------------------------------------------------------
# Callable invocation policy
# ---------------------------------------------------------------------------


class RuntimeCallableView(ABC):
    """Which callable object a runtime invocation calls."""

    @classmethod
    @abstractmethod
    def resolve(cls, func: Callable[..., Any]) -> Callable[..., Any]:
        """Return the callable object selected by this view."""


class DecoratedCallableView(RuntimeCallableView):
    """Call the decorated callable as given."""

    @classmethod
    def resolve(cls, func: Callable[..., Any]) -> Callable[..., Any]:
        return func


class RawCallableView(RuntimeCallableView):
    """Call the raw runtime callable behind the decorated one."""

    @classmethod
    def resolve(cls, func: Callable[..., Any]) -> Callable[..., Any]:

        return CallableContract.from_callable(func).resolve_raw_runtime_callable()


class RuntimeInvocationKwargPolicy(ABC):
    """Which keyword arguments a runtime invocation passes."""

    @classmethod
    @abstractmethod
    def accepted_kwargs(
        cls,
        func: Callable[..., Any],
        kwargs: Mapping[str, Any],
        *,
        signature: inspect.Signature | None = None,
    ) -> dict[str, Any]:
        """Return kwargs accepted by ``func`` under this policy."""


class PassThroughKwargs(RuntimeInvocationKwargPolicy):
    """Pass every keyword argument."""

    @classmethod
    def accepted_kwargs(
        cls,
        func: Callable[..., Any],
        kwargs: Mapping[str, Any],
        *,
        signature: inspect.Signature | None = None,
    ) -> dict[str, Any]:
        del func, signature
        return dict(kwargs)


class SignatureFilteredKwargs(RuntimeInvocationKwargPolicy):
    """Pass only the keyword arguments the callable's signature declares."""

    @classmethod
    def accepted_kwargs(
        cls,
        func: Callable[..., Any],
        kwargs: Mapping[str, Any],
        *,
        signature: inspect.Signature | None = None,
    ) -> dict[str, Any]:

        parameters = (
            CallableDeclaration.callable_signature(func) if signature is None else signature
        ).parameters
        if any(
            parameter.kind is inspect.Parameter.VAR_KEYWORD
            for parameter in parameters.values()
        ):
            return dict(kwargs)
        return {name: value for name, value in kwargs.items() if name in parameters}


@dataclass(frozen=True)
class RuntimeCallableInvocation:
    """Typed runtime invocation boundary for processing-contract callables."""

    func: Callable[..., Any]
    args: tuple[Any, ...] = ()
    kwargs: Mapping[str, Any] = field(default_factory=dict)
    callable_view: type[RuntimeCallableView] = DecoratedCallableView
    kwarg_policy: type[RuntimeInvocationKwargPolicy] = PassThroughKwargs
    signature: inspect.Signature | None = None

    def call(self) -> Any:
        target = self.callable_view.resolve(self.func)
        return target(
            *self.args,
            **self.kwarg_policy.accepted_kwargs(
                target, self.kwargs, signature=self.signature
            ),
        )


@dataclass(frozen=True)
class RuntimeCallablePolicy:
    """Reusable runtime callable invocation semantics."""

    callable_view: type[RuntimeCallableView] = DecoratedCallableView
    kwarg_policy: type[RuntimeInvocationKwargPolicy] = PassThroughKwargs

    def contract_invocation(
        self,
        contract: CallableContract,
        func: Callable[..., Any],
        image: Any,
        kwargs: Mapping[str, Any],
    ) -> RuntimeCallableInvocation:
        """Bind the prepared main-image carrier and actual raw execution ABI."""
        return self.invocation(
            func,
            (contract.raw_main_flow_call_argument(image),),
            kwargs,
            signature=contract.raw_runtime_signature,
        )

    def invocation(
        self,
        func: Callable[..., Any],
        args: tuple[Any, ...],
        kwargs: Mapping[str, Any],
        *,
        signature: inspect.Signature | None = None,
    ) -> RuntimeCallableInvocation:
        return RuntimeCallableInvocation(
            func=func,
            args=args,
            kwargs=kwargs,
            callable_view=self.callable_view,
            kwarg_policy=self.kwarg_policy,
            signature=signature,
        )


@dataclass(frozen=True)
class Pure2DSliceResultBatch:
    """Typed decomposition of per-slice PURE_2D outputs."""

    main_outputs: list[Any]
    auxiliary_groups: tuple[list[Any], ...] = ()

    @classmethod
    def from_results(cls, results: Iterable[Any]) -> Pure2DSliceResultBatch:
        collected = [runtime_output_tuple(result) for result in results]
        if not collected:
            raise ValueError("PURE_2D execution cannot aggregate zero slice results.")

        first_result = collected[0]
        if not isinstance(first_result, tuple):
            return cls(main_outputs=collected)

        tuple_length = len(first_result)
        if tuple_length == 0:
            raise ValueError("PURE_2D slice result tuples cannot be empty.")

        main_outputs: list[Any] = []
        auxiliary_groups = [list() for _ in range(tuple_length - 1)]
        for result in collected:
            if not isinstance(result, tuple):
                raise TypeError(
                    "PURE_2D execution cannot mix tuple and non-tuple slice results."
                )
            if len(result) != tuple_length:
                raise ValueError(
                    "PURE_2D execution requires all tuple slice results to have the "
                    "same arity."
                )
            main_outputs.append(result[0])
            for index, value in enumerate(result[1:]):
                auxiliary_groups[index].append(value)

        return cls(main_outputs=main_outputs, auxiliary_groups=tuple(auxiliary_groups))


def contextualize_main_image_output(source_image: object, result: object) -> Any:
    """Preserve source image context when plain array callables return plain arrays."""
    if isinstance(result, RuntimeOutputBundle):
        return result
    if isinstance(result, tuple):
        if not result:
            return result
        return (
            contextualize_main_image_output(source_image, result[0]),
            *result[1:],
        )
    if isinstance(result, RuntimeArrayPayload):
        return result
    if not isinstance(result, np.ndarray):
        return result
    source_image = owned_runtime_value(source_image)
    return source_image.wrap_raw_output(result)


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


# ---------------------------------------------------------------------------
# The contract family
# ---------------------------------------------------------------------------


@dataclass(kw_only=True, slots=True)
class PlaneSplit(PlaneSliceStackFields):
    """A main-flow value split into the planes of its declared plane axis."""

    kwargs: dict[str, Any]
    source_aliases: tuple[str, ...] = ()


class ContractCall(ABC):
    """The environment one processing-contract invocation runs in.

    A contract's ``execute`` is written over these primitives; an environment
    (library registry wrappers, CellProfiler modules) decides how the callable
    is bound and how a value splits into planes, never which contract runs.
    """

    func: Callable[..., Any]
    plane_projection: RuntimePlaneAxisValueProjection | None = None

    @property
    @abstractmethod
    def callable_contract(self) -> CallableContract:
        """The compiled callable contract of ``func``."""

    @property
    @abstractmethod
    def parameters(self) -> Mapping[str, inspect.Parameter]:
        """Parameters whose defaults select semantic controls."""

    @property
    def signature(self) -> inspect.Signature | None:
        """Signature batch requests read callable defaults from."""
        return None

    @property
    def batch_executors(self) -> Mapping[Any, Callable[..., Any]]:
        """Batch executors the callable declares."""
        return self.callable_contract.runtime_batch_executors

    @abstractmethod
    def invoke(
        self,
        value: Any,
        kwargs: Mapping[str, Any],
        *,
        func: Callable[..., Any] | None = None,
    ) -> Any:
        """Call once with the main flow bound to the callable's ABI."""

    @abstractmethod
    def invoke_unbound(self, value: Any, kwargs: Mapping[str, Any]) -> Any:
        """Call once with the value as the stack holds it."""

    def full_stack_inputs(
        self, image: Any, kwargs: Mapping[str, Any],
    ) -> tuple[Any, Mapping[str, Any]]:
        """Return the image and kwargs a whole-stack call receives."""
        return image, kwargs

    def validate_full_stack_kwargs(
        self, contract: type[ProcessingContract], kwargs: Mapping[str, Any],
    ) -> None:
        """Reject whole-stack kwargs this environment cannot hand ``contract``."""

    def whole_output(self, image: Any, result: Any) -> Any:
        """Return one unsplit call's output in this environment."""
        return result

    def stack_reduction_output(self, result: Any) -> Any:
        """Return a stack-reducing call's output in this environment."""
        return result

    @abstractmethod
    def plane_split(self, image: Any, kwargs: Mapping[str, Any]) -> PlaneSplit | None:
        """Split the image into planes, or ``None`` to call it unsplit."""

    def unsplit(self, image: Any, kwargs: Mapping[str, Any]) -> Any:
        """Call a per-plane callable once on a value that does not split."""
        return self.whole_output(image, self.invoke(image, kwargs))

    @abstractmethod
    def slice_kwargs(
        self,
        split: PlaneSplit,
        kwargs: Mapping[str, Any],
        slice_index: int,
        slice_count: int,
    ) -> Mapping[str, Any]:
        """Project kwargs onto one plane of ``split``."""

    @abstractmethod
    def aggregate_slices(
        self, split: PlaneSplit, batch: Pure2DSliceResultBatch,
    ) -> Any:
        """Restack per-plane results."""


class CallableContractContractCall(ContractCall):
    """Shared callable_contract override beneath ContractCall."""

    @property
    def callable_contract(self) -> CallableContract:
        return self._callable_contract


@dataclass(frozen=True)
class ContractProbe:
    """How a callable behaved on a stack probe and on a plane probe."""

    works_on_stack: bool
    works_on_plane: bool
    stack_result_rank: int | None
    spatial_rank: int


class ProcessingContract(ProcessingContractBase, KeyedAutoRegistry, registry_key="key"):
    """How one callable executes over its main-flow image stack."""

    @classmethod
    def validate_aligned_stack_slices(
        cls, owner: str, image: AlignedImageStack
    ) -> None:
        """Validate aligned-stack slice axes before per-slice execution."""
        del owner, image

    @classmethod
    def execute_aligned_stack(cls, call: ContractCall, image: Any, kwargs: dict[str, Any]) -> Any:
        from openhcs.core.callable.runtime_batch_contracts import (
            Pure2DSliceBatchExecutor,
            RuntimePure2DSliceBatchRequest,
        )

        callable_contract = call.callable_contract
        owner = (
            f"Callable {callable_contract.module_name!r}/"
            f"{callable_contract.function_name!r}"
        )
        if not isinstance(image, AlignedImageStack):
            raise TypeError(
                f"{owner} requires AlignedImageStack for aligned multi-image "
                f"stack execution, got {type(image).__name__}."
            )
        projection = call.plane_projection
        if projection is None:
            raise RuntimeSliceProjectionDeclarationError(
                f"{owner} requires a compiled runtime-slice projection for "
                "aligned multi-image stack execution."
            )
        projection.axis.require_runtime_slices(
            f"{owner} aligned image execution requires "
            f"RuntimeSlicePlaneAxis, got {projection.axis!r}.",
            error=RuntimeSliceProjectionDeclarationError,
        )
        projection.require_complete_axis(
            message=(
                f"{owner} received an AlignedImageStack after the compiled "
                "runtime-slice projection already selected plane {plane_index}."
            ),
            error=RuntimeSliceProjectionDeclarationError,
        )
        if projection.axis_size != len(image.slices):
            raise RuntimeSliceProjectionDeclarationError(
                f"{owner} aligned image cardinality conflicts with its compiled "
                f"runtime-slice projection: {len(image.slices)} != "
                f"{projection.axis_size}."
            )
        cls.validate_aligned_stack_slices(owner, image)

        def execute_aligned_stack_slice(
            slice_func, slice_payload, slice_kwargs, slice_index, slice_count,
        ):
            return call.invoke(
                slice_payload,
                aligned_image_stack_kwargs(
                    slice_kwargs,
                    slice_index,
                    slice_count,
                    reference_payload=slice_payload,
                ),
                func=slice_func,
            )

        slice_results = Pure2DSliceBatchExecutor.from_executors(call.batch_executors)(
            RuntimePure2DSliceBatchRequest(
                func=call.func,
                slices_2d=tuple(
                    RuntimeSliceProjection.value_for_slice(
                        image,
                        projection.selected_plane(slice_index),
                    )
                    for slice_index in range(projection.axis_size)
                ),
                kwargs=kwargs,
                execute_slice=execute_aligned_stack_slice,
                signature=call.signature,
            )
        )
        result_batch = Pure2DSliceResultBatch.from_results(slice_results)
        canonical_specs = callable_contract.canonical_return_output_specs.specs
        trailing_specs = callable_contract.trailing_return_output_specs.specs
        function_name = callable_contract.function_name
        if len(result_batch.auxiliary_groups) != len(trailing_specs):
            raise ValueError(
                f"{function_name} returned "
                f"{len(result_batch.auxiliary_groups)} trailing output position(s); "
                f"the compiled CallableContract declares {len(trailing_specs)}."
            )
        memory_type = detect_memory_type(image.slices[0].data)
        if canonical_specs:
            if all(
                ImagePayload.of(output).is_aligned_image_stack
                for output in result_batch.main_outputs
            ):
                aligned_main_output = Pure2DAuxiliaryOutputAggregator.aggregate(
                    result_batch.main_outputs,
                    memory_type,
                    plane_axis=RuntimeSlicePlaneAxis,
                )
                if not isinstance(aligned_main_output, AlignedImageStack):
                    raise TypeError(
                        f"{function_name} must preserve aligned canonical image "
                        "outputs as AlignedImageStack, got "
                        f"{type(aligned_main_output).__name__}."
                    )
                if len(aligned_main_output.slices) != len(canonical_specs):
                    raise ValueError(
                        f"{function_name} produced "
                        f"{len(aligned_main_output.slices)} aligned main-flow "
                        f"value(s) for {len(canonical_specs)} declared output "
                        "spec(s)."
                    )
                stacked_main_output = (
                    aligned_main_output.slices[0]
                    if len(canonical_specs) == 1
                    else aligned_main_output
                )
            elif len(canonical_specs) == 1:
                stacked_main_output = Pure2DAuxiliaryOutputAggregator.aggregate(
                    result_batch.main_outputs,
                    memory_type,
                    plane_axis=RuntimeSlicePlaneAxis,
                )
            elif len(canonical_specs) == len(result_batch.main_outputs):
                stacked_main_output = AlignedImageStack(
                    tuple(result_batch.main_outputs)
                )
            else:
                raise ValueError(
                    f"{function_name} produced "
                    f"{len(result_batch.main_outputs)} aligned main-flow value(s) "
                    f"for {len(canonical_specs)} declared output spec(s)."
                )
            if len(canonical_specs) > 1 and not isinstance(
                stacked_main_output, AlignedImageStack
            ):
                raise TypeError(
                    f"{function_name} must aggregate multiple declared canonical "
                    "image outputs into AlignedImageStack, got "
                    f"{type(stacked_main_output).__name__}."
                )
        else:
            stacked_main_output = RuntimeSliceAlignedValues(
                slices=tuple(result_batch.main_outputs)
            )
        if not result_batch.auxiliary_groups:
            return stacked_main_output
        return (
            stacked_main_output,
            *(
                Pure2DAuxiliaryOutputAggregator.aggregate(
                    values,
                    memory_type,
                    plane_axis=RuntimeSlicePlaneAxis,
                )
                for values in result_batch.auxiliary_groups
            ),
        )
    collapses_input_plane_axis: ClassVar[bool] = False

    @classmethod
    def for_key(cls, key: str) -> type[ProcessingContract]:
        """Return the contract a boundary spelling names."""
        try:
            return cls.__registry__[key]
        except KeyError as exc:
            raise ValueError(
                f"Unknown processing contract {key!r}; declared: "
                f"{tuple(cls.__registry__)!r}."
            ) from exc

    @classmethod
    def for_probe(cls, probe: ContractProbe) -> type[ProcessingContract] | None:
        """Return the contract whose declaration explains a probe outcome."""
        explaining = tuple(
            contract for contract in cls.__registry__.values()
            if contract.explains_probe(probe)
        )
        if len(explaining) > 1:
            raise AssertionError(
                f"Processing contracts {explaining!r} all explain {probe!r}."
            )
        return explaining[0] if explaining else None

    @classmethod
    def semantic_control_parameter_types(
        cls,
    ) -> tuple[type[RuntimeParameterDeclarationABC], ...]:
        """Return semantic controls declared by any contract in the family."""
        return tuple(
            dict.fromkeys(
                parameter_type
                for contract in ProcessingContract.__registry__.values()
                for parameter_type in contract.runtime_parameter_types()
                if parameter_type.is_semantic_control
            )
        )

    @classmethod
    @abstractmethod
    def explains_probe(cls, probe: ContractProbe) -> bool:
        """Whether a callable that behaved like ``probe`` follows this contract."""

    @classmethod
    def supports_measurement_image_batch(
        cls, request: RuntimeBatchInvocationRequest,
    ) -> bool:
        """Whether the request already occupies this callable's image domain."""
        return True

    @classmethod
    def runtime_parameter_types(
        cls,
    ) -> tuple[type[RuntimeParameterDeclarationABC], ...]:
        """Return runtime control parameter declarations owned by this contract."""
        return ()

    @classmethod
    def injected_runtime_parameter_types(
        cls,
    ) -> tuple[type[RuntimeParameterDeclarationABC], ...]:
        """Return contract controls that belong on the public wrapper signature."""
        return ()

    @classmethod
    def execution_parameter_names(cls) -> frozenset[str]:
        """Runtime controls that should remain present for contract execution."""
        return frozenset(
            parameter_type.require_parameter_name()
            for parameter_type in cls.runtime_parameter_types()
            if parameter_type.preserve_for_execution
        )

    @classmethod
    def injected_semantic_control_parameter_names(cls) -> frozenset[str]:
        """Semantic controls that this contract may inject into public callables."""
        return frozenset(
            parameter_type.require_parameter_name()
            for parameter_type in cls.injected_runtime_parameter_types()
            if parameter_type.is_semantic_control
        )

    @classmethod
    def main_flow_output_source_payload(cls, source_payload: Any) -> Any:
        """Return source context projected through this contract's output domain."""
        return source_payload

    @classmethod
    def main_flow_call_argument(
        cls, callable_contract: CallableContract, source_payload: Any,
    ) -> Any:
        """Expose the raw ABI when this contract needs no earlier plane slicing."""
        return callable_contract.runtime_main_flow_call_argument(source_payload)

    @classmethod
    def consume_semantic_controls(
        cls,
        kwargs: MutableMapping[str, Any],
        *,
        func: Callable[..., Any] | None = None,
        parameters: Mapping[str, inspect.Parameter] | None = None,
    ) -> dict[str, Any]:
        """Consume and return semantic selectors owned by this contract."""
        if parameters is None:

            parameters = (
                {} if func is None
                else CallableDeclaration.callable_signature(func).parameters
            )
        values: dict[str, Any] = {}
        for parameter_type in cls.runtime_parameter_types():
            if not parameter_type.is_semantic_control:
                continue
            name = parameter_type.require_parameter_name()
            if name in kwargs:
                values[name] = kwargs.pop(name)
                continue
            parameter = parameters.get(name)
            if (
                parameter is not None
                and parameter.default is not inspect.Parameter.empty
            ):
                values[name] = parameter.default
                continue
            values[name] = parameter_type.validated_parameter().default
        return values

    @classmethod
    def variable_component_stack_requirement(
        cls,
    ) -> VariableComponentStackRequirement | None:
        """Return the stack-axis requirement this contract declares."""
        return None

    @classmethod
    @abstractmethod
    def execute(
        cls, call: ContractCall, image: Any, kwargs: dict[str, Any],
    ) -> Any:
        """Execute ``call.func`` on ``image`` under this contract."""

    @classmethod
    def execute_whole_stack(
        cls, call: ContractCall, image: Any, kwargs: dict[str, Any],
    ) -> Any:
        """Call once on the whole stack."""
        projected_image, projected_kwargs = call.full_stack_inputs(image, kwargs)
        call.validate_full_stack_kwargs(cls, projected_kwargs)
        return call.whole_output(image, call.invoke(projected_image, projected_kwargs))

    @classmethod
    def validate_full_stack_kwargs(cls, kwargs, owner) -> None:
        pass


class WholeStackInputContract(ProcessingContract):
    """A contract whose callable needs a real stack along the variable axes."""

    @classmethod
    def variable_component_stack_requirement(
        cls,
    ) -> VariableComponentStackRequirement:
        return AlwaysRequiresVariableComponentStack()


class Pure3DContract(WholeStackInputContract):
    """Execute a callable once with full image-domain semantics."""

    key = "pure_3d"

    @classmethod
    def validate_aligned_stack_slices(
        cls, owner: str, image: AlignedImageStack
    ) -> None:
        slice_plane_axes = tuple(
            slice_payload.metadata.plane_axis for slice_payload in image.slices
        )
        if not all(
            plane_axis.one_plane_per_source_binding
            for plane_axis in slice_plane_axes
        ):
            raise ValueError(
                f"{owner} with whole-stack contract {cls.key!r} requires "
                "every aligned image slice to declare "
                f"SourceBindingPlaneAxis; got {slice_plane_axes!r}."
            )

    @classmethod
    def explains_probe(cls, probe: ContractProbe) -> bool:
        return probe.works_on_stack and not probe.works_on_plane

    @classmethod
    def execute(cls, call: ContractCall, image: Any, kwargs: dict[str, Any]) -> Any:
        return cls.execute_whole_stack(call, image, kwargs)

    @classmethod
    def validate_full_stack_kwargs(cls, kwargs, owner) -> None:
        aligned_names = tuple((name for name, value in kwargs.items() if isinstance(value, RuntimeSliceAlignedValues)))
        if aligned_names:
            raise ValueError(f'{owner._owner} has whole-stack contract {cls.key!r} but received runtime-slice-aligned kwargs {list(aligned_names)}. Whole-stack callables consume whole-stack values; bind object-label special inputs as dense stack arrays or use a plane-local processing contract.')


class Pure2DContract(ProcessingContract):
    """Execute a callable on each plane of the declared plane axis."""

    key = "pure_2d"

    @classmethod
    def explains_probe(cls, probe: ContractProbe) -> bool:
        return probe.works_on_plane and not probe.works_on_stack

    @classmethod
    def supports_measurement_image_batch(
        cls, request: RuntimeBatchInvocationRequest,
    ) -> bool:
        """Leave preserved per-plane domains to the plane slicer."""
        return request.execution_mode.supports_pure2d_measurement_image_batch(request)

    @classmethod
    def main_flow_call_argument(
        cls, callable_contract: CallableContract, source_payload: Any,
    ) -> Any:
        """Retain plane context only for the declared contract execution wrapper."""
        for _raw_func in callable_contract.raw_processing_function_presence:
            return source_payload
        return super().main_flow_call_argument(
            callable_contract, source_payload
        )

    @classmethod
    def execute(cls, call: ContractCall, image: Any, kwargs: dict[str, Any]) -> Any:
        return cls.execute_per_plane(call, image, kwargs)

    @classmethod
    def execute_per_plane(
        cls, call: ContractCall, image: Any, kwargs: dict[str, Any],
    ) -> Any:
        """Call once per plane and restack the results."""
        from openhcs.core.callable.runtime_batch_contracts import Pure2DSliceBatchExecutor, RuntimePure2DSliceBatchRequest

        split = call.plane_split(image, kwargs)
        if split is None:
            return call.unsplit(image, kwargs)

        def execute_slice(
            slice_func: Callable[..., Any],
            slice_value: Any,
            slice_kwargs: Mapping[str, Any],
            slice_index: int,
            slice_count: int,
        ) -> Any:
            return contextualize_main_image_output(
                slice_value,
                call.invoke(
                    slice_value,
                    call.slice_kwargs(split, slice_kwargs, slice_index, slice_count),
                    func=slice_func,
                ),
            )

        results = Pure2DSliceBatchExecutor.from_executors(call.batch_executors)(
            RuntimePure2DSliceBatchRequest(
                func=call.func,
                slices_2d=split.slices,
                kwargs=split.kwargs,
                execute_slice=execute_slice,
                signature=call.signature,
            )
        )
        return call.aggregate_slices(split, Pure2DSliceResultBatch.from_results(results))


class FlexibleContract(Pure2DContract, Pure3DContract):
    """Per plane when its slice-by-slice control is on, else the whole stack."""

    key = "flexible"

    @classmethod
    def validate_aligned_stack_slices(
        cls, owner: str, image: AlignedImageStack
    ) -> None:
        del owner, image

    @classmethod
    def explains_probe(cls, probe: ContractProbe) -> bool:
        return (
            probe.works_on_stack
            and probe.works_on_plane
            and probe.stack_result_rank != probe.spatial_rank
        )

    @classmethod
    def supports_measurement_image_batch(
        cls, request: RuntimeBatchInvocationRequest,
    ) -> bool:
        controls = cls.consume_semantic_controls(dict(request.kwargs), func=request.func)
        return (
            not any(bool(value) for value in controls.values())
            or super().supports_measurement_image_batch(request)
        )

    @classmethod
    def runtime_parameter_types(
        cls,
    ) -> tuple[type[RuntimeParameterDeclarationABC], ...]:
        return (SliceBySliceRuntimeParameter,)

    @classmethod
    def injected_runtime_parameter_types(
        cls,
    ) -> tuple[type[RuntimeParameterDeclarationABC], ...]:
        return cls.runtime_parameter_types()

    @classmethod
    def variable_component_stack_requirement(
        cls,
    ) -> VariableComponentStackRequirement:
        return SemanticControlVariableComponentStackRequirement(
            cls.runtime_parameter_types()
        )

    @classmethod
    def execute(cls, call: ContractCall, image: Any, kwargs: dict[str, Any]) -> Any:
        semantic_controls = cls.consume_semantic_controls(
            kwargs, parameters=call.parameters
        )
        kwargs.update(semantic_controls)
        if any(bool(value) for value in semantic_controls.values()):
            return cls.execute_per_plane(call, image, kwargs)
        return cls.execute_whole_stack(call, image, kwargs)

    @classmethod
    def validate_full_stack_kwargs(cls, kwargs, owner) -> None:
        pass


class VolumetricToSliceContract(WholeStackInputContract):
    """Call once on the whole stack; the result has no plane axis."""

    key = "volumetric_to_slice"
    collapses_input_plane_axis = True

    @classmethod
    def explains_probe(cls, probe: ContractProbe) -> bool:
        return (
            probe.works_on_stack
            and probe.works_on_plane
            and probe.stack_result_rank == probe.spatial_rank
        )

    @classmethod
    def main_flow_output_source_payload(cls, source_payload: Any) -> Any:
        """Consume the declared leading plane axis while preserving provenance."""
        metadata = as_runtime_value(source_payload).image_metadata
        if not metadata.has_values:
            return source_payload
        metadata.plane_axis.require_leading_data(
            "VOLUMETRIC_TO_SLICE output requires a declared input plane axis."
        )
        return metadata.collapse_leading_plane_axis().attach_to(source_payload)

    @classmethod
    def execute(cls, call: ContractCall, image: Any, kwargs: dict[str, Any]) -> Any:
        result = call.stack_reduction_output(call.invoke_unbound(image, kwargs))
        return contextualize_main_image_output(
            cls.main_flow_output_source_payload(image),
            result,
        )


class LibraryContractCall(CallableContractContractCall):
    """Registry wrappers: the callable's own contract binds its main flow."""

    def __init__(self, func: Callable[..., Any], args: tuple[Any, ...]) -> None:

        self.func = func
        self.args = tuple(args)
        self._callable_contract = CallableContract.from_callable(func)

    @property
    def parameters(self) -> Mapping[str, inspect.Parameter]:

        return CallableDeclaration.callable_signature(self.func).parameters

    @property
    def batch_executors(self) -> Mapping[Any, Callable[..., Any]]:

        from openhcs.core.callable.runtime_batch_contracts import runtime_batch_executors_from_callable

        return runtime_batch_executors_from_callable(self.func)

    def invoke(
        self,
        value: Any,
        kwargs: Mapping[str, Any],
        *,
        func: Callable[..., Any] | None = None,
    ) -> Any:
        return RuntimeCallablePolicy().invocation(
            self.func if func is None else func,
            (self.callable_contract.runtime_main_flow_call_argument(value), *self.args),
            kwargs,
        ).call()

    def invoke_unbound(self, value: Any, kwargs: Mapping[str, Any]) -> Any:
        return RuntimeCallablePolicy().invocation(
            self.func, (value, *self.args), kwargs,
        ).call()

    def whole_output(self, image: Any, result: Any) -> Any:
        return contextualize_main_image_output(image, result)

    def _positional_parameters(self) -> tuple[inspect.Parameter, ...]:
        return tuple(
            parameter
            for parameter in tuple(inspect.signature(self.func).parameters.values())[1:]
            if parameter.kind
            in {
                inspect.Parameter.POSITIONAL_ONLY,
                inspect.Parameter.POSITIONAL_OR_KEYWORD,
            }
        )

    def _consumes_full_label_stack(self, kwargs: Mapping[str, Any]) -> bool:
        """Whether the callable measures labels over their whole stack."""

        try:
            namespace = vars(self.func)
        except TypeError:
            return False
        declared = namespace.get(FunctionContractAttribute.object_label_input_execution_mode)
        if not (isinstance(declared, type) and issubclass(declared, ObjectLabelInputExecutionMode)):
            return False
        if not declared.preserves_full_stack(image_stack_required=False):
            return False
        positional = (
            dict(zip((p.name for p in self._positional_parameters()), self.args))
            if self.args else {}
        )
        return {**positional, **kwargs}.get("labels") is not None

    def plane_split(self, image: Any, kwargs: Mapping[str, Any]) -> PlaneSplit | None:
        from arraybridge import MemoryContractAttribute

        output_memory_type = MemoryContractAttribute.OUTPUT.read(self.func)
        input_memory_type = MemoryContractAttribute.INPUT.read(
            self.func,
            output_memory_type,
        )
        slicer = Pure2DInputSlicer.strategy_for_value(image)
        if self._consumes_full_label_stack(kwargs):
            return None
        if slicer.is_single_plane_value(image):
            return None
        input_metadata = image.metadata
        plane_axis = input_metadata.plane_axis
        plane_axis.require_leading_data(
            "PURE_2D multi-plane execution requires the input payload to "
            "declare its runtime plane axis."
        )
        kwargs = dict(kwargs)
        if self.args:
            positional_parameters = self._positional_parameters()
            if len(self.args) > len(positional_parameters):
                raise TypeError(
                    f"{self.func.__name__} expected at "
                    f"most {len(positional_parameters)} positional argument(s) after "
                    f"image, got {len(self.args)}."
                )
            for parameter, value in zip(positional_parameters, self.args):
                kwargs.setdefault(parameter.name, value)
            self.args = self.args[len(positional_parameters):]
        return PlaneSplit(
            slices=tuple(slicer.slice_value(image, input_memory_type)),
            plane_axis=plane_axis,
            memory_type=output_memory_type,
            kwargs=kwargs,
            source_aliases=input_metadata.source_image_names,
        )

    def unsplit(self, image: Any, kwargs: Mapping[str, Any]) -> Any:
        if self._consumes_full_label_stack(kwargs):
            return self.invoke_unbound(image, kwargs)
        return super().unsplit(image, kwargs)

    def slice_kwargs(
        self,
        split: PlaneSplit,
        kwargs: Mapping[str, Any],
        slice_index: int,
        slice_count: int,
    ) -> Mapping[str, Any]:
        return RuntimeSliceProjection.kwargs_for_slice(
            kwargs,
            RuntimePlaneAxisValueProjection.from_selected_plane(
                axis=split.plane_axis,
                source_aliases=split.source_aliases,
                plane_index=slice_index,
                axis_size=slice_count,
            ),
        )

    def aggregate_slices(
        self, split: PlaneSplit, batch: Pure2DSliceResultBatch,
    ) -> Any:
        stacked_main_output = Pure2DAuxiliaryOutputAggregator.aggregate(
            batch.main_outputs,
            split.memory_type,
            plane_axis=split.plane_axis,
        )
        if not batch.auxiliary_groups:
            return stacked_main_output
        return (
            stacked_main_output,
            *(
                Pure2DAuxiliaryOutputAggregator.aggregate(
                    values,
                    split.memory_type,
                    plane_axis=split.plane_axis,
                )
                for values in batch.auxiliary_groups
            ),
        )


