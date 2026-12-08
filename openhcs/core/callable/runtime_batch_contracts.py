"""Runtime batch execution contracts shared by compiler and pipeline decorators."""

from __future__ import annotations

from collections.abc import Callable, Hashable, Mapping, Sequence
from dataclasses import dataclass
from types import MappingProxyType


from openhcs.core.artifact_store.runtime_artifact_records import RuntimeArtifactBatch
from openhcs.core.callable.callable_declarations import KeywordRuntimeParameter
from openhcs.core.callable.runtime_adapters import RuntimeImageExecutionContext
from openhcs.core.callable.runtime_batch_executors import runtime_callable_defaults
from openhcs.core.payload.runtime_plane_projection import (
    RuntimePlaneAxisValueProjection,
)
from openhcs.core.context.processing_context import ExecutingContext


class SliceIndexRuntimeParameter(KeywordRuntimeParameter):
    """Runtime-supplied pure-2D plane index parameter."""

    parameter_name = "slice_index"
    annotation_type = int | None
    parameter_default = None


class RuntimePlaneAxisValueProjectionParameter(KeywordRuntimeParameter):
    """Runtime-supplied exact image plane-axis projection."""

    parameter_name = "runtime_plane_projection"
    annotation_type = RuntimePlaneAxisValueProjection | None
    parameter_default = None


@dataclass(frozen=True, kw_only=True)
class RuntimeBatchInvocationRequest(RuntimeImageExecutionContext):
    """One invocation inside a nominal runtime batch."""

    func: Callable[..., object]
    image: object
    kwargs: Mapping[str, object]
    batch_index: int
    batch_count: int
    semantic_group_key: tuple[Hashable, ...] | None = None

    def __post_init__(self) -> None:
        object.__setattr__(
            self,
            "kwargs",
            MappingProxyType(
                {
                    **runtime_callable_defaults(self.func),
                    **dict(self.kwargs),
                }
            ),
        )

    def supports_natural_pure2d_batch(self) -> bool:
        """Whether a natural-execution pure-2D request needs no plane slicer."""
        return (
            self.plane_projection is None
            or self.plane_projection.allows_natural_pure2d_batch()
        )

    def batch_executor_request(
        self, *, processing_contract: type[ProcessingContract],
    ) -> RuntimeBatchInvocationRequest | None:
        """Return a request projected into the batch executor's image domain.

        A batch executor may inspect image pixels before it delegates the actual
        call, so it must see the same image domain as the callable. The
        contract decides whether the request already occupies that domain; the
        execution mode projects it there, or returns ``None`` to leave it to
        the ordinary contract executor.
        """

        if not processing_contract.supports_measurement_image_batch(self):
            return None
        return self.execution_mode.batch_request(self)

    def handle_object_intensity_prepared_labels_for_batch_group(self, ObjectIntensityMeasurementContext, ObjectIntensityPreparedLabels):
        """Dispatch behavior for _object_intensity_prepared_labels_for_batch_group."""
        return None

    def handle_object_label_context(self, label_payload):
        """Dispatch behavior for object_label_context."""
        return label_payload


@dataclass(frozen=True)
class RuntimeArtifactPartitionBatchRequest:
    """Parent-admitted artifact batch mapped through existing worker resources.

    The declared executor owns partition eligibility and global reductions.
    ExecutingContext stays in the parent and is never part of worker requests.
    """

    func: Callable[..., object]
    artifact_batch: RuntimeArtifactBatch
    kwargs: Mapping[str, object]
    runtime_context: ExecutingContext | None
    map_partition_invocations: Callable[
        [Callable[[object], object], Sequence[object]], tuple[object, ...]
    ]

    @classmethod
    def from_contract(
        cls,
        contract: CallableContract,
        *,
        artifact_batch: RuntimeArtifactBatch,
        kwargs: Mapping[str, object],
        runtime_context: ExecutingContext | None,
        map_partition_invocations: Callable[
            [Callable[[object], object], Sequence[object]], tuple[object, ...]
        ],
    ) -> RuntimeArtifactPartitionBatchRequest:
        """Bind the raw plate ABI through the existing wrapper-control owner.

        Plate wrappers project Enableable controls before invoking their raw
        processing function. Partition executors enter that same raw boundary;
        compiler admission continues to own whether the invocation is enabled.
        """
        import inspect

        from python_introspect import Enableable

        raw_callable = contract.resolve_raw_runtime_callable()
        filtered_kwargs = Enableable.without_parameter(kwargs)
        signature = contract.raw_runtime_signature
        parameters = (
            inspect.signature(raw_callable) if signature is None else signature
        ).parameters
        if any(
            p.kind is inspect.Parameter.VAR_KEYWORD for p in parameters.values()
        ):
            kwargs = dict(filtered_kwargs)
        else:
            kwargs = {
                name: value
                for name, value in filtered_kwargs.items()
                if name in parameters
            }
        return cls(
            func=raw_callable,
            artifact_batch=artifact_batch,
            kwargs=kwargs,
            runtime_context=runtime_context,
            map_partition_invocations=map_partition_invocations,
        )

    def for_request_partitioned_spreadsheet_export(self, image_numbers, bundle) -> None:
        """Handle request presence for _partitioned_spreadsheet_export."""
        if self.runtime_context is not None:
            image_numbers.observe_export_paths(self.runtime_context, tuple(bundle))


