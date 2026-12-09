"""Typed runtime adapter injection contracts for callable execution."""

from __future__ import annotations

import inspect
from collections.abc import Callable, MutableMapping
from dataclasses import dataclass
from typing import Any, TypeVar

from python_introspect import add_parameter_exclusions

from openhcs.core.callable.callable_declaration_values import RuntimeAdapterSpecContract
from openhcs.core.callable.runtime_adapter_request import RuntimeAdapterRequest
from openhcs.core.payload.aligned_image_execution_modes import (
    ImagePayloadExecutionMode,
    NaturalExecution,
)
from openhcs.core.util.artifact_key_selection import (
    ArtifactOutputPolicy,
    NativeReturnArtifactOutputPolicy,
)
from openhcs.core.artifacts.specs import ArtifactSpecCollection
from openhcs.core.callable.callable_contract import CallableContract
from openhcs.core.callable.function_contract_metadata import FunctionContractAttribute
from openhcs.core.payload.runtime_plane_projection import (
    NO_PLANE_OUTPUT_PROJECTION,
    RuntimePlaneOutputProjection,
)
from openhcs.core.callable.object_label_execution_modes import (
    NoSingletonRuntimeSlice,
    SingletonRuntimeSlice,
)
from openhcs.core.payload.runtime_plane_projection import RuntimePlaneAxisValueProjection


_F = TypeVar("_F", bound=Callable[..., Any])


@dataclass(frozen=True, kw_only=True)
class RuntimeImageExecutionContext:
    """Source provenance and execution mode for an image-like invocation."""

    source_image_name: str | None
    execution_mode: type[ImagePayloadExecutionMode] = NaturalExecution
    plane_projection: RuntimePlaneAxisValueProjection | None = None

    @property
    def output_plane_projection(self) -> RuntimePlaneOutputProjection:
        """Return this context's output projection as a total nominal member."""
        return (
            NO_PLANE_OUTPUT_PROJECTION
            if self.plane_projection is None
            else self.plane_projection
        )

    def singleton_runtime_slice(
        self,
        *,
        execution_mode: type[ImagePayloadExecutionMode],
        candidate: SingletonRuntimeSlice,
    ) -> SingletonRuntimeSlice:
        """Select a singleton runtime slice only when per-plane execution has no image projection."""
        return execution_mode.select_singleton_runtime_slice(
            self.plane_projection,
            candidate=candidate,
            absent=NoSingletonRuntimeSlice(),
        )

    def contextualize_recorded_output(
        self,
        *,
        artifact_type: Any,
        source_payload: Any,
        output_value: Any,
        output_plan: Any,
        adapter: Any,
    ) -> Any:
        """Contextualize one recorded output using this source's projection status."""
        if self.plane_projection is None:
            return artifact_type.contextualize_output(
                source_payload,
                output_value,
                output_plan,
                NO_PLANE_OUTPUT_PROJECTION,
            )
        return artifact_type.contextualize_output_from_projector(
            source_payload, output_value, output_plan, adapter
        )


RuntimeAdapterFactory = Callable[[RuntimeAdapterRequest], object]
RuntimeCallableFactory = Callable[
    [Callable[..., object], "CallableContract"],
    Callable[..., object],
]


@dataclass(frozen=True)
class RuntimeAdapterSpec(RuntimeAdapterSpecContract):
    """Callable-owned runtime adapter injection contract."""

    parameter_name: str
    factory: RuntimeAdapterFactory
    manages_artifact_inputs: bool = False
    artifact_output_policy: type[ArtifactOutputPolicy] = (
        NativeReturnArtifactOutputPolicy
    )
    runtime_callable_factory: RuntimeCallableFactory | None = None

    def invocation_domain_inputs(
        self, contract: CallableContract,
    ) -> ArtifactSpecCollection:
        """Use declared context inputs when the callable has no raw image ABI."""
        if contract.accepts_implicit_main_flow_input:
            return ArtifactSpecCollection(())
        return contract.group_scope_inputs

    def __post_init__(self) -> None:
        if not self.parameter_name:
            raise ValueError("RuntimeAdapterSpec.parameter_name cannot be empty.")
        if not callable(self.factory):
            raise TypeError("RuntimeAdapterSpec.factory must be callable.")
        if (
            not isinstance(self.artifact_output_policy, type)
            or not issubclass(self.artifact_output_policy, ArtifactOutputPolicy)
            or inspect.isabstract(self.artifact_output_policy)
        ):
            raise TypeError(
                "RuntimeAdapterSpec.artifact_output_policy requires a concrete "
                "ArtifactOutputPolicy declaration."
            )
        if self.runtime_callable_factory is not None and not callable(
            self.runtime_callable_factory
        ):
            raise TypeError(
                "RuntimeAdapterSpec.runtime_callable_factory must be callable or None."
            )

    def require_parameter_name(self) -> str:
        """Return the callable ABI name for this adapter injection."""
        return self.parameter_name

    def validate_callable_signature(self, func: Callable[..., Any]) -> None:
        """Ensure the declared adapter parameter exists at declaration time."""
        parameter_name = self.require_parameter_name()
        if parameter_name in inspect.signature(func).parameters:
            return
        raise TypeError(
            "Runtime adapter declaration requires callable signature parameter "
            f"{parameter_name!r}."
        )

    def executable_callable(
        self,
        resolved_callable: Callable[..., object],
        contract: CallableContract,
    ) -> Callable[..., object]:
        """Build the executable callable from one ordinarily resolved callable."""
        factory = self.runtime_callable_factory
        if factory is None:
            return resolved_callable
        return factory(resolved_callable, contract)

    def plane_projector_for(
        self,
        adapter_value: object,
        default: Any,
    ) -> Any:
        """Return the active runtime plane projector for an injected adapter."""
        del adapter_value
        return default


def runtime_adapter(
    parameter_name: str,
    factory: RuntimeAdapterFactory,
    *,
    manages_artifact_inputs: bool = False,
    artifact_output_policy: type[
        ArtifactOutputPolicy
    ] = NativeReturnArtifactOutputPolicy,
    runtime_callable_factory: RuntimeCallableFactory | None = None,
) -> Callable[[_F], _F]:
    """Declare that a callable needs an invocation-scoped runtime adapter."""
    spec = RuntimeAdapterSpec(
        parameter_name=parameter_name,
        factory=factory,
        manages_artifact_inputs=manages_artifact_inputs,
        artifact_output_policy=artifact_output_policy,
        runtime_callable_factory=runtime_callable_factory,
    )

    def decorator(func: _F) -> _F:
        spec.validate_callable_signature(func)
        namespace = vars(func)
        if not isinstance(namespace, MutableMapping):
            raise TypeError(f"{func!r} does not expose a mutable metadata namespace.")
        namespace[FunctionContractAttribute.runtime_adapter] = spec
        add_parameter_exclusions(func, parameter_name)
        return func

    return decorator


