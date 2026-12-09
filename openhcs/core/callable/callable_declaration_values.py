from __future__ import annotations

import dataclasses
import inspect
from abc import ABC
from collections.abc import Callable, Iterable, MutableMapping, Set as AbstractSet
from dataclasses import dataclass
from typing import Any, Mapping, Self

from arraybridge import MemoryContractAttribute, MemoryType
from python_introspect import RuntimeParameterDeclarationABC

from openhcs.core.artifacts.kinds import ImageArtifactType
from openhcs.core.artifacts.specs import ArtifactSpec, ArtifactSpecCollection
from openhcs.core.axes.axis_declarations import AxisRole
from openhcs.core.callable.callable_declarations import (
    FunctionStepExecutionScope,
    ImagePayloadConsumption,
    callable_signature as declared_callable_signature,
    prepared_callable_signature as declared_prepared_callable_signature,
)
from openhcs.core.callable.callable_declared_fields import (
    DeclaredArtifactSpecs,
    DeclaredAxisRoles,
    DeclaredDecision,
    DeclaredInstance,
    DeclaredMember,
    DeclaredNames,
    DeclaredRawFunction,
    DeclaredReturnSlots,
    DeclaredRuntimeParameters,
    DeclaredSignature,
    DeclaredSubclass,
    _declared_fields,
    declared,
)
from openhcs.core.callable.callable_request_binding import (
    CallableRequestBinding,
    PayloadAxisRequirement,
    PayloadAxisTransition,
    _request_binding_type,
    _signature_context_parameter,
)
from openhcs.core.callable.function_contract_metadata import FunctionContractAttribute
from openhcs.core.callable.variable_component_stack_requirement import VariableComponentStackRequirement
from openhcs.core.payload.aligned_image_execution_modes import ImagePayloadExecutionMode
from openhcs.core.util.artifact_key_selection import NativeReturnArtifactOutputPolicy

CallableNamespace = Mapping[str, Any]

POSITIONAL_PARAMETER_KINDS = (
    inspect.Parameter.POSITIONAL_ONLY,
    inspect.Parameter.POSITIONAL_OR_KEYWORD,
)


class RuntimeAdapterSpecContract(ABC):
    """Nominal contract base implemented by RuntimeAdapterSpec."""


class ProcessingContractBase(ABC):
    """Nominal contract base implemented by ProcessingContract."""


@dataclass(frozen=True, kw_only=True)
class CallableDeclaration:
    """What a processing callable declares to the compiler.

    Each field names its callable-namespace key and value kind once; the
    namespace codec (``from_namespace``/``as_namespace``) and validation are
    derived from those field declarations.
    """

    input_memory_type: str | None = declared(
        MemoryContractAttribute.INPUT.value, DeclaredInstance(str)
    )
    output_memory_type: str | None = declared(
        MemoryContractAttribute.OUTPUT.value, DeclaredInstance(str)
    )
    execution_memory_type: str | None = declared(
        MemoryContractAttribute.EXECUTION.value, DeclaredInstance(str)
    )
    artifact_inputs: ArtifactSpecCollection = declared(
        FunctionContractAttribute.artifact_inputs, DeclaredArtifactSpecs()
    )
    artifact_parameters: tuple[str, ...] = declared(
        FunctionContractAttribute.artifact_input_parameter_names, DeclaredNames()
    )
    artifact_outputs: ArtifactSpecCollection = declared(
        FunctionContractAttribute.artifact_outputs, DeclaredArtifactSpecs()
    )
    repeated_return_slots: tuple[int, ...] = declared(
        FunctionContractAttribute.repeated_return_slots, DeclaredReturnSlots()
    )
    runtime_bound_parameter_types: tuple[type[RuntimeParameterDeclarationABC], ...] = declared(
        FunctionContractAttribute.runtime_bound_parameters, DeclaredRuntimeParameters()
    )
    required_axis_roles: tuple[type[AxisRole], ...] = declared(
        FunctionContractAttribute.required_axis_roles, DeclaredAxisRoles()
    )
    bound_stack_requirement: VariableComponentStackRequirement | None = declared(
        FunctionContractAttribute.variable_component_stack_requirement,
        DeclaredInstance(VariableComponentStackRequirement),
    )
    allowed_group_by_roles: tuple[type[AxisRole], ...] = declared(
        FunctionContractAttribute.allowed_group_by_roles, DeclaredAxisRoles()
    )
    runtime_adapter: RuntimeAdapterSpecContract | None = declared(
        FunctionContractAttribute.runtime_adapter,
        DeclaredInstance(RuntimeAdapterSpecContract),
    )
    runtime_context_parameter: str | None = declared(
        FunctionContractAttribute.runtime_context_parameter, DeclaredDecision(str)
    )
    execution_scope: FunctionStepExecutionScope = declared(
        FunctionContractAttribute.execution_scope,
        DeclaredMember(FunctionStepExecutionScope, default=FunctionStepExecutionScope.AXIS),
    )
    processing_contract: type[ProcessingContractBase] | None = declared(
        FunctionContractAttribute.processing_contract,
        DeclaredSubclass(ProcessingContractBase),
    )
    raw_processing_function: Callable[..., object] | FunctionReference | None = declared(
        FunctionContractAttribute.raw_processing_function, DeclaredRawFunction()
    )
    runtime_image_execution_mode: type[ImagePayloadExecutionMode] | None = declared(
        FunctionContractAttribute.runtime_image_execution_mode,
        DeclaredSubclass(ImagePayloadExecutionMode),
    )
    image_payload_consumption: ImagePayloadConsumption = declared(
        FunctionContractAttribute.image_payload_consumption,
        DeclaredMember(ImagePayloadConsumption, default=ImagePayloadConsumption.NATURAL),
    )
    request_binding: CallableRequestBinding | None = declared(
        FunctionContractAttribute.callable_request_binding,
        DeclaredInstance(_request_binding_type),
    )
    prepared_canonical_signature: inspect.Signature | None = declared(
        FunctionContractAttribute.canonical_signature, DeclaredSignature()
    )
    prepared_runtime_signature: inspect.Signature | None = declared(
        FunctionContractAttribute.raw_runtime_signature, DeclaredSignature()
    )
    payload_axis_requirement: PayloadAxisRequirement | None = declared(
        FunctionContractAttribute.payload_axis_requirement,
        DeclaredInstance(PayloadAxisRequirement),
    )
    payload_axis_transition: PayloadAxisTransition | None = declared(
        FunctionContractAttribute.payload_axis_transition,
        DeclaredInstance(PayloadAxisTransition),
    )

    def __post_init__(self) -> None:
        """Validate every declared field through its declared kind."""
        owner = type(self).__name__
        for name, _attribute, kind in _declared_fields(type(self)):
            value = getattr(self, name)
            if value is not kind.default:
                object.__setattr__(
                    self, name, kind.read(value, owner=f"{owner}.{name}"),
                )
        spec_parameter_names = _artifact_input_parameter_names(self.artifact_inputs)
        if self.artifact_parameters and not (
            frozenset(spec_parameter_names) <= frozenset(self.artifact_parameters)
        ):
            raise ValueError(
                "Callable artifact-fed parameter declarations disagree: "
                f"declared parameters {self.artifact_parameters!r}, "
                f"ArtifactSpec.parameter_name parameters {spec_parameter_names!r}."
            )

    @classmethod
    def from_namespace(cls, namespace: CallableNamespace, owner: str) -> CallableDeclaration:
        """Read every declared field from a callable namespace."""
        return cls(**{
            name: kind.read(namespace.get(attribute), owner=f"{owner!r}.{attribute}")
            for name, attribute, kind in _declared_fields(cls)
        })

    def bound_to_callable(
        self, func: Callable[..., object], *, context_declared: bool,
    ) -> CallableDeclaration:
        """Resolve what the callable's signature decides for this declaration."""
        signature = self.callable_signature(func)
        if self.runtime_adapter is not None:
            self.runtime_adapter.validate_callable_signature(func)
        stack_requirement = self.variable_component_stack_requirement
        return dataclasses.replace(
            self,
            artifact_inputs=_artifact_inputs_bound_to_signature(
                self.artifact_inputs, signature,
            ),
            artifact_parameters=(
                *(name for name in signature.parameters if name in self.artifact_parameters),
                *(name for name in self.artifact_parameters
                  if name not in signature.parameters),
            ),
            runtime_context_parameter=(
                self.runtime_context_parameter
                if context_declared
                else _signature_context_parameter(signature)
            ),
            # Signature defaults are captured before the callable becomes a reference.
            bound_stack_requirement=(
                None if stack_requirement is None
                else stack_requirement.bind_to_callable(func)
            ),
        )

    def field_values(self) -> dict[str, object]:
        """Return the declared fields by name."""
        return {
            name: getattr(self, name)
            for name, _attribute, _kind in _declared_fields(CallableDeclaration)
        }

    def as_namespace(self) -> dict[str, object]:
        """Write every field that differs from its undeclared default."""
        return {
            attribute: value
            for name, attribute, kind in _declared_fields(CallableDeclaration)
            for value in (getattr(self, name),)
            if kind.should_write(value)
        }

    @property
    def artifact_input_parameter_names(self) -> tuple[str, ...]:
        """Parameters fed by artifacts: the declared names, else the specs' names."""
        return self.artifact_parameters or _artifact_input_parameter_names(
            self.artifact_inputs
        )

    @property
    def variable_component_stack_requirement(self) -> VariableComponentStackRequirement | None:
        """The bound declared requirement, else the processing contract's."""
        if self.bound_stack_requirement is not None:
            return self.bound_stack_requirement
        if self.processing_contract is None:
            return None
        return self.processing_contract.variable_component_stack_requirement()

    @property
    def runtime_bound_parameter_names(self) -> tuple[str, ...]:
        """Declared parameters supplied by runtime execution infrastructure."""
        return tuple(
            parameter_type.require_parameter_name()
            for parameter_type in self.runtime_bound_parameter_types
        )

    @property
    def artifact_output_policy(self) -> type[ArtifactOutputPolicy]:
        """Project recording ownership from this callable's adapter declaration."""
        adapter = self.runtime_adapter
        if adapter is None:
            return NativeReturnArtifactOutputPolicy
        return adapter.artifact_output_policy

    @property
    def declared_memory_types(self) -> frozenset[MemoryType]:
        """Return every array framework declared by this callable."""
        return frozenset(
            MemoryType(declaration)
            for declaration in (
                self.input_memory_type,
                self.output_memory_type,
                self.execution_memory_type,
            )
            if declaration is not None
        )

    @staticmethod
    def prepared_callable_signature(func: Callable[..., object]) -> inspect.Signature | None:
        """Admit an owned snapshot only for its exact semantic callable boundary."""
        return declared_prepared_callable_signature(func)

    @classmethod
    def callable_signature(cls, func: Callable[..., object]) -> inspect.Signature:
        """Read the prepared exact ABI; unprepared wrapper/authoring views stay live."""
        return declared_callable_signature(func)

    @staticmethod
    def primary_input_name(parameters: Mapping[str, inspect.Parameter]) -> str | None:
        for parameter in parameters.values():
            if parameter.kind in POSITIONAL_PARAMETER_KINDS:
                return parameter.name
        return None

    def publish_signatures(self, namespace: MutableMapping[str, Any]) -> None:
        """Replace the namespace pair as one library preparation epoch."""
        namespace[FunctionContractAttribute.canonical_signature] = (
            self.prepared_canonical_signature
        )
        namespace.pop(FunctionContractAttribute.raw_runtime_signature, None)
        if self.prepared_runtime_signature is not None:
            namespace[FunctionContractAttribute.raw_runtime_signature] = (
                self.prepared_runtime_signature
            )

    def for_declaration_registry_reference(self, function_metadata):
        """Handle declaration presence for FunctionReferenceTransportAuthority._registry_reference."""
        if self.processing_contract is None:
            inherited = self.execution_scope.registry_processing_contract_for(
                function_metadata.contract
            )
            if inherited is not None:
                return dataclasses.replace(self, processing_contract=inherited)
        return self

    def per_plane_main_flow_call_argument(self, source_payload: Any) -> Any:
        """Retain plane context for wrapped raw processing functions, else expose raw ABI."""
        if self.raw_processing_function is not None:
            return source_payload
        return self.runtime_main_flow_call_argument(source_payload)

    def fallback_main_flow_artifacts(
        self,
        fallback_artifacts: ArtifactSpecCollection,
        *,
        unnamed_artifact_name: str,
    ) -> ArtifactSpecCollection:
        """Return unnamed main-flow output spec when this contract declares a processing contract."""
        if self.processing_contract is None:
            return fallback_artifacts
        return ArtifactSpecCollection(
            (ArtifactSpec.input(unnamed_artifact_name, ImageArtifactType),)
        )

    def validated_for_registry(
        self,
        valid_memory_type_names: AbstractSet[str],
        *,
        on_invalid_names: Callable[[], None],
    ) -> Self | None:
        """Validate declared memory types for registry discovery; return self when valid."""
        plate_scoped = self.execution_scope.is_plate
        if not plate_scoped:
            if self.input_memory_type is None or self.output_memory_type is None:
                return None
            if (
                self.input_memory_type not in valid_memory_type_names
                or self.output_memory_type not in valid_memory_type_names
            ):
                on_invalid_names()
                return None
        try:
            self.declared_memory_types
        except ValueError:
            return None
        return self


def _artifact_input_parameter_names(
    artifact_inputs: Iterable[ArtifactSpec],
) -> tuple[str, ...]:
    """Return unique artifact-fed parameter names in declaration order."""

    return tuple(
        dict.fromkeys(_item for spec in artifact_inputs for _item in spec.iter_parameter_name())
    )


def _artifact_inputs_bound_to_signature(
    artifact_inputs: ArtifactSpecCollection,
    signature: inspect.Signature,
) -> ArtifactSpecCollection:
    """Bind an input to the same-name non-primary parameter the signature declares."""

    primary_parameter_name = CallableDeclaration.primary_input_name(signature.parameters)
    artifact_parameter_names = frozenset(signature.parameters) - {
        primary_parameter_name
    }
    return ArtifactSpecCollection(
        spec.bind_parameter_from(artifact_parameter_names)
        for spec in artifact_inputs
    )
