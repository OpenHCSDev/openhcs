from __future__ import annotations

import dataclasses
import inspect
from abc import ABC, abstractmethod
from collections.abc import Callable, Iterable, MutableMapping, Set as AbstractSet
from dataclasses import dataclass, fields
from functools import cache
from pathlib import Path
from types import MappingProxyType
from typing import Any, ClassVar, Mapping, Self, get_type_hints

from arraybridge import MemoryContractAttribute, MemoryType
from pycodify import PythonSourceLiteral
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
from openhcs.core.callable.function_contract_metadata import FunctionContractAttribute
from openhcs.core.callable.variable_component_stack_requirement import VariableComponentStackRequirement
from openhcs.core.payload.aligned_image_payload import ImagePayloadExecutionMode
from openhcs.core.payload.vfs_protocol import DatasetPathDeclaration
from openhcs.core.util.artifact_key_selection import NativeReturnArtifactOutputPolicy

CallableNamespace = Mapping[str, Any]


@dataclass(frozen=True)
class PayloadAxisRequirement:
    """A callable's primary image must declare a payload axis with ``role``."""

    role: type[AxisRole]

    def __post_init__(self) -> None:
        if not (isinstance(self.role, type) and issubclass(self.role, AxisRole)):
            raise TypeError(
                f"PayloadAxisRequirement.role must be an AxisRole, got {self.role!r}."
            )

    @property
    def label(self) -> str:
        return f"payload axis {self.role.__name__}"

    def validate_source_metadata(
        self,
        metadata: ImageFileSourceMetadata,
        *,
        source_path: Path,
        load_as_monochrome: bool,
    ) -> None:
        """Validate one exact source after source-binding transformations."""

        if not load_as_monochrome and metadata.pixel_semantics.axes.with_role(self.role):
            return
        raise ValueError(
            f"Primary image requires a declared {self.role.__name__} payload axis, "
            f"but {source_path} has none after source-binding transformations."
        )


class PayloadAxisTransition(ABC):
    """Declared effect of a callable on its primary image's payload axes."""

    @abstractmethod
    def preserves(self, requirement: PayloadAxisRequirement) -> bool:
        """Return whether input evidence for ``requirement`` survives the call."""

    @abstractmethod
    def creates(self, requirement: PayloadAxisRequirement) -> bool:
        """Return whether the call supplies the axis without source inheritance."""

    def proves(self, requirement: PayloadAxisRequirement) -> bool:
        return self.preserves(requirement) or self.creates(requirement)


@dataclass(frozen=True)
class PreservedPayloadAxes(PayloadAxisTransition):
    """The output declares the same payload axes as the input."""

    def preserves(self, requirement: PayloadAxisRequirement) -> bool:
        del requirement
        return True

    def creates(self, requirement: PayloadAxisRequirement) -> bool:
        del requirement
        return False


@dataclass(frozen=True)
class CreatedPayloadAxis(PayloadAxisTransition):
    """The output declares a new payload axis with ``role``."""

    role: type[AxisRole]

    def preserves(self, requirement: PayloadAxisRequirement) -> bool:
        del requirement
        return False

    def creates(self, requirement: PayloadAxisRequirement) -> bool:
        return issubclass(self.role, requirement.role)


class CallableSignature(inspect.Signature):
    """Canonical ABI with path declarations derived from its own parameters."""

    __slots__ = ("_declared_path_parameters",)

    def __init__(
        self,
        parameters=None,
        *,
        return_annotation=inspect.Signature.empty,
        __validate_parameters__=True
    ):

        super().__init__(
            parameters,
            return_annotation=return_annotation,
            __validate_parameters__=__validate_parameters__,
        )
        self._declared_path_parameters = MappingProxyType(
            {
                name: declaration
                for name, parameter in self.parameters.items()
                for declaration in (
                    DatasetPathDeclaration.from_annotation(parameter.annotation),
                )
                if declaration is not None
            }
        )

    @classmethod
    def from_signature(cls, signature: inspect.Signature) -> CallableSignature:
        """Reuse an admitted ABI or enrich a plain signature at its boundary."""
        return (
            signature
            if isinstance(signature, cls)
            else cls(
                signature.parameters.values(),
                return_annotation=signature.return_annotation,
            )
        )

    @property
    def declared_path_parameters(self) -> Mapping[str, DatasetPathDeclaration]:
        return self._declared_path_parameters


class DeclaredValue(ABC):
    """How one callable-namespace declaration is validated and normalized."""

    default: ClassVar[Any] = None
    def should_write(self, value: Any) -> bool:
        return value != self.default

    def read(self, value: object, *, owner: str) -> Any:
        """Return the declared value, or this kind's default when undeclared."""
        if value is None:
            return self.default
        if not self.accepts(value):
            raise TypeError(f"{owner} must be {self.description()}, got {value!r}.")
        return self.normalize(value, owner=owner)

    @abstractmethod
    def accepts(self, value: object) -> bool:
        """Whether ``value`` is a declaration of this kind."""

    @abstractmethod
    def description(self) -> str:
        """What a valid declaration is, for error messages."""

    def normalize(self, value: Any, *, owner: str) -> Any:
        return value


@dataclass(frozen=True)
class DeclaredInstance(DeclaredValue):
    """An instance of one type; ``kind`` may be a zero-argument resolver."""

    kind: type | Callable[[], type]

    def resolved_kind(self) -> type:
        return self.kind if isinstance(self.kind, type) else self.kind()

    def accepts(self, value: object) -> bool:
        return isinstance(value, self.resolved_kind())

    def description(self) -> str:
        return self.resolved_kind().__name__


@dataclass(frozen=True)
class DeclaredSignature(DeclaredInstance):
    """A prepared signature snapshot, admitted as its canonical ABI view."""

    kind: type = inspect.Signature

    def description(self) -> str:
        return "an inspect.Signature"

    def normalize(self, value: Any, *, owner: str) -> Any:
        return CallableSignature.from_signature(value)


@dataclass(frozen=True)
class DeclaredMember(DeclaredInstance):
    """A member of a closed declaration enum with an undeclared default."""

    default: Any = None


@dataclass(frozen=True)
class DeclaredDecision(DeclaredInstance):
    """A declaration where None is a decision, such as "inject no context"."""

    def should_write(self, value: Any) -> bool:
        return True


@dataclass(frozen=True)
class DeclaredSubclass(DeclaredInstance):
    """A class from one nominal family."""

    def accepts(self, value: object) -> bool:
        return isinstance(value, type) and issubclass(value, self.resolved_kind())

    def description(self) -> str:
        return f"a {self.resolved_kind().__name__} class"


class DeclaredCallable(DeclaredValue):
    def accepts(self, value: object) -> bool:
        return callable(value)

    def description(self) -> str:
        return "callable"


class DeclaredRawFunction(DeclaredValue):
    """A raw processing callable or its transport reference."""

    def accepts(self, value: object) -> bool:
        return callable(value) or _is_function_reference(value)

    def description(self) -> str:
        return "callable or FunctionReference"


class DeclaredTuple(DeclaredValue):
    """A tuple declaration whose members are validated together."""

    default: ClassVar[tuple] = ()

    def accepts(self, value: object) -> bool:
        return isinstance(value, tuple)

    def description(self) -> str:
        return "a tuple"


class DeclaredNames(DeclaredTuple):
    """Unique non-empty parameter names."""

    def normalize(self, value: Any, *, owner: str) -> Any:
        return _unique_parameter_names(value, owner=owner)


class DeclaredAxisRoles(DeclaredTuple):
    def normalize(self, value: Any, *, owner: str) -> Any:
        if not all(isinstance(role, type) and issubclass(role, AxisRole) for role in value):
            raise TypeError(f"{owner} must be a tuple of axis roles, got {value!r}.")
        if len(value) != len(set(value)):
            raise TypeError(f"{owner} must contain unique roles.")
        return value


class DeclaredRuntimeParameters(DeclaredTuple):
    def normalize(self, value: Any, *, owner: str) -> Any:
        return RuntimeParameterDeclarationABC.require_declaration_types(
            value, boundary=owner,
        )


class DeclaredReturnSlots(DeclaredTuple):
    """Positions in the output ABI; checked against the outputs by the contract."""

    def normalize(self, value: Any, *, owner: str) -> Any:
        if not all(
            isinstance(position, int) and not isinstance(position, bool) and position >= 0
            for position in value
        ):
            raise TypeError(f"{owner} must contain non-negative slot positions.")
        return value


class DeclaredArtifactSpecs(DeclaredValue):
    """An ordered ArtifactSpec declaration."""

    default: ClassVar[ArtifactSpecCollection] = ArtifactSpecCollection(())

    def accepts(self, value: object) -> bool:
        return isinstance(value, (tuple, ArtifactSpecCollection))

    def description(self) -> str:
        return "an ordered ArtifactSpec tuple"

    def normalize(self, value: Any, *, owner: str) -> Any:
        for spec in value:
            if not isinstance(spec, ArtifactSpec):
                raise TypeError(
                    f"{owner} must contain ArtifactSpec values, got {type(spec).__name__}."
                )
        return ArtifactSpecCollection(value)


_DECLARATION_FIELD = "openhcs_callable_declaration"


def declared(attribute: str, kind: DeclaredValue) -> Any:
    """Declare one field together with its callable-namespace key and value kind."""
    return dataclasses.field(
        default=kind.default, metadata={_DECLARATION_FIELD: (attribute, kind)},
    )


@cache
def _declared_fields(cls: type) -> tuple[tuple[str, str, DeclaredValue], ...]:
    return tuple(
        (declaration.name, *declaration.metadata[_DECLARATION_FIELD])
        for declaration in fields(cls)
        if _DECLARATION_FIELD in declaration.metadata
    )


class RuntimeAdapterSpecContract(ABC):
    """Nominal contract base implemented by RuntimeAdapterSpec."""


class ProcessingContractBase(ABC):
    """Nominal contract base implemented by ProcessingContract."""


def _request_binding_type() -> type:
    return CallableRequestBinding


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
            if parameter.kind in (
                inspect.Parameter.POSITIONAL_ONLY,
                inspect.Parameter.POSITIONAL_OR_KEYWORD,
            ):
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


@dataclass(frozen=True)
class CallableRequestBinding:
    """Typed declaration for public kwargs projected into a request record."""

    request_type: type[object]
    request_parameter: str
    public_fields: tuple[str, ...]
    public_defaults: tuple[tuple[str, Any], ...] = ()
    public_annotations: tuple[tuple[str, Any], ...] = ()

    @property
    def public_defaults_dict(self) -> dict[str, Any]:
        """Return request-field defaults as a runtime mapping."""
        return dict(self.public_defaults)

    @property
    def public_annotations_dict(self) -> dict[str, Any]:
        """Return request-field annotations as a runtime mapping."""
        return dict(self.public_annotations)

    @classmethod
    def from_dataclass(
        cls,
        request_type: type[object],
        *,
        request_parameter: str,
        public_fields: tuple[str, ...],
        public_defaults: Mapping[str, Any],
    ) -> CallableRequestBinding:
        """Build a binding declaration from a request dataclass."""
        _validate_request_public_fields(request_type, public_fields)
        return cls(
            request_type=request_type,
            request_parameter=request_parameter,
            public_fields=public_fields,
            public_defaults=tuple(public_defaults.items()),
            public_annotations=tuple(get_type_hints(request_type).items()),
        )

    def request_from_bound_arguments(
        self,
        bound_arguments: Mapping[str, Any],
    ) -> object:
        """Build the request object from public bound call arguments."""
        defaults = self.public_defaults_dict
        request_kwargs: dict[str, Any] = {}
        missing: list[str] = []
        for field_name in self.public_fields:
            if field_name in bound_arguments:
                request_kwargs[field_name] = bound_arguments[field_name]
            elif field_name in defaults:
                request_kwargs[field_name] = defaults[field_name]
            else:
                missing.append(field_name)
        if missing:
            raise TypeError(
                f"{self.request_type.__name__} request is missing public "
                f"field(s): {', '.join(missing)}."
            )
        return self.request_type(**request_kwargs)

    def implementation_kwargs(
        self,
        bound_arguments: Mapping[str, Any],
    ) -> dict[str, Any]:
        """Return kwargs for the implementation callable."""
        request_fields = set(self.public_fields)
        local_kwargs = {
            name: value
            for name, value in bound_arguments.items()
            if name not in request_fields
        }
        local_kwargs[self.request_parameter] = self.request_from_bound_arguments(
            bound_arguments,
        )
        return local_kwargs


def _is_function_reference(func: Any) -> bool:
    """Return whether func is the compiler's nominal picklable reference."""
    return isinstance(func, PythonSourceLiteral)


_PROCESSING_CONTEXT_PARAMETER_NAME = "context"


def _signature_context_parameter(signature: inspect.Signature) -> str | None:
    """Inject processing context into a callable that names its parameter."""
    return _PROCESSING_CONTEXT_PARAMETER_NAME if _PROCESSING_CONTEXT_PARAMETER_NAME in signature.parameters else None


def _validate_request_public_fields(
    request_type: type[object],
    public_fields: tuple[str, ...],
) -> None:
    """Validate declared public request fields against the dataclass type."""
    dataclass_field_names = {field.name for field in fields(request_type)}
    missing = [
        field_name
        for field_name in public_fields
        if field_name not in dataclass_field_names
    ]
    if missing:
        raise ValueError(
            f"{request_type.__name__} has no request field(s): {', '.join(missing)}."
        )


def _unique_parameter_names(
    parameter_names: tuple[str, ...],
    *,
    owner: str,
) -> tuple[str, ...]:
    """Return a validated tuple of unique non-empty callable parameter names."""

    if not isinstance(parameter_names, tuple):
        raise TypeError(f"{owner} must be a tuple.")
    normalized = tuple(
        parameter_name.strip()
        for parameter_name in parameter_names
        if isinstance(parameter_name, str)
    )
    if (
        len(normalized) != len(parameter_names)
        or any(not parameter_name for parameter_name in normalized)
        or len(normalized) != len(set(normalized))
    ):
        raise TypeError(f"{owner} must contain unique non-empty strings.")
    return normalized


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
