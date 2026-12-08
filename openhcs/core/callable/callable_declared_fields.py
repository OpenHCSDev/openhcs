from __future__ import annotations

import dataclasses
import inspect
from abc import ABC, abstractmethod
from collections.abc import Callable
from dataclasses import dataclass, fields
from functools import cache
from pathlib import Path
from types import MappingProxyType
from typing import Any, ClassVar, Mapping, get_type_hints

from pycodify import PythonSourceLiteral
from python_introspect import RuntimeParameterDeclarationABC

from openhcs.core.artifacts.specs import ArtifactSpec, ArtifactSpecCollection
from openhcs.core.axes.axis_declarations import AxisRole
from openhcs.core.payload.vfs_protocol import DatasetPathDeclaration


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


def _request_binding_type() -> type:
    return CallableRequestBinding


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
