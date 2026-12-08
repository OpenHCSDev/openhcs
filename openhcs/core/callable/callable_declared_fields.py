from __future__ import annotations

import dataclasses
import inspect
from abc import ABC, abstractmethod
from collections.abc import Callable
from dataclasses import dataclass, fields
from functools import cache
from typing import Any, ClassVar

from pycodify import PythonSourceLiteral
from python_introspect import RuntimeParameterDeclarationABC

from openhcs.core.artifacts.specs import ArtifactSpec, ArtifactSpecCollection
from openhcs.core.axes.axis_declarations import AxisRole
from openhcs.core.callable.callable_request_binding import CallableSignature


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


def _is_function_reference(func: Any) -> bool:
    """Return whether func is the compiler's nominal picklable reference."""
    return isinstance(func, PythonSourceLiteral)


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
