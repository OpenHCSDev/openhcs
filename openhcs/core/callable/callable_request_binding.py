"""Callable request bindings, signatures, and payload axis transitions."""

from __future__ import annotations

import inspect
from abc import ABC, abstractmethod
from dataclasses import dataclass, fields
from pathlib import Path
from types import MappingProxyType
from typing import Any, Mapping, get_type_hints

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
