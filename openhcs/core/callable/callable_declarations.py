from __future__ import annotations

import dataclasses
import importlib
import inspect
from abc import ABC, abstractmethod
from collections.abc import Callable, Iterable, Sequence
from dataclasses import dataclass
from enum import Enum
from threading import Lock
from types import ModuleType
from typing import Any, ClassVar

from metaclass_registry.caches import IdentityBoundProcessCache
from python_introspect import RuntimeParameterDeclarationABC

from openhcs.core.callable.function_contract_metadata import FunctionContractAttribute
from openhcs.core.payload.aligned_image_payload import compose_aligned_image_payload



class CallableContractRuntimeCache(IdentityBoundProcessCache):
    """Retain executable callables for their exact compiled declaration owners."""

    resolution_lock = Lock()


@dataclass(frozen=True, slots=True)
class CallableImportIdentity:
    """Stable top-level import identity for one callable declaration."""

    module_name: str
    function_name: str

    def __post_init__(self) -> None:
        for field_name, value in tuple((field.name, getattr(self, field.name)) for field in dataclasses.fields(CallableImportIdentity)):
            if not isinstance(value, str) or not value.strip():
                raise ValueError(
                    f"CallableImportIdentity.{field_name} must be a non-empty string."
                )

    @classmethod
    def from_callable(cls, func: Callable[..., object]) -> CallableImportIdentity:
        """Return the import identity declared by a resolved callable object."""

        if not callable(func):
            raise TypeError(
                "Callable import identity requires a callable object, got "
                f"{type(func).__name__}."
            )
        return cls(
            module_name=func.__module__,
            function_name=func.__name__,
        )

    @property
    def import_path(self) -> str:
        """Return the complete import path for this callable."""

        return f"{self.module_name}.{self.function_name}"


class KeywordRuntimeParameter(RuntimeParameterDeclarationABC):
    """Reusable declaration for one runtime-owned keyword-only parameter."""

    parameter_name: ClassVar[str | None] = None
    annotation_type: ClassVar[Any] = inspect.Parameter.empty
    parameter_default: ClassVar[Any] = inspect.Parameter.empty

    @classmethod
    def require_parameter_name(cls) -> str:
        """Return the non-empty callable parameter name declared by the leaf."""

        parameter_name = cls.parameter_name
        if not isinstance(parameter_name, str) or not parameter_name.strip():
            raise ValueError(f"{cls.__name__} must declare parameter_name.")
        return parameter_name

    @classmethod
    def default_value(cls) -> Any:
        """Return the declared callable default."""

        return cls.parameter_default

    @classmethod
    def parameter(cls) -> inspect.Parameter:
        """Return the keyword-only signature parameter for this declaration."""

        return inspect.Parameter(
            cls.require_parameter_name(),
            inspect.Parameter.KEYWORD_ONLY,
            default=cls.default_value(),
            annotation=cls.annotation_type,
        )


class FunctionStepExecutionScope(str, Enum):
    """Lifecycle scope for one compiled FunctionStep callable."""

    AXIS = "axis"
    PLATE = "plate"

    @property
    def is_axis(self) -> bool:
        return self is FunctionStepExecutionScope.AXIS

    @property
    def is_plate(self) -> bool:
        return self is FunctionStepExecutionScope.PLATE

    def context_owns_outputs(self, *, metadata_writer: bool) -> bool:
        """Return whether one compiled context owns this invocation's outputs."""
        return self is FunctionStepExecutionScope.AXIS or metadata_writer

    @property
    def requires_parent_runtime_observation(self) -> bool:
        """Return whether worker records must survive for parent-side execution."""

        return self is FunctionStepExecutionScope.PLATE

    def canonical_return_count(self, outputs: Sequence[object], image_artifact_type: type) -> int:
        """Return how many leading return slots participate in canonical main-flow outputs."""
        if self is FunctionStepExecutionScope.PLATE:
            return min(1, len(outputs))
        if not outputs or not outputs[0].participates_in_main_flow:
            return 0
        canonical_count = 1
        if outputs[0].artifact_type is image_artifact_type:
            for spec in outputs[1:]:
                if (
                    not spec.participates_in_main_flow
                    or spec.artifact_type is not image_artifact_type
                ):
                    break
                canonical_count += 1
        return canonical_count

    def registry_processing_contract_for(
        self,
        fallback_contract: object,
    ) -> object | None:
        """Return fallback registry contract when this execution scope inherits it."""
        if self is FunctionStepExecutionScope.AXIS:
            return fallback_contract
        return None

    @classmethod
    def require_uniform(
        cls,
        contracts: Iterable[CallableContract],
    ) -> FunctionStepExecutionScope:
        """Return the one execution scope shared by all callable contracts."""
        scopes = tuple(contract.execution_scope for contract in contracts)
        if not scopes:
            return cls.AXIS
        first = scopes[0]
        if any(scope is not first for scope in scopes[1:]):
            raise ValueError(
                "FunctionStep callable pattern has mixed execution scopes; "
                "all invocation contracts must declare one uniform scope."
            )
        return first


class ImagePayloadConsumption(str, Enum):
    """How a callable consumes its primary image payload."""

    def __new__(cls, value: str, retain_single_input: bool):
        member = str.__new__(cls, value)
        member._value_ = value
        member._retain_single_input = retain_single_input
        return member

    NATURAL = ("natural", True)
    COMPOSED = ("composed", False)

    def compose_image_payload(
        self,
        owner_name: str,
        image_payloads: tuple[Any, ...],
        *,
        slice_contexts: Sequence[AlignedImageSliceContext] = (),
        stack_broadcast_source_indices: Sequence[int | None] = (),
    ) -> ImagePayloadComposition:
        """Admit primary sources to the original alignment/bundle algorithm."""


        return compose_aligned_image_payload(
            owner_name,
            image_payloads,
            slice_contexts=slice_contexts,
            stack_broadcast_source_indices=stack_broadcast_source_indices,
            retain_single_input=self._retain_single_input,
        )


def prepared_callable_signature(func: Callable[..., object]) -> inspect.Signature | None:
    """Admit an owned snapshot only for its exact semantic callable boundary."""
    raw = getattr(func, FunctionContractAttribute.raw_processing_function, None)
    if raw is not None and raw is not func:
        return None
    signature = getattr(func, FunctionContractAttribute.canonical_signature, None)
    if signature is not None and not isinstance(signature, inspect.Signature):
        raise TypeError("Prepared callable signature must be an inspect.Signature or None.")
    return signature


def callable_signature(func: Callable[..., object]) -> inspect.Signature:
    """Read the prepared exact ABI; unprepared wrapper/authoring views stay live."""
    signature = prepared_callable_signature(func)
    return inspect.signature(func) if signature is None else signature


def importable_submodule(module_name: str, function_name: str) -> ModuleType | None:
    """Return a same-named function submodule when the package exposes one."""
    try:
        return importlib.import_module(f"{module_name}.{function_name}")
    except ModuleNotFoundError as exc:
        if exc.name == f"{module_name}.{function_name}":
            return None
        raise


def importable_function(module_name: str, function_name: str) -> Callable | None:
    """Return a top-level importable function by explicit module namespace."""
    module = importlib.import_module(module_name)
    resolved = getattr(module, function_name, None)
    if callable(resolved):
        return resolved
    submodule = importable_submodule(module_name, function_name)
    if submodule is None:
        return None
    resolved = vars(submodule).get(function_name)
    if callable(resolved):
        return resolved
    return None


class CallableReferenceBase(ABC):
    """Nominal transport reference that resolves to its callable."""

    @abstractmethod
    def resolve(self) -> Callable:
        """Resolve this reference through its nominal transport authority."""

    @classmethod
    def resolve_callable(cls, func: Callable | CallableReferenceBase) -> Callable:
        """Resolve a callable reference or return a plain callable unchanged."""
        return func.resolve() if isinstance(func, cls) else func


class RegistryFunctionReferenceContract(CallableReferenceBase):
    """Contract shared by registry-backed callable references and RegistryService."""

    import_identity: CallableImportIdentity
    composite_key: str
    declaration_revision: str | None

    @property
    @abstractmethod
    def registry_name(self) -> str:
        """Return the registry owner derived from the canonical composite key."""

    @property
    @abstractmethod
    def original_module(self) -> str:
        """Return the declaration module from the sole import identity owner."""

    @property
    @abstractmethod
    def function_name(self) -> str:
        """Return the declaration name from the sole import identity owner."""

    @abstractmethod
    def require_current_declaration(self, resolved: Callable) -> Callable:
        """Return ``resolved`` only when its source proof matches compilation."""
