from __future__ import annotations

import inspect
from collections.abc import Callable
from dataclasses import MISSING, asdict, dataclass, fields, is_dataclass
from functools import wraps
from types import MappingProxyType
from typing import Any, Mapping

from python_introspect import RuntimeParameterDeclarationABC, add_parameter_exclusions

from openhcs.core.axes.axis_declarations import AxisRole
from openhcs.core.callable.callable_contract import (
    CallableContract,
    CallableProjection,
    _callable_namespace,
    _mutable_callable_namespace,
)
from openhcs.core.callable.callable_declaration_values import ProcessingContractBase
from openhcs.core.callable.callable_declared_fields import (
    DeclaredCallable,
    DeclaredInstance,
)
from openhcs.core.callable.callable_request_binding import (
    CallableRequestBinding,
    CreatedPayloadAxis,
    PayloadAxisRequirement,
    PayloadAxisTransition,
    PreservedPayloadAxes,
)
from openhcs.core.callable.function_contract_metadata import FunctionContractAttribute
from openhcs.core.payload.aligned_image_execution_modes import ImagePayloadExecutionMode


@dataclass(frozen=True)
class RequestParameterName:
    """Validated implementation parameter name for callable request binding."""

    value: str

    def __post_init__(self) -> None:
        if not self.value:
            raise ValueError("request_parameter must be a non-empty string.")


@dataclass(frozen=True)
class RequestPublicFieldSelection:
    """Validated public request field selection."""

    request_type: type[object]
    field_names: tuple[str, ...] | None = None

    @property
    def names(self) -> tuple[str, ...]:
        if self.field_names is None:
            return tuple(field.name for field in fields(self.request_type))
        return tuple(self.field_names)


def callable_request(
    request_type: type[object],
    *,
    request_parameter: str = "request",
    public_fields: tuple[str, ...] | None = None,
    public_defaults: Mapping[str, Any] | object = MappingProxyType({}),
) -> Callable[[Callable[..., Any]], Callable[..., Any]]:
    """Expose request-record fields as the public callable signature."""
    if not is_dataclass(request_type):
        raise TypeError(
            "callable_request request_type must be a dataclass type, "
            f"got {request_type!r}."
        )
    binding = CallableRequestBinding.from_dataclass(
        request_type=request_type,
        request_parameter=RequestParameterName(request_parameter).value,
        public_fields=RequestPublicFieldSelection(
            request_type=request_type,
            field_names=public_fields,
        ).names,
        public_defaults=_public_defaults_mapping(public_defaults),
    )

    def decorator(func: Callable[..., Any]) -> Callable[..., Any]:
        implementation_signature = inspect.signature(func)
        if request_parameter not in implementation_signature.parameters:
            raise ValueError(
                f"{func.__name__} must declare request parameter {request_parameter!r}."
            )
        public_signature = _request_public_signature(
            func,
            binding,
            implementation_signature,
        )

        @wraps(func)
        def wrapper(*args: Any, **kwargs: Any) -> Any:
            bound = public_signature.bind(*args, **kwargs)
            bound.apply_defaults()
            return func(**binding.implementation_kwargs(bound.arguments))

        wrapper_namespace = _mutable_callable_namespace(wrapper)
        wrapper_namespace.pop(FunctionContractAttribute.canonical_signature, None)
        wrapper_namespace.pop(FunctionContractAttribute.raw_runtime_signature, None)
        wrapper_namespace[FunctionContractAttribute.callable_request_binding] = binding
        wrapper_namespace["__signature__"] = public_signature
        return wrapper

    return decorator


def _public_defaults_mapping(
    public_defaults: Mapping[str, Any] | object,
) -> Mapping[str, Any]:
    """Return request public defaults as a mapping."""
    if isinstance(public_defaults, Mapping):
        return public_defaults
    if is_dataclass(public_defaults) and not isinstance(public_defaults, type):
        return asdict(public_defaults)
    raise TypeError(
        "public_defaults must be a mapping or dataclass instance; "
        f"got {type(public_defaults).__name__}."
    )


def _attach_optional_metadata(
    func: Any,
    *,
    field_name: str,
    value: object,
    kind: type,
) -> None:
    """Validate and attach one optional declaration."""

    if value is None:
        return
    _mutable_callable_namespace(func)[field_name] = DeclaredInstance(kind).read(
        value, owner=field_name,
    )


def attach_callable_contract_metadata(
    func: Any,
    *,
    processing_contract: type[ProcessingContract] | None = None,
    raw_processing_function: Any | None = None,
    prepare: Any | None = None,
    runtime_image_execution_mode: type[ImagePayloadExecutionMode] | None = None,
    runtime_bound_parameters: tuple[type[RuntimeParameterDeclarationABC], ...] = (),
    payload_axis_requirement: PayloadAxisRequirement | None = None,
    payload_axis_transition: PayloadAxisTransition | None = None,
) -> None:
    """Attach OpenHCS callable metadata used by compiler/runtime phases."""
    _mutable_callable_namespace(func).pop(FunctionContractAttribute.canonical_signature, None)
    _mutable_callable_namespace(func).pop(FunctionContractAttribute.raw_runtime_signature, None)
    if processing_contract is not None:
        if not (
            isinstance(processing_contract, type)
            and issubclass(processing_contract, ProcessingContractBase)
        ):
            raise TypeError(
                "processing_contract must be a ProcessingContract class, "
                f"got {processing_contract!r}."
            )
        # A contract already on the callable (an inner declaration) is kept.
        _mutable_callable_namespace(func).setdefault(
            FunctionContractAttribute.processing_contract, processing_contract
        )
    if raw_processing_function is not None:
        if not callable(raw_processing_function):
            raise TypeError(
                "raw_processing_function must be callable, "
                f"got {type(raw_processing_function).__name__}."
            )
        namespace = _mutable_callable_namespace(func)
        namespace[FunctionContractAttribute.raw_processing_function] = (
            raw_processing_function
        )
        raw_prepare = DeclaredCallable().read(
            _callable_namespace(raw_processing_function).get(
                FunctionContractAttribute.processing_prepare
            ),
            owner="raw_processing_function prepare hook",
        )
        if (
            raw_prepare is not None
            and FunctionContractAttribute.processing_prepare not in namespace
        ):
            namespace[FunctionContractAttribute.processing_prepare] = raw_prepare
    _attach_runtime_bound_parameter_metadata(
        func,
        runtime_bound_parameters,
        source=raw_processing_function,
    )
    if prepare is not None:
        if not callable(prepare):
            raise TypeError(f"prepare must be callable, got {type(prepare).__name__}.")
        _mutable_callable_namespace(func)[
            FunctionContractAttribute.processing_prepare
        ] = prepare
    if runtime_image_execution_mode is not None:
        if not (
            isinstance(runtime_image_execution_mode, type)
            and issubclass(runtime_image_execution_mode, ImagePayloadExecutionMode)
        ):
            raise TypeError(
                "runtime_image_execution_mode must be an ImagePayloadExecutionMode "
                f"class, got {runtime_image_execution_mode!r}."
            )
        _mutable_callable_namespace(func)[
            FunctionContractAttribute.runtime_image_execution_mode
        ] = runtime_image_execution_mode
    _attach_optional_metadata(
        func,
        field_name=FunctionContractAttribute.payload_axis_requirement,
        value=payload_axis_requirement,
        kind=PayloadAxisRequirement,
    )
    _attach_optional_metadata(
        func,
        field_name=FunctionContractAttribute.payload_axis_transition,
        value=payload_axis_transition,
        kind=PayloadAxisTransition,
    )

    _project_runtime_owned_parameter_exclusions(func)


def _project_runtime_owned_parameter_exclusions(func: Any) -> None:
    """Project contract-owned runtime parameters into generic introspection."""

    add_parameter_exclusions(
        func,
        CallableContract.from_callable(func).runtime_owned_parameter_names,
    )


def _attach_runtime_bound_parameter_metadata(
    func: Any,
    parameter_types: tuple[type[RuntimeParameterDeclarationABC], ...],
    *,
    source: Any | None,
) -> None:
    """Merge runtime-bound parameter declarations into callable metadata."""
    attribute = FunctionContractAttribute.runtime_bound_parameters
    ordered: list[type[RuntimeParameterDeclarationABC]] = []
    seen_names: set[str] = set()
    for owner in (source, func):
        if owner is None:
            continue
        for parameter_type in vars(owner).get(attribute, ()):
            _append_runtime_parameter_type(parameter_type, ordered, seen_names)
    for parameter_type in parameter_types:
        _append_runtime_parameter_type(parameter_type, ordered, seen_names)
    if ordered:
        _mutable_callable_namespace(func)[attribute] = tuple(ordered)


def _append_runtime_parameter_type(
    parameter_type: object,
    ordered: list[type[RuntimeParameterDeclarationABC]],
    seen_names: set[str],
) -> None:
    declaration = RuntimeParameterDeclarationABC.require_declaration_type(
        parameter_type,
        boundary="runtime_bound_parameters",
    )
    parameter_name = declaration.require_parameter_name()
    if parameter_name in seen_names:
        return
    ordered.append(declaration)
    seen_names.add(parameter_name)


def processing_prepare(*targets: Any) -> Any:
    """Declare a preparation callable for one or more processing callables.

    This keeps preparation binding explicit and colocated with the prepare
    function definition instead of relying on tail-end attribute assignment.
    """
    if not targets:
        raise ValueError("processing_prepare requires at least one target callable.")
    for target in targets:
        if not callable(target):
            raise TypeError(
                "processing_prepare targets must be callable, "
                f"got {type(target).__name__}."
            )

    def decorator(prepare: Any) -> Any:
        if not callable(prepare):
            raise TypeError(
                "processing_prepare can only decorate callables, "
                f"got {type(prepare).__name__}."
            )
        for target in targets:
            attach_processing_prepare(target, prepare)
        return prepare

    return decorator


def attach_processing_prepare(func: Any, prepare: Any) -> None:
    """Attach preparation metadata across a decorated callable family."""
    if not callable(func):
        raise TypeError(
            "attach_processing_prepare target must be callable, "
            f"got {type(func).__name__}."
        )
    if not callable(prepare):
        raise TypeError(
            "attach_processing_prepare prepare must be callable, "
            f"got {type(prepare).__name__}."
        )
    for target in CallableProjection.from_callable(func).prepare_targets():
        namespace = _mutable_callable_namespace(target)
        namespace.pop(FunctionContractAttribute.canonical_signature, None)
        namespace.pop(FunctionContractAttribute.raw_runtime_signature, None)
        namespace[FunctionContractAttribute.processing_prepare] = prepare


def runtime_image_execution_mode(
    mode: type[ImagePayloadExecutionMode],
) -> Any:
    """Declare the image execution mode the compiler should preserve."""
    if not (isinstance(mode, type) and issubclass(mode, ImagePayloadExecutionMode)):
        raise TypeError(
            "runtime_image_execution_mode mode must be an ImagePayloadExecutionMode "
            f"class, got {mode!r}."
        )

    def decorator(func: Any) -> Any:
        _mutable_callable_namespace(func)[
            FunctionContractAttribute.runtime_image_execution_mode
        ] = mode
        return func

    return decorator


def requires_payload_axis(role: type[AxisRole]) -> Any:
    """Declare that the primary image must carry a payload axis with ``role``."""

    requirement = PayloadAxisRequirement(role)

    def decorator(func: Any) -> Any:
        attach_callable_contract_metadata(func, payload_axis_requirement=requirement)
        return func

    return decorator


def preserves_payload_axes(func: Any) -> Any:
    """Declare that a callable's output keeps its input's payload axes."""

    attach_callable_contract_metadata(
        func,
        payload_axis_transition=PreservedPayloadAxes(),
    )
    return func


def creates_payload_axis(role: type[AxisRole]) -> Any:
    """Declare that a callable's output carries a new payload axis with ``role``."""

    transition = CreatedPayloadAxis(role)

    def decorator(func: Any) -> Any:
        attach_callable_contract_metadata(func, payload_axis_transition=transition)
        return func

    return decorator


def _request_public_signature(
    func: Callable[..., Any],
    binding: CallableRequestBinding,
    implementation_signature: inspect.Signature,
) -> inspect.Signature:
    """Return the public signature with request fields expanded."""
    defaults = binding.public_defaults_dict
    annotations = binding.public_annotations_dict
    request_parameters = tuple(
        inspect.Parameter(
            field_name,
            inspect.Parameter.POSITIONAL_OR_KEYWORD,
            default=_request_field_default(binding.request_type, field_name, defaults),
            annotation=annotations.get(field_name, inspect.Parameter.empty),
        )
        for field_name in binding.public_fields
    )
    local_parameters = tuple(
        parameter
        for name, parameter in implementation_signature.parameters.items()
        if name != binding.request_parameter
    )
    return inspect.Signature(
        parameters=(*request_parameters, *local_parameters),
        return_annotation=implementation_signature.return_annotation,
    )


def _request_field_default(
    request_type: type[object],
    field_name: str,
    public_defaults: Mapping[str, Any],
) -> Any:
    """Return the public default for one request field."""
    if field_name in public_defaults:
        return public_defaults[field_name]
    field_by_name = {field.name: field for field in fields(request_type)}
    field = field_by_name[field_name]
    if field.default is not MISSING:
        return field.default
    if field.default_factory is not MISSING:  # type: ignore[comparison-overlap]
        return field.default_factory()  # type: ignore[misc]
    return inspect.Parameter.empty
