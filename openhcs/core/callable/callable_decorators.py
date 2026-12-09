from __future__ import annotations

from typing import Any

from python_introspect import RuntimeParameterDeclarationABC, add_parameter_exclusions

from openhcs.core.axes.axis_declarations import AxisRole
from openhcs.core.callable.callable_contract import (
    CallableContract,
    _callable_namespace,
    _mutable_callable_namespace,
)
from openhcs.core.callable.callable_declaration_values import ProcessingContractBase
from openhcs.core.callable.callable_declared_fields import (
    DeclaredCallable,
    DeclaredInstance,
)
from openhcs.core.callable.callable_request_binding import (
    CreatedPayloadAxis,
    PayloadAxisRequirement,
    PayloadAxisTransition,
    PreservedPayloadAxes,
)
from openhcs.core.callable.function_contract_metadata import FunctionContractAttribute
from openhcs.core.payload.aligned_image_execution_modes import ImagePayloadExecutionMode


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
