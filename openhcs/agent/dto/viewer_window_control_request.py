from __future__ import annotations

from dataclasses import dataclass, field, fields as dataclass_fields, replace
from typing import Self

from formbridge.contracts import (
    AGENT_REQUEST_FACTORY_EXCLUDED_METADATA_KEY,
    AgentDataclassCliRequest,
)
from python_introspect import JsonValue, to_jsonable, validate_annotated_dataclass
from zmqruntime.timeouts import OperationDeadline

from openhcs.agent.dto.execution_connection import ExecutionConnectionFields

VIEWER_WINDOW_CONTROL_TIMEOUT_MS_DEFAULT = 5000


@dataclass(frozen=True, slots=True, kw_only=True)
class ViewerWindowControlRequest(ExecutionConnectionFields, AgentDataclassCliRequest):
    """Shared control-message request fields for running viewer windows."""

    timeout_ms: int = VIEWER_WINDOW_CONTROL_TIMEOUT_MS_DEFAULT
    include_response: bool = field(
        default=True,
        metadata={AGENT_REQUEST_FACTORY_EXCLUDED_METADATA_KEY: True},
    )
    operation_deadline: OperationDeadline | None = field(
        default=None,
        repr=False,
        metadata={AGENT_REQUEST_FACTORY_EXCLUDED_METADATA_KEY: True},
    )

    def start_operation(self) -> Self:
        return replace(self, operation_deadline=self.control_deadline())

    @classmethod
    def strip_wire_deadline(cls, payload: object) -> object:
        """Strip any sender-local deadline before serializing a control payload."""
        if isinstance(payload, cls):
            return replace(payload, operation_deadline=None)
        return payload

    def _admit_with_deadline(self, deadline: OperationDeadline) -> Self:
        validate_annotated_dataclass(self)
        if self.operation_deadline is not None:
            raise ValueError(
                "A control payload cannot carry a sender-host deadline."
            )
        return replace(self, operation_deadline=deadline)

    @classmethod
    def admit_wire_payload(cls, payload: object, deadline: OperationDeadline) -> object:
        """Validate a received control payload and stamp its host-local deadline."""
        if isinstance(payload, cls):
            return payload._admit_with_deadline(deadline)
        return payload

    def control_deadline(self) -> OperationDeadline:
        return self.operation_deadline or OperationDeadline.after_milliseconds(
            self.timeout_ms, operation="viewer control request",
        )

    @classmethod
    def factory_injected_field_names(cls) -> frozenset[str]:
        connection_field_names = frozenset(
            field.name for field in dataclass_fields(ExecutionConnectionFields)
        )
        timeout_field_names = frozenset(
            field.name
            for field in dataclass_fields(cls)
            if field.default == VIEWER_WINDOW_CONTROL_TIMEOUT_MS_DEFAULT
        )
        return connection_field_names | timeout_field_names

    @staticmethod
    def axis_indices_from_fields(
        value: tuple[int, ...] | list[int] | dict[str, int] | None,
    ) -> tuple[int, ...] | dict[str, int] | None:
        if isinstance(value, list):
            return tuple(value)
        return value

    @staticmethod
    def axis_indices_to_tool_value(
        value: tuple[int, ...] | dict[str, int] | None,
    ) -> list[int] | dict[str, int] | None:
        if isinstance(value, tuple):
            return list(value)
        return value

    @staticmethod
    def labels_from_fields(
        value: tuple[str, ...] | list[str],
    ) -> tuple[str, ...]:
        return tuple(value)

    def connection_tool_arguments(self) -> dict[str, JsonValue]:
        payload: dict[str, JsonValue] = {"host": self.connection.host}
        if self.connection.port is not None:
            payload["port"] = self.connection.port
        if self.connection.transport_mode is not None:
            payload["transport_mode"] = self.connection.transport_mode_value()
        if self.timeout_ms != VIEWER_WINDOW_CONTROL_TIMEOUT_MS_DEFAULT:
            payload["timeout_ms"] = self.timeout_ms
        return payload

    def as_tool_arguments(self) -> dict[str, JsonValue]:
        return {**self.connection_tool_arguments(), **self.option_tool_arguments()}

    @classmethod
    def option_parameter_names(cls) -> tuple[str, ...]:
        """Factory parameters that are this request's own options, not control fields."""
        control_field_names = frozenset(
            control_field.name
            for control_field in dataclass_fields(ViewerWindowControlRequest)
        )
        return tuple(
            parameter.name
            for parameter in cls.request_factory_parameters()
            if parameter.name not in control_field_names
        )

    def option_tool_arguments(self) -> dict[str, JsonValue]:
        """Each option field, encoded as one tool argument."""
        return {
            name: to_jsonable(getattr(self, name))
            for name in self.option_parameter_names()
        }


class FlattenedOptionsViewerRequest(ViewerWindowControlRequest):
    """Request whose tool arguments are the fields of its option objects, flattened."""

    __slots__ = ()

    def option_tool_arguments(self) -> dict[str, JsonValue]:
        return {
            key: value
            for name in self.option_parameter_names()
            for key, value in to_jsonable(getattr(self, name)).items()
        }
