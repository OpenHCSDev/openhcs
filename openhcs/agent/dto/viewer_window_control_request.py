from __future__ import annotations

from dataclasses import dataclass, field, fields as dataclass_fields, replace
from typing import Self

from python_introspect import JsonValue, validate_annotated_dataclass
from zmqruntime.timeouts import OperationDeadline

from openhcs.agent.dto.execution_connection import ExecutionConnectionFields

VIEWER_WINDOW_CONTROL_TIMEOUT_MS_DEFAULT = 5000


@dataclass(frozen=True, slots=True, kw_only=True)
class ViewerWindowControlRequest(ExecutionConnectionFields):
    """Shared control-message request fields for running viewer windows."""

    timeout_ms: int = VIEWER_WINDOW_CONTROL_TIMEOUT_MS_DEFAULT
    include_response: bool = True
    operation_deadline: OperationDeadline | None = field(default=None, repr=False)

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
        if value is None or isinstance(value, dict):
            return value
        if isinstance(value, tuple):
            return value
        return tuple(value)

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
