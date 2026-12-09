from __future__ import annotations

from collections.abc import Mapping
from dataclasses import dataclass
from enum import Enum
from pathlib import Path
from typing import Any

from openhcs.core.debug.debug_runtime import DebugExecutionConfig
from openhcs.core.execution.compiled_execution import CompiledExecutionBundle
from openhcs.core.orchestrator.execution_result import RuntimeObservationMode
from openhcs.runtime.runtime_util import observation_export_scope

TransportValue = (
    str
    | int
    | float
    | bool
    | None
    | Mapping[str, "TransportValue"]
    | tuple["TransportValue", ...]
)


TransportRequestItems = tuple[tuple[str, TransportValue], ...]


class ZMQAuxiliaryParamField(Enum):
    """Transport keys consumed as typed auxiliary execution inputs."""

    PARTITION_VALUES = "partition_values"
    RUNTIME_OBSERVATION_EXPORT_PATH = "runtime_observation_export_path"
    RUNTIME_OBSERVATION_EXPORT_SCOPE = "runtime_observation_export_scope"


@dataclass(frozen=True, slots=True)
class ZMQAuxiliaryExecutionParams:
    """Auxiliary execution options shared by the ordinary client and server."""

    partition_values: tuple[str, ...] | None = None
    debug_execution_config: DebugExecutionConfig | None = None
    runtime_observation_export_path: Path | None = None
    runtime_observation_export_scope: type[
        observation_export_scope.ZMQRuntimeObservationExportScope
    ] = observation_export_scope.ExportRuntimeValues

    def __post_init__(self) -> None:
        self.runtime_observation_export_scope.check_export_path(
            self.runtime_observation_export_path
        )

    def runtime_observation_mode_for(
        self,
        execution_bundle: CompiledExecutionBundle,
    ) -> type[RuntimeObservationMode]:
        """Resolve retention from compiled needs plus an explicit export request."""

        return RuntimeObservationMode.for_compiled_bundle(
            execution_bundle
        ).including_parent_requirement(
            self.runtime_observation_export_path is not None
            and self.runtime_observation_export_scope.retains_runtime_values
        )

    def explicit_partition_values(self) -> list[str] | None:
        """Return explicitly requested partition axis values, if declared."""

        if self.partition_values is None:
            return None
        return list(self.partition_values)

    def to_transport(self) -> dict[str, Any]:
        """Project explicitly requested options into zmqruntime config_params."""

        params: dict[str, Any] = {}
        if self.partition_values is not None:
            params[ZMQAuxiliaryParamField.PARTITION_VALUES.value] = list(self.partition_values)
        if self.debug_execution_config is not None:
            params.update(self.debug_execution_config.to_config_params())
        if self.runtime_observation_export_path is not None:
            params.update(self.runtime_observation_items())
        return params

    def runtime_observation_items(self) -> TransportRequestItems:
        """Project the complete observation-only field family, including defaults."""

        return (
            (
                ZMQAuxiliaryParamField.RUNTIME_OBSERVATION_EXPORT_PATH.value,
                (
                    None
                    if self.runtime_observation_export_path is None
                    else str(self.runtime_observation_export_path)
                ),
            ),
            (
                ZMQAuxiliaryParamField.RUNTIME_OBSERVATION_EXPORT_SCOPE.value,
                self.runtime_observation_export_scope.name,
            ),
        )

    @classmethod
    def compilation_config_params(
        cls, config_params: Mapping[str, Any]
    ) -> dict[str, Any] | None:
        """Exclude only fields owned by the runtime observation projection."""

        auxiliary = cls.from_transport(config_params)
        observation_fields = dict(auxiliary.runtime_observation_items())
        return {
            key: value
            for key, value in config_params.items()
            if key not in observation_fields
        } or None

    @classmethod
    def from_transport(
        cls,
        config_params: Mapping[str, Any] | None,
    ) -> ZMQAuxiliaryExecutionParams:
        if not config_params:
            return cls()
        return cls(
            partition_values=cls._partition_values_from_transport(config_params),
            debug_execution_config=cls._debug_config_from_transport(config_params),
            runtime_observation_export_path=cls._path_from_transport(config_params),
            runtime_observation_export_scope=cls._scope_from_transport(config_params),
        )

    @staticmethod
    def _scope_from_transport(
        config_params: Mapping[str, Any],
    ) -> type[observation_export_scope.ZMQRuntimeObservationExportScope]:
        value = config_params.get(
            ZMQAuxiliaryParamField.RUNTIME_OBSERVATION_EXPORT_SCOPE.value
        )
        if value is None:
            return observation_export_scope.ExportRuntimeValues
        return observation_export_scope.ZMQRuntimeObservationExportScope.named(value)

    @staticmethod
    def _partition_values_from_transport(
        config_params: Mapping[str, Any],
    ) -> tuple[str, ...] | None:
        partition_values = config_params.get(
            ZMQAuxiliaryParamField.PARTITION_VALUES.value
        )
        if partition_values is None:
            return None
        if isinstance(partition_values, (list, tuple)):
            return tuple(str(axis_id) for axis_id in partition_values)
        raise TypeError(
            f"ZMQ config_params partition_values must be a concrete axis-id sequence, got {type(partition_values).__name__}."
        )

    @staticmethod
    def _debug_config_from_transport(
        config_params: Mapping[str, Any],
    ) -> DebugExecutionConfig | None:

        payload = config_params.get(DebugExecutionConfig.CONFIG_PARAMS_KEY)
        if payload is None:
            return None
        return DebugExecutionConfig.from_payload(payload)

    @staticmethod
    def _path_from_transport(config_params: Mapping[str, Any]) -> Path | None:
        value = config_params.get(
            ZMQAuxiliaryParamField.RUNTIME_OBSERVATION_EXPORT_PATH.value
        )
        if value is None:
            return None
        if isinstance(value, Path):
            return value
        if isinstance(value, str):
            return Path(value)
        raise TypeError(
            f"ZMQ config_params runtime observation export path must be a path string, got {type(value).__name__}."
        )
