"""Typed request signatures for ZMQ execution and debug replay."""

from __future__ import annotations

import hashlib
import json
from abc import ABC
from collections.abc import Mapping
from dataclasses import dataclass
from enum import Enum
from pathlib import Path
from typing import Any

from zmqruntime.messages import ExecuteRequest, MessageFields

from openhcs.core.config.config_document import ConfigDocumentCodec
from openhcs.core.config.pipeline_config import GlobalPipelineConfig, PipelineConfig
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


class PartitionValuesPresence2(ABC):
    """Presence family for partition_values in ZMQAuxiliaryExecutionParams._partition_values_from_transport."""

    def for_partition_values_partition_values_from_transport(self) -> tuple[str, ...] | None:
        """Apply partition_values presence in ZMQAuxiliaryExecutionParams._partition_values_from_transport."""
        pass

    @classmethod
    def from_optional(cls, value: list[str] | tuple[str, ...] | str | int | None) -> PartitionValuesPresence2:
        return AbsentPartitionValuesPresence2() if value is None else HeldPartitionValuesPresence2(value)


@dataclass(frozen=True)
class AbsentPartitionValuesPresence2(PartitionValuesPresence2):
    """Absent `PartitionValuesPresence2` carrying no value."""


@dataclass(frozen=True)
class HeldPartitionValuesPresence2(PartitionValuesPresence2):
    """Held `PartitionValuesPresence2` carrying its present value."""

    value: list[str] | tuple[str, ...] | str | int

    def for_partition_values_partition_values_from_transport(self) -> tuple[str, ...] | None:
        if isinstance(self.value, list):
            return tuple((str(axis_id) for axis_id in self.value))
        if isinstance(self.value, tuple):
            return tuple((str(axis_id) for axis_id in self.value))
        raise TypeError(f'ZMQ config_params partition_values must be a concrete axis-id sequence, got {type(self.value).__name__}.')


class ValuePresence18(ABC):
    """Presence family for value in ZMQAuxiliaryExecutionParams._path_from_transport."""

    def for_value_path_from_transport(self) -> Path | None:
        """Apply value presence in ZMQAuxiliaryExecutionParams._path_from_transport."""
        pass

    @classmethod
    def from_optional(cls, value: str | Path | None) -> ValuePresence18:
        return AbsentValuePresence18() if value is None else HeldValuePresence18(value)


@dataclass(frozen=True)
class AbsentValuePresence18(ValuePresence18):
    """Absent `ValuePresence18` carrying no value."""


@dataclass(frozen=True)
class HeldValuePresence18(ValuePresence18):
    """Held `ValuePresence18` carrying its present value."""

    value: str | Path

    def for_value_path_from_transport(self) -> Path | None:
        if isinstance(self.value, Path):
            return self.value
        if isinstance(self.value, str):
            return Path(self.value)
        raise TypeError(f'ZMQ config_params runtime observation export path must be a path string, got {type(self.value).__name__}.')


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
        cls, config_params: Mapping[str, Any] | None
    ) -> dict[str, Any] | None:
        """Exclude only fields owned by the runtime observation projection."""

        auxiliary = cls.from_transport(config_params)
        if config_params is None:
            return None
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
            partition_values=cls._partition_values_from_transport(
                PartitionValuesPresence2.from_optional(config_params.get(ZMQAuxiliaryParamField.PARTITION_VALUES.value))
            ),
            debug_execution_config=cls._debug_config_from_transport(config_params),
            runtime_observation_export_path=cls._path_from_transport(
                ValuePresence18.from_optional(config_params.get(
                    ZMQAuxiliaryParamField.RUNTIME_OBSERVATION_EXPORT_PATH.value
                ))
            ),
            runtime_observation_export_scope=cls._scope_from_transport(
                config_params.get(
                    ZMQAuxiliaryParamField.RUNTIME_OBSERVATION_EXPORT_SCOPE.value
                )
            ),
        )

    @staticmethod
    def _scope_from_transport(
        value: str | None,
    ) -> type[observation_export_scope.ZMQRuntimeObservationExportScope]:
        if value is None:
            return observation_export_scope.ExportRuntimeValues
        return observation_export_scope.ZMQRuntimeObservationExportScope.named(value)

    @staticmethod
    def _partition_values_from_transport(
        partition_values: PartitionValuesPresence2,
    ) -> tuple[str, ...] | None:
        return partition_values.for_partition_values_partition_values_from_transport()

    @staticmethod
    def _debug_config_from_transport(
        config_params: Mapping[str, Any],
    ) -> DebugExecutionConfig | None:

        payload = config_params.get(DebugExecutionConfig.CONFIG_PARAMS_KEY)
        if payload is None:
            return None
        return DebugExecutionConfig.from_payload(payload)

    @staticmethod
    def _path_from_transport(value: ValuePresence18) -> Path | None:
        return value.for_value_path_from_transport()


@dataclass(frozen=True, slots=True)
class OpenHCSExecutionConfigBundle:
    """Global execution context plus the config projected from a pipeline document."""

    global_pipeline: GlobalPipelineConfig
    pipeline: PipelineConfig


@dataclass(frozen=True, slots=True)
class ZMQExecutionIdentity:
    """Subject and source-selection identity shared by client and server."""

    subject_id: str
    execution_subject_id: str | None = None
    selected_pipeline_path: str | None = None

    def signature_items(self) -> TransportRequestItems:
        return (
            (MessageFields.SUBJECT_ID, self.subject_id),
            (MessageFields.EXECUTION_SUBJECT_ID, self.execution_subject_id),
            (MessageFields.SELECTED_PIPELINE_PATH, self.selected_pipeline_path),
        )


@dataclass(frozen=True, slots=True)
class ZMQExecutionCompileControl:
    """Compile-mode controls shared by client and server requests."""

    compile_artifact_id: str | None = None
    compile_only: bool = False

    @classmethod
    def from_execute_request(
        cls,
        request: ExecuteRequest,
    ) -> ZMQExecutionCompileControl:
        return cls(
            compile_artifact_id=request.compile_artifact_id,
            compile_only=request.compile_only,
        )

    def as_compile_request(self) -> ZMQExecutionCompileControl:
        return ZMQExecutionCompileControl(
            compile_artifact_id=self.compile_artifact_id,
            compile_only=True,
        )

    def as_execution_request(
        self, compile_artifact_id: str
    ) -> ZMQExecutionCompileControl:
        if not compile_artifact_id:
            raise ValueError("compile_artifact_id cannot be empty")
        return ZMQExecutionCompileControl(compile_artifact_id=compile_artifact_id)

    def validate(self) -> None:
        if self.compile_only and self.compile_artifact_id:
            raise ValueError("compile_only and compile_artifact_id cannot both be set")


@dataclass(frozen=True, slots=True)
class ZMQExecutionConfigTransport:
    """Global-config source plus auxiliary transport params for request signatures."""

    config_params: dict | None = None
    config_code: str | None = None

    @classmethod
    def from_execute_request(
        cls,
        request: ExecuteRequest,
    ) -> ZMQExecutionConfigTransport:
        return cls(
            config_params=request.config_params,
            config_code=request.config_code,
        )

    def signature_items(self, config_params: dict | None) -> TransportRequestItems:
        return (
            (MessageFields.CONFIG_PARAMS, config_params),
            (MessageFields.CONFIG_CODE, self.config_code),
        )


class SubjectIdSelectedPipelinePathMixin:
    """Shared subject_id, selected_pipeline_path, compile_artifact_id declarations."""

    __slots__ = ()

    @property
    def subject_id(self) -> str:
        return self.identity.subject_id

    @property
    def selected_pipeline_path(self) -> str | None:
        return self.identity.selected_pipeline_path

    @property
    def compile_artifact_id(self) -> str | None:
        return self.compile_control.compile_artifact_id


@dataclass(frozen=True, kw_only=True)
class ZMQExecutionRequestCoreFields:
    """Shared execution identity, compile control, and pipeline code."""

    identity: ZMQExecutionIdentity
    compile_control: ZMQExecutionCompileControl
    pipeline_code: str


@dataclass(frozen=True, slots=True, kw_only=True)
class ZMQExecutionRequestPayload(
    ZMQExecutionRequestCoreFields,
    SubjectIdSelectedPipelinePathMixin,
):
    """Normalized execution request fields used by server execution phases."""

    config_transport: ZMQExecutionConfigTransport
    client_address: str | None = None

    @classmethod
    def from_execute_request(
        cls,
        request: ExecuteRequest,
    ) -> ZMQExecutionRequestPayload:
        return cls(
            identity=ZMQExecutionIdentity(
                subject_id=request.subject_id,
                execution_subject_id=request.execution_subject_id,
                selected_pipeline_path=request.selected_pipeline_path,
            ),
            pipeline_code=request.pipeline_code,
            config_transport=ZMQExecutionConfigTransport.from_execute_request(request),
            compile_control=ZMQExecutionCompileControl.from_execute_request(request),
            client_address=request.client_address,
        )

    @property
    def execution_subject_id(self) -> str | None:
        return self.identity.execution_subject_id

    @property
    def config_code(self) -> str | None:
        return self.config_transport.config_code

    @property
    def compile_only(self) -> bool:
        return self.compile_control.compile_only

    def resolve_compiled_artifact(self, artifacts: Mapping[str, Any]) -> Any | None:
        """Resolve the declared compile artifact when this request targets one."""
        artifact_id = self.compile_artifact_id
        if artifact_id is None:
            return None
        artifact = artifacts.get(artifact_id)
        if artifact is None:
            raise ValueError(
                f"Missing compile artifact '{artifact_id}'. "
                "Re-run compilation before execution."
            )
        return artifact

    @property
    def request_signature(self) -> str:
        return self.signature_for_config_params(self.config_transport.config_params)

    @property
    def compilation_signature(self) -> str:
        return self.signature_for_config_params(
            ZMQAuxiliaryExecutionParams.compilation_config_params(self.config_transport.config_params)
        )

    @property
    def debug_replay_signature(self) -> str:

        return self.signature_for_config_params(
            DebugExecutionConfig.compatibility_config_params(
                ZMQAuxiliaryExecutionParams.compilation_config_params(
                    self.config_transport.config_params
                )
            )
        )

    @property
    def pipeline_sha(self) -> str:
        return hashlib.sha256(self.pipeline_code.encode("utf-8")).hexdigest()[:12]

    def signature_for_config_params(self, config_params: dict | None) -> str:
        payload = dict(
            self.identity.signature_items()
            + ((MessageFields.PIPELINE_CODE, self.pipeline_code),)
            + self.config_transport.signature_items(config_params)
        )
        canonical = json.dumps(payload, sort_keys=True, separators=(",", ":"))
        return hashlib.sha256(canonical.encode("utf-8")).hexdigest()

    def for_request_payload_resolve_request_config(self, pipeline_config: PipelineConfig) -> OpenHCSExecutionConfigBundle:
        """Handle request_payload presence for ZMQExecutionServer._resolve_request_config."""
        if self.config_code is not None:
            global_config = ConfigDocumentCodec.from_source(self.config_code, expected_config_type=GlobalPipelineConfig)
            return OpenHCSExecutionConfigBundle(global_pipeline=global_config, pipeline=pipeline_config)
        raise ValueError('config_code is required for execution config resolution')
