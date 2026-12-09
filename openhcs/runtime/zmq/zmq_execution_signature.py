"""Typed request signatures for ZMQ execution and debug replay."""

from __future__ import annotations

import hashlib
import json
from collections.abc import Mapping
from dataclasses import dataclass
from typing import Any

from zmqruntime.messages import ExecuteRequest, MessageFields

from openhcs.core.config.config_document import ConfigDocumentCodec
from openhcs.core.config.pipeline_config import GlobalPipelineConfig, PipelineConfig
from openhcs.core.debug.debug_runtime import DebugExecutionConfig
from openhcs.runtime.zmq.zmq_auxiliary_params import (
    TransportRequestItems,
    ZMQAuxiliaryExecutionParams,
)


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

    @property
    def requires_compilation(self) -> bool:
        return self.compile_artifact_id is None

    def validate(self) -> None:
        if self.compile_only and self.compile_artifact_id:
            raise ValueError("compile_only and compile_artifact_id cannot both be set")


@dataclass(frozen=True, slots=True)
class ZMQExecutionConfigTransport:
    """Global-config source plus auxiliary transport params for request signatures."""

    config_params: dict | None = None
    config_code: str | None = None

    def compilation_config_params(self) -> dict[str, Any] | None:
        if self.config_params is None:
            return None
        return ZMQAuxiliaryExecutionParams.compilation_config_params(self.config_params)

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

    @property
    def requires_compilation(self) -> bool:
        return self.compile_control.requires_compilation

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
            self.config_transport.compilation_config_params()
        )

    @property
    def debug_replay_signature(self) -> str:

        return self.signature_for_config_params(
            DebugExecutionConfig.compatibility_config_params(
                self.config_transport.compilation_config_params()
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
