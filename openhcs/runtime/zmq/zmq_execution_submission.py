from __future__ import annotations

import hashlib
from collections.abc import Mapping, Sequence
from copy import deepcopy
from dataclasses import dataclass, replace
from pathlib import Path
from typing import TypeAlias

from zmqruntime.messages import ExecuteRequest

from openhcs.core.config.config_document import ConfigDocumentCodec
from openhcs.core.config.pipeline_config import GlobalPipelineConfig
from openhcs.core.io.pipeline_document import PipelineDocument, PipelineDocumentCodec
from openhcs.runtime.zmq.zmq_auxiliary_params import ZMQAuxiliaryExecutionParams
from openhcs.runtime.zmq.zmq_config import OpenHCSZMQConfig
from openhcs.runtime.zmq.zmq_execution_signature import (
    SubjectIdSelectedPipelinePathMixin,
    ZMQExecutionCompileControl,
    ZMQExecutionConfigTransport,
    ZMQExecutionIdentity,
    ZMQExecutionRequestCoreFields,
    ZMQExecutionRequestPayload,
)

ZMQScalar: TypeAlias = str | int | float | bool | None


ZMQValue: TypeAlias = ZMQScalar | Mapping[str, "ZMQValue"] | Sequence["ZMQValue"]


ZMQParams: TypeAlias = Mapping[str, ZMQValue]


SubjectIdentifier: TypeAlias = str | Path


def _optional_subject_identifier(value: SubjectIdentifier | None) -> str | None:
    if value is None:
        return None
    return str(value)


@dataclass(init=False)
class OpenHCSExecutionSubmission(SubjectIdSelectedPipelinePathMixin):
    """Nominal client-side submission payload for OpenHCS ZMQ execution."""

    identity: ZMQExecutionIdentity
    pipeline_document: PipelineDocument
    global_pipeline_config: GlobalPipelineConfig
    config_boundary: ZMQConfigParamsBoundary
    compile_control: ZMQExecutionCompileControl = ZMQExecutionCompileControl()

    def __init__(
        self,
        *,
        subject_id: SubjectIdentifier,
        pipeline_document: PipelineDocument,
        global_config: GlobalPipelineConfig,
        execution_subject_id: SubjectIdentifier | None = None,
        selected_pipeline_path: SubjectIdentifier | None = None,
        config_params: ZMQParams | None = None,
        compile_artifact_id: str | None = None,
        compile_only: bool = False,
    ) -> None:
        normalized_document = PipelineDocumentCodec.from_values(
            pipeline_config=pipeline_document.pipeline_config,
            pipeline_steps=pipeline_document.pipeline_steps,
        )
        normalized_document = normalized_document.read_from(
            pipeline_document.source_text
        )
        self._set_parts(
            identity=ZMQExecutionIdentity(
                subject_id=str(subject_id),
                execution_subject_id=_optional_subject_identifier(execution_subject_id),
                selected_pipeline_path=_optional_subject_identifier(
                    selected_pipeline_path
                ),
            ),
            pipeline_document=normalized_document,
            global_pipeline_config=global_config,
            config_boundary=ZMQConfigParamsBoundary(config_params),
            compile_control=ZMQExecutionCompileControl(
                compile_artifact_id=compile_artifact_id,
                compile_only=compile_only,
            ),
        )

    @classmethod
    def _from_parts(
        cls,
        *,
        identity: ZMQExecutionIdentity,
        pipeline_document: PipelineDocument,
        global_pipeline_config: GlobalPipelineConfig,
        config_boundary: ZMQConfigParamsBoundary,
        compile_control: ZMQExecutionCompileControl,
    ) -> OpenHCSExecutionSubmission:
        submission = cls.__new__(cls)
        submission._set_parts(
            identity=identity,
            pipeline_document=pipeline_document,
            global_pipeline_config=global_pipeline_config,
            config_boundary=config_boundary,
            compile_control=compile_control,
        )
        return submission

    def _set_parts(
        self,
        *,
        identity: ZMQExecutionIdentity,
        pipeline_document: PipelineDocument,
        global_pipeline_config: GlobalPipelineConfig,
        config_boundary: ZMQConfigParamsBoundary,
        compile_control: ZMQExecutionCompileControl,
    ) -> None:
        self.identity = identity
        self.pipeline_document = pipeline_document
        self.global_pipeline_config = global_pipeline_config
        self.config_boundary = config_boundary
        self.compile_control = compile_control

    @property
    def config_params(self) -> ZMQParams | None:
        return self.config_boundary.params

    def with_config_params(
        self, config_params: ZMQParams
    ) -> OpenHCSExecutionSubmission:
        return self._from_parts(
            identity=self.identity,
            pipeline_document=self.pipeline_document,
            global_pipeline_config=self.global_pipeline_config,
            config_boundary=ZMQConfigParamsBoundary(config_params),
            compile_control=self.compile_control,
        )

    def with_auxiliary_params(
        self, auxiliary_params: ZMQAuxiliaryExecutionParams
    ) -> OpenHCSExecutionSubmission:
        """Add ordinary runtime options without replacing existing transport params."""

        return self._from_parts(
            identity=self.identity,
            pipeline_document=self.pipeline_document,
            global_pipeline_config=self.global_pipeline_config,
            config_boundary=self.config_boundary.with_updates(
                auxiliary_params.to_transport()
            ),
            compile_control=self.compile_control,
        )

    def compile_request(self) -> OpenHCSExecutionSubmission:
        return self._from_parts(
            identity=self.identity,
            pipeline_document=self.pipeline_document,
            global_pipeline_config=self.global_pipeline_config,
            config_boundary=self.config_boundary,
            compile_control=self.compile_control.as_compile_request(),
        )

    def with_compile_artifact_id(
        self, compile_artifact_id: str
    ) -> OpenHCSExecutionSubmission:
        """Execute the same declared pipeline using its completed compile artifact."""
        return self._from_parts(
            identity=self.identity,
            pipeline_document=self.pipeline_document,
            global_pipeline_config=self.global_pipeline_config,
            config_boundary=self.config_boundary,
            compile_control=self.compile_control.as_execution_request(
                compile_artifact_id
            ),
        )

    def pipeline_code(self) -> str:
        return PipelineDocumentCodec.execution_source(self.pipeline_document)


def _pycodify_config_source(
    config: GlobalPipelineConfig | OpenHCSZMQConfig,
) -> str:
    return ConfigDocumentCodec.render(
        config,
        expected_config_type=type(config),
    )


@dataclass(frozen=True, kw_only=True)
class ZMQExecutionRequestBuilder(ZMQExecutionRequestCoreFields):
    config_projection: ZMQConfigProjection

    @classmethod
    def from_task(
        cls,
        task: OpenHCSExecutionSubmission,
    ) -> ZMQExecutionRequestBuilder:
        return cls(
            identity=task.identity,
            compile_control=task.compile_control,
            pipeline_code=task.pipeline_code(),
            config_projection=ZMQConfigProjection.from_task(task),
        )

    def compile_request(self) -> ZMQExecutionRequestBuilder:
        return replace(self, compile_control=self.compile_control.as_compile_request())

    def with_compile_artifact_id(self, artifact_id: str) -> ZMQExecutionRequestBuilder:
        return replace(
            self,
            compile_control=self.compile_control.as_execution_request(artifact_id),
        )

    @property
    def global_config_code(self) -> str:
        fields = self.config_projection.source_fields
        if fields is None:
            raise RuntimeError('Prepared execution request has no global config source')
        return fields.for_fields_global_config_code()

    @property
    def config_params(self) -> ZMQParams | None:
        boundary = self.config_projection.params_boundary
        return None if boundary is None else boundary.params

    @property
    def request_payload(self) -> ZMQExecutionRequestPayload:
        return ZMQExecutionRequestPayload(
            identity=self.identity,
            pipeline_code=self.pipeline_code,
            config_transport=self.config_projection.signature_transport(),
            compile_control=self.compile_control,
        )

    def request(self) -> ExecuteRequest:
        source_fields = self.config_projection.source_fields
        return ExecuteRequest(
            subject_id=self.identity.subject_id,
            execution_subject_id=self.identity.execution_subject_id,
            selected_pipeline_path=self.identity.selected_pipeline_path,
            pipeline_code=self.pipeline_code,
            config_params=self.config_params,
            config_code=None if source_fields is None else source_fields.config_code,
            compile_only=self.compile_control.compile_only,
            compile_artifact_id=self.compile_control.compile_artifact_id,
        )


@dataclass(frozen=True)
class ZMQConfigParamsBoundary:
    """Boundary for zmqruntime's auxiliary params field, not config authority."""

    params: ZMQParams | None

    @classmethod
    def from_optional(
        cls,
        params: ZMQParams | None,
    ) -> ZMQConfigParamsBoundary:
        return cls(params={} if params is None else params)

    def with_updates(
        self,
        updates: ZMQParams,
    ) -> ZMQConfigParamsBoundary:
        if self.params is None:
            merged_params: dict[str, ZMQValue] = {}
        else:
            merged_params = dict(self.params)
        merged_params.update(updates)
        return ZMQConfigParamsBoundary(params=merged_params)

    def for_config_boundary_from_task(self):
        """Handle task.config_boundary presence for ZMQConfigProjection.from_task."""
        return ZMQConfigParamsBoundary(deepcopy(self.params)) if self.params is not None else None


@dataclass(frozen=True)
class ZMQConfigSourceFields:
    config_code: str | None = None

    def for_fields_global_config_code(self) -> str:
        """Handle fields presence for ZMQExecutionRequestBuilder.global_config_code."""
        if self.config_code is None:
            raise RuntimeError('Prepared execution request has no global config source')
        return self.config_code


@dataclass(frozen=True)
class ZMQConfigProjection:
    params_boundary: ZMQConfigParamsBoundary | None
    source_fields: ZMQConfigSourceFields | None
    config_sha: str

    @classmethod
    def from_task(
        cls,
        task: OpenHCSExecutionSubmission,
    ) -> ZMQConfigProjection:
        config_source = _pycodify_config_source(task.global_pipeline_config)
        return cls(
            params_boundary=(
                task.config_boundary.for_config_boundary_from_task()
            ),
            source_fields=ZMQConfigSourceFields(config_source),
            config_sha=hashlib.sha256(config_source.encode("utf-8")).hexdigest()[:12],
        )

    def signature_transport(self) -> ZMQExecutionConfigTransport:
        source_fields = self.source_fields
        return ZMQExecutionConfigTransport(
            config_params=(
                None
                if self.params_boundary is None
                else (
                    None
                    if self.params_boundary.params is None
                    else dict(self.params_boundary.params)
                )
            ),
            config_code=None if source_fields is None else source_fields.config_code,
        )


@dataclass(frozen=True)
class ZMQClientResponseView:
    response: Mapping[str, ZMQValue]

    def accepted(self) -> bool:
        if "status" not in self.response:
            return False
        return self.response["status"] == "accepted"

    def execution_id(self) -> str:
        if "execution_id" not in self.response:
            raise RuntimeError("Accepted execution response missing execution_id")
        value = self.response["execution_id"]
        if value is None:
            raise RuntimeError("Accepted execution response has null execution_id")
        return str(value)
