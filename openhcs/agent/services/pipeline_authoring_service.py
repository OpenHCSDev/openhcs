"""Draft pipeline authoring service for OpenHCS agents."""

from __future__ import annotations

from collections.abc import Mapping, Sequence
from dataclasses import replace
from itertools import count


from openhcs.agent.dto.common import SCHEMA_VERSION, RenderedSource
from formbridge.contracts import AgentError
from python_introspect import JsonObject
from openhcs.agent.dto.pipeline import (
    CreatePipelineRequest,
    FunctionSpecRef,
    FunctionStepAddRequest,
    FunctionStepSpec,
    PipelineRef,
    PipelineSpec,
    PipelineValidationResult,
)
from openhcs.agent.exceptions import AgentFacingErrorMixin
from openhcs.agent.services.config_service import ConfigService
from openhcs.agent.services.function_catalog_contract_summary import FunctionCatalogServiceABC
from openhcs.agent.services.function_catalog_service import FunctionCatalogService
from openhcs.agent.services.pipeline_authoring_validation import (
    PIPELINE_EMPTY_WARNING,
    DuplicatePipelineStepIdError,
    UnknownPipelineIdError,
    _pipeline_id,
    _step_config_kwargs,
    _step_config_patches,
    _validate_callable_kwargs,
)
from openhcs.core.callable.callable_contract import CallableContract
from openhcs.core.callable.invocation_contract_providers import PipelineInvocationContractProviderAuthority
from openhcs.core.config.pipeline_config import PipelineConfig
from openhcs.core.callable.function_step_transport import FunctionStepTransportAuthority
from openhcs.core.io.pipeline_document import (
    PipelineDocument,
    PipelineDocumentCodec,
)
from openhcs.core.steps.function_step import FunctionStep


class PipelineAuthoringService:
    """Create and render OpenHCS FunctionStep pipelines from nominal specs."""

    def __init__(
        self,
        function_catalog: FunctionCatalogServiceABC | None = None,
        config_service: ConfigService | None = None,
    ) -> None:
        self._function_catalog = function_catalog or FunctionCatalogService()
        self._config_service = config_service or ConfigService()
        self._pipelines: dict[str, PipelineSpec] = {}
        self._counter = count(1)
        self._step_counter = count(1)

    def create_pipeline(
        self,
        *,
        steps: Sequence[FunctionStepSpec] = (),
        pipeline_config_id: str | None = None,
    ) -> PipelineRef:
        resolved_pipeline_config_id = (
            self._config_service.create_default("pipeline").config_id
            if pipeline_config_id is None
            else self._validate_pipeline_config_id(pipeline_config_id)
        )
        pipeline_id = f"pipeline-{next(self._counter)}"
        spec = PipelineSpec(
            schema_version=SCHEMA_VERSION,
            pipeline_id=pipeline_id,
            pipeline_config_id=resolved_pipeline_config_id,
            steps=tuple(steps),
        )
        self._pipelines[pipeline_id] = spec
        return PipelineRef(
            pipeline_id=pipeline_id,
            uri=f"openhcs://pipelines/{pipeline_id}",
        )

    def create_pipeline_from_request(
        self,
        request: CreatePipelineRequest,
    ) -> PipelineRef:
        return self.create_pipeline(
            pipeline_config_id=request.pipeline_config_id,
        )

    def make_step_spec(
        self,
        *,
        function_id: str,
        name: str | None = None,
        kwargs: JsonObject | None = None,
        step_id: str | None = None,
        description: str | None = None,
        enabled: bool = True,
        debug_pause: bool = False,
        step_config_overrides: Mapping[str, JsonObject] | None = None,
    ) -> FunctionStepSpec:
        if kwargs is None:
            function_kwargs = {}
        else:
            function_kwargs = dict(kwargs)
        function = FunctionSpecRef(
            function_id=function_id,
            kwargs=function_kwargs,
        )
        detail = self._function_catalog.get(function_id)
        return FunctionStepSpec(
            step_id=step_id or f"step-{next(self._step_counter)}",
            name=name or detail.entry.name,
            functions=(function,),
            description=description,
            enabled=enabled,
            debug_pause=debug_pause,
            step_config_overrides=(
                {}
                if step_config_overrides is None
                else _step_config_patches(step_config_overrides)
            ),
        )

    def get_pipeline(self, pipeline_ref: PipelineRef | str) -> PipelineSpec:
        pipeline_id = _pipeline_id(pipeline_ref)
        try:
            return self._pipelines[pipeline_id]
        except KeyError as exc:
            raise UnknownPipelineIdError(pipeline_id) from exc

    def add_step(
        self,
        pipeline_ref: PipelineRef | str,
        step_spec: FunctionStepSpec,
        *,
        index: int | None = None,
    ) -> PipelineSpec:
        current = self.get_pipeline(pipeline_ref)
        steps = list(current.steps)
        if any(step.step_id == step_spec.step_id for step in steps):
            raise DuplicatePipelineStepIdError(step_spec.step_id)
        if index is None:
            steps.append(step_spec)
        else:
            steps.insert(index, step_spec)
        updated = replace(current, steps=tuple(steps))
        self._pipelines[updated.pipeline_id] = updated
        return updated

    def add_function_step_from_request(
        self,
        request: FunctionStepAddRequest,
    ) -> PipelineSpec:
        step_spec = self.make_step_spec(
            function_id=request.function_id,
            name=request.name,
            kwargs=request.kwargs,
            step_id=request.step_id,
            description=request.description,
            enabled=request.enabled,
            debug_pause=request.debug_pause,
            step_config_overrides=request.step_config_overrides,
        )
        return self.add_step(
            request.pipeline_id,
            step_spec,
            index=request.index,
        )

    def validate(self, pipeline_ref: PipelineRef | str) -> PipelineValidationResult:
        ref = self._ref(pipeline_ref)
        spec = self.get_pipeline(ref)
        warnings = (PIPELINE_EMPTY_WARNING,) if not spec.steps else ()
        try:
            self.to_function_steps(ref)
        except AgentFacingErrorMixin as exc:
            return PipelineValidationResult(
                schema_version=SCHEMA_VERSION,
                valid=False,
                pipeline_ref=ref,
                errors=(exc.to_agent_error(),),
                warnings=warnings,
            )
        except (OSError, LookupError, RuntimeError, TypeError, ValueError) as exc:
            return PipelineValidationResult(
                schema_version=SCHEMA_VERSION,
                valid=False,
                pipeline_ref=ref,
                errors=(AgentError.from_exception("pipeline_invalid", exc),),
                warnings=warnings,
            )
        return PipelineValidationResult(
            schema_version=SCHEMA_VERSION,
            valid=True,
            pipeline_ref=ref,
            warnings=warnings,
        )

    def to_function_steps(self, pipeline_ref: PipelineRef | str) -> list[FunctionStep]:
        return list(self.to_pipeline_document(pipeline_ref).pipeline_steps)

    def to_pipeline_document(
        self,
        pipeline_ref: PipelineRef | str,
    ) -> PipelineDocument:
        spec = self.get_pipeline(pipeline_ref)
        steps = [self._to_function_step(step_spec) for step_spec in spec.steps]
        normalized_steps = FunctionStepTransportAuthority.normalize_pipeline(steps)
        pipeline_config = self._config_service.resolve_ref(spec.pipeline_config_id)
        if not isinstance(pipeline_config, PipelineConfig):
            raise TypeError(
                "PipelineSpec.pipeline_config_id must resolve to PipelineConfig; "
                f"got {type(pipeline_config).__name__}."
            )
        return PipelineDocumentCodec.from_values(
            pipeline_config=pipeline_config,
            pipeline_steps=normalized_steps,
        )

    def render_source(
        self,
        pipeline_ref: PipelineRef | str,
        *,
        clean: bool = True,
    ) -> RenderedSource:
        document = self.to_pipeline_document(pipeline_ref)
        return RenderedSource(
            schema_version=SCHEMA_VERSION,
            title=f"{_pipeline_id(pipeline_ref)} source",
            source=PipelineDocumentCodec.render(
                document,
                clean_mode=clean,
            ),
        )

    def _validate_pipeline_config_id(
        self,
        pipeline_config_id: str,
    ) -> str:
        pipeline_config = self._config_service.resolve_ref(pipeline_config_id)
        if not isinstance(pipeline_config, PipelineConfig):
            raise TypeError(
                "pipeline_config_id must resolve to PipelineConfig; "
                f"got {type(pipeline_config).__name__}."
            )
        return pipeline_config_id

    def _to_function_step(self, step_spec: FunctionStepSpec) -> FunctionStep:
        if not step_spec.functions:
            raise ValueError(f"FunctionStepSpec {step_spec.step_id!r} has no functions")

        return FunctionStep(
            func=self._function_spec(step_spec.functions),
            name=step_spec.name,
            description=step_spec.description,
            enabled=step_spec.enabled,
            debug_pause=step_spec.debug_pause,
            **_step_config_kwargs(step_spec),
        )

    def _function_spec(self, refs: tuple[FunctionSpecRef, ...]):
        specs = [self._function_spec_item(ref) for ref in refs]
        if len(specs) == 1:
            return specs[0]
        return specs

    def _function_spec_item(self, ref: FunctionSpecRef):
        func = self._function_catalog.resolve(ref.function_id)
        kwargs = dict(ref.kwargs)
        _validate_callable_kwargs(ref.function_id, func, kwargs)
        contract = CallableContract.from_callable(func)
        kwargs = contract.decode_public_kwargs(kwargs)
        kwargs = PipelineInvocationContractProviderAuthority.normalize_authoring_kwargs(
            contract, kwargs,
        )
        if not kwargs:
            return func
        return (func, kwargs)

    def _ref(self, pipeline_ref: PipelineRef | str) -> PipelineRef:
        pipeline_id = _pipeline_id(pipeline_ref)
        self.get_pipeline(pipeline_id)
        return PipelineRef(
            pipeline_id=pipeline_id,
            uri=f"openhcs://pipelines/{pipeline_id}",
        )
