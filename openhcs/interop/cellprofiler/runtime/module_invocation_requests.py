"""Invocation-request and contract-binding base for CellProfiler module execution."""

from __future__ import annotations

import time
from collections.abc import Callable, Mapping
from dataclasses import dataclass, replace
from typing import cast

from arraypipe.artifacts.payload_kinds import (
    ImageArtifactType,
    MeasurementsArtifactType,
)
from arraypipe.artifacts.plans import ArtifactOutputPlan, ArtifactSpecRef
from arraypipe.artifacts.specs import ArtifactSpec, ArtifactSpecCollection
from arraypipe.callable.callable_contract import CallableContract
from arraypipe.callable.object_label_execution_modes import (
    NoSingletonRuntimeSlice,
    SelectedSingletonRuntimeSlice,
    SingletonRuntimeSlice,
)
from arraypipe.callable.processing_contracts import ProcessingContract
from arraypipe.payload.aligned_image_execution_modes import (
    ImagePayloadExecutionMode,
    NaturalExecution,
)
from arraypipe.payload.aligned_image_slice_context import AlignedImageSliceContext
from arraypipe.payload.runtime_image_values import ImagePayload
from arraypipe.payload.runtime_output_matching import RuntimeMatchedOutput
from arraypipe.payload.runtime_plane_projection import (
    RuntimePlaneAxisValueProjection,
    RuntimeSlicePlaneAxis,
)
from arraypipe.payload.runtime_projection_source_identity import (
    preserved_image_plane_projection,
)
from arraypipe.payload.runtime_slice_projection import RuntimeSliceProjection
from arraypipe.pipeline.function_contracts import (
    object_label_input_execution_mode_from_callable,
)
from arraypipe.steps.function_runtime import (
    RuntimeCallableArgument,
    RuntimeCallableKwargs,
    RuntimeFunctionOutput,
)

from openhcs.interop.cellprofiler.image_normalization import (
    normalize_cellprofiler_image_payload,
)
from openhcs.interop.cellprofiler.module_declarations import CellProfilerModule
from openhcs.interop.cellprofiler.runtime.adapter import CellProfilerRuntimeAdapter
from openhcs.interop.cellprofiler.runtime.artifact_binding import (
    RuntimeInputBindingRequest,
)
from openhcs.interop.cellprofiler.runtime.measurement_image_requests import (
    CellProfilerImageRequest,
)
from openhcs.interop.cellprofiler.runtime.measurement_source_names import (
    measurement_source_name_for_specs,
    single_source_name,
)
from openhcs.interop.cellprofiler.runtime.output_recording import (
    CellProfilerOutputRecorder,
)
from openhcs.interop.cellprofiler.runtime.runtime_profile import (
    CellProfilerRuntimeProfileLogger,
)


def _execution_mode_semantic_control_kwargs(
    processing_contract: type[ProcessingContract],
    execution_mode: type[ImagePayloadExecutionMode],
) -> dict[str, RuntimeCallableArgument]:
    """Return semantic controls required by a resolved image execution mode."""
    return execution_mode.semantic_control_kwargs(processing_contract)


@dataclass(frozen=True, slots=True)
class _CellProfilerAdapterExecution:
    """Adapter-bound execution helpers for one CellProfiler module executor."""

    executor: CellProfilerModuleExecutionBase
    adapter: CellProfilerRuntimeAdapter

    def active_input_specs(self) -> ArtifactSpecCollection:
        """Return exact callable inputs and validate compiled producer edges."""
        request_contract = self.adapter.request.require_callable_contract()
        if request_contract != self.executor.callable_contract:
            raise ValueError(
                "CellProfiler runtime adapter request does not carry this "
                "executor's compiled CallableContract."
            )
        return self.adapter.request.selected_artifact_input_specs()

    def active_output_plans(self) -> tuple[ArtifactOutputPlan, ...]:
        """Return the exact runtime output plans selected by the compiler."""
        return tuple(self.adapter.request.artifact_outputs.values())

    def runtime_input_kwargs(
        self,
        current_image: RuntimeCallableArgument,
        kwargs: RuntimeCallableKwargs,
        *,
        module_type: type[CellProfilerModule],
        primary_image: RuntimeCallableArgument | None = None,
    ) -> dict[str, RuntimeCallableArgument]:
        return module_type._runtime_input_kwargs(
            self.executor, self.adapter, kwargs, current_image, primary_image
        )

    def input_source_image_name(
        self,
        current_image: RuntimeCallableArgument,
        *,
        active_input_specs: tuple[ArtifactSpec, ...],
    ) -> str | None:
        input_binding = RuntimeInputBindingRequest.for_image(
            self.adapter, current_image
        )
        source_names: list[str] = []
        for spec in active_input_specs:
            if not spec.artifact_type.carries_source_image_context:
                continue
            source_name = CellProfilerOutputRecorder.for_input(
                spec, input_binding.artifact_value_for_spec(spec)
            ).source_image_name()
            if source_name is not None:
                source_names.append(source_name)
        return single_source_name(tuple(source_names))


@dataclass(slots=True)
class CellProfilerModuleExecutionBase:
    """Contract ownership, image-request composition, and invocation-request binding."""

    raw_func: Callable[..., RuntimeFunctionOutput]
    callable_contract: CallableContract

    def for_adapter(
        self, adapter: CellProfilerRuntimeAdapter
    ) -> _CellProfilerAdapterExecution:
        """Bind one runtime adapter to this module executor."""
        return _CellProfilerAdapterExecution(self, adapter)

    def module_type(self) -> type[CellProfilerModule]:
        """Return the nominal module declaration that owns this callable."""

        return CellProfilerModule.require_callable_contract_owner(
            self.callable_contract
        )

    def measurement_output_plan(
        self,
        active_output_plans: tuple[ArtifactOutputPlan, ...],
    ) -> ArtifactOutputPlan:
        """Return the one selected measurement plan for a measurement execution."""

        measurement_plans = tuple(
            plan
            for plan in active_output_plans
            if plan.artifact_type is MeasurementsArtifactType
        )
        if len(measurement_plans) != 1:
            raise ValueError(
                f"Callable {self.callable_contract.function_name!r} measurement "
                "execution requires exactly one selected Measurements output plan, "
                f"got {tuple(plan.ref() for plan in measurement_plans)!r}."
            )
        return measurement_plans[0]

    def _returned_output_values(
        self,
        raw_output: RuntimeFunctionOutput,
        adapter: CellProfilerRuntimeAdapter,
    ) -> tuple[
        Mapping[ArtifactSpecRef, RuntimeCallableArgument],
        tuple[RuntimeMatchedOutput, ...],
    ]:
        """Resolve the callable ABI against this invocation's selected plans."""

        return self.callable_contract.resolve_returned_plan_values(
            raw_output,
            tuple(adapter.request.artifact_outputs.values()),
        )

    def _image_request(
        self,
        current_image: RuntimeCallableArgument,
        adapter: CellProfilerRuntimeAdapter,
        *,
        module_type: type[CellProfilerModule],
        active_input_specs: tuple[ArtifactSpec, ...],
    ) -> CellProfilerImageRequest:
        binding_request = adapter.request
        input_edges = tuple(binding_request.artifact_inputs.values())
        input_binding = RuntimeInputBindingRequest.for_image(adapter, current_image)
        image_inputs = module_type.primary_image_inputs(
            self.callable_contract,
            input_binding.primary_image_inputs,
        )
        runtime_projection = RuntimePlaneAxisValueProjection.from_projector(
            adapter,
            RuntimeSlicePlaneAxis,
            (),
        )
        current_runtime_payload = (
            current_image
            if runtime_projection is None
            else cast(
                RuntimeCallableArgument,
                runtime_projection.project_value(
                    current_image,
                    RuntimeSliceProjection,
                ),
            )
        )
        if not image_inputs:
            current_image_payload = current_runtime_payload
            current_image_payload = normalize_cellprofiler_image_payload(
                current_image_payload
            )
            if (
                runtime_projection is not None
                and current_image_payload.metadata.plane_axis
                is runtime_projection.axis
            ):
                current_image_payload = cast(
                    RuntimeCallableArgument,
                    runtime_projection.project_value(
                        current_image_payload,
                        RuntimeSliceProjection,
                    ),
                )
            return CellProfilerImageRequest(
                input_binding_request=binding_request,
                input_edges=input_edges,
                payload=current_image_payload,
                source_image_name=self.for_adapter(adapter).input_source_image_name(
                    current_image_payload,
                    active_input_specs=active_input_specs,
                ),
                source_aliases=(),
                image_count=1,
                execution_mode=NaturalExecution,
                plane_projection=preserved_image_plane_projection(
                    current_image_payload,
                    adapter,
                ),
            )
        image_input_specs = ArtifactSpecCollection(image_inputs)
        payloads = []
        source_names: list[str | None] = []
        image_strategy = CellProfilerOutputRecorder.for_artifact_type(
            ImageArtifactType
        )
        input_binding = replace(input_binding, current_image=current_runtime_payload)
        primary_input_edges = []
        for spec in image_inputs:
            edge = input_binding.input_edge_for_spec(spec)
            scope = adapter.request.execution_scope
            if (
                scope is not None and edge.for_edge_image_request(spec, adapter)
            ):
                value = cast(
                    RuntimeCallableArgument,
                    edge.resolve_unstored_payload(
                        scope,
                        current_runtime_payload,
                        request=replace(
                            adapter.request, source_payload=current_runtime_payload
                        ),
                    ),
                )
            else:
                value = input_binding.artifact_value(edge)
            primary_input_edges.append(edge)
            payload = CellProfilerOutputRecorder.for_input(
                spec, value
            ).runtime_input_value()
            payloads.append(payload)
            source_names.append(
                image_strategy.source_image_name_from_value(payload)
            )
        parameter_image_inputs = input_binding.image_inputs
        broadcast_sources = tuple(
            sources[0]
            for spec in parameter_image_inputs
            for sources in (spec.stack_broadcast_sources(),)
            if len(sources) == 1
        )
        align_primary_images = len(image_inputs) > 1 and broadcast_sources == tuple(
            spec.ref() for spec in image_inputs
        )
        composition = self.callable_contract.image_payload_consumption.compose_image_payload(
            f"{module_type.require_module_name()} image inputs "
            f"{tuple(spec.name for spec in image_inputs)!r}",
            tuple(payloads),
            slice_contexts=(
                tuple(
                    AlignedImageSliceContext.main_flow(
                        output_key=spec.name,
                        artifact_kind=spec.artifact_type.value,
                    )
                    for spec in image_inputs
                )
                if align_primary_images
                else ()
            ),
            stack_broadcast_source_indices=(
                image_input_specs.stack_broadcast_source_indices()
            ),
        )
        return CellProfilerImageRequest(
            input_binding_request=binding_request,
            input_edges=input_edges,
            primary_input_edges=tuple(primary_input_edges),
            # Dense composition discards per-input masks and calibration. Retain
            # only those contexts; natural/named payloads already own their inputs.
            primary_input_payloads=ImagePayload.of(
                composition.payload
            ).retained_primary_input_payloads(tuple(payloads)),
            payload=composition.payload,
            source_image_name=self._primary_image_source_name_from_sources(
                image_inputs, tuple(source_names)
            ),
            source_aliases=image_input_specs.names(),
            image_count=len(payloads),
            execution_mode=composition.execution_mode,
            plane_projection=composition.preserved_plane_projection(
                adapter,
                source_aliases=image_input_specs.names(),
            ),
        )

    @staticmethod
    def _primary_image_source_name_from_sources(
        image_inputs: tuple[ArtifactSpec, ...], source_names: tuple[str | None, ...]
    ) -> str | None:
        if len(source_names) > 1:
            return measurement_source_name_for_specs(image_inputs)
        if not source_names:
            return None
        return source_names[0]

    def _invocation_request(
        self,
        *,
        image_request: CellProfilerImageRequest,
        adapter: CellProfilerRuntimeAdapter,
        current_image: RuntimeCallableArgument,
        kwargs: RuntimeCallableKwargs,
        module_type: type[CellProfilerModule],
    ) -> CellProfilerImageRequest:
        profile_enabled = CellProfilerRuntimeProfileLogger.enabled()
        if profile_enabled:
            phase_started_at = time.perf_counter()
        else:
            phase_started_at = 0.0
        module_name = module_type.require_module_name()
        bound_runtime_kwargs = self.for_adapter(adapter).runtime_input_kwargs(
            current_image,
            kwargs,
            module_type=module_type,
            primary_image=image_request.payload,
        )
        if profile_enabled:
            CellProfilerRuntimeProfileLogger.log_module_profile(
                "cp_invocation_bind_runtime_inputs",
                time.perf_counter() - phase_started_at,
                module=module_name,
            )
        runtime_kwargs: Mapping[str, RuntimeCallableArgument] = {
            **kwargs,
            **bound_runtime_kwargs,
        }
        if profile_enabled:
            phase_started_at = time.perf_counter()
        runtime_kwargs = module_type.invocation_runtime_kwargs(
            image_request=image_request,
            runtime_kwargs=runtime_kwargs,
        )
        if profile_enabled:
            CellProfilerRuntimeProfileLogger.log_module_profile(
                "cp_invocation_primary_policy_kwargs",
                time.perf_counter() - phase_started_at,
                module=module_name,
            )
        if profile_enabled:
            phase_started_at = time.perf_counter()
        runtime_projection = RuntimePlaneAxisValueProjection.from_projector(
            adapter,
            RuntimeSlicePlaneAxis,
            (),
        )
        if runtime_projection is not None:
            runtime_kwargs = cast(
                dict[str, RuntimeCallableArgument],
                runtime_projection.project_kwargs(
                    runtime_kwargs,
                    RuntimeSliceProjection,
                ),
            )
        if profile_enabled:
            CellProfilerRuntimeProfileLogger.log_module_profile(
                "cp_invocation_project_runtime_kwargs",
                time.perf_counter() - phase_started_at,
                module=module_name,
            )
            phase_started_at = time.perf_counter()
        source_aliases = image_request.source_aliases
        image_request = module_type.project_invocation_image_request(
            image_request=image_request,
            runtime_kwargs=runtime_kwargs,
        )
        execution_mode = module_type.execution_mode(
            self.callable_contract.runtime_image_execution_mode
            or image_request.execution_mode,
            image=image_request.payload,
            kwargs=runtime_kwargs,
            variable_components=adapter.request.variable_components,
        )
        if profile_enabled:
            CellProfilerRuntimeProfileLogger.log_module_profile(
                "cp_invocation_execution_mode_policy",
                time.perf_counter() - phase_started_at,
                module=module_name,
            )
        candidate_slice: SingletonRuntimeSlice = (
            SelectedSingletonRuntimeSlice(runtime_projection.selected_plane(0))
            if runtime_projection is not None and runtime_projection.axis_size == 1
            else NoSingletonRuntimeSlice()
        )
        singleton_slice = image_request.singleton_runtime_slice(
            execution_mode=execution_mode,
            candidate=candidate_slice,
        )
        invocation_kwargs = object_label_input_execution_mode_from_callable(
            self.raw_func
        ).invocation_kwargs(
            runtime_kwargs,
            singleton_slice=singleton_slice,
            semantic_controls=_execution_mode_semantic_control_kwargs(
                self.callable_contract.require_processing_contract(),
                execution_mode,
            ),
        )
        # Source aliases name the original input surfaces even when an object
        # input supplies the callable's projected image domain.
        return replace(
            image_request,
            kwargs=invocation_kwargs,
            source_aliases=source_aliases,
            execution_mode=execution_mode,
        )
