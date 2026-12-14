"""Execution bridge from generated CellProfiler modules to OpenHCS runtime state."""

from __future__ import annotations

import logging
from collections.abc import Callable, Mapping
from dataclasses import dataclass

from arraypipe.artifacts.payload_kinds import ObjectLabelsArtifactType
from arraypipe.artifacts.plans import ArtifactOutputPlan, ArtifactSpecRef
from arraypipe.artifacts.specs import ArtifactSpec, ArtifactSpecCollection
from arraypipe.callable.callable_contract import CallableContract
from arraypipe.callable.runtime_adapter_request import RuntimeAdapterRequest
from arraypipe.callable.runtime_adapters import RuntimeAdapterSpec
from arraypipe.payload.runtime_image_values import ImagePayload
from arraypipe.payload.runtime_output_matching import RuntimeMatchedOutput
from arraypipe.payload.runtime_plane_projection import (
    RuntimePlaneAxisProjector,
    RuntimePlaneAxisValueProjection,
)
from arraypipe.payload.runtime_profile import RuntimeProfileTimer
from arraypipe.steps.function_runtime import (
    RuntimeCallableArgument,
    RuntimeCallableKwargs,
    RuntimeFunctionOutput,
)

from openhcs.interop.cellprofiler.module_declarations import CellProfilerModule
from openhcs.interop.cellprofiler.runtime.adapter import (
    CellProfilerRecordedArtifactOutputPolicy,
    CellProfilerRuntimeAdapter,
)
from openhcs.interop.cellprofiler.runtime.function_contract_execution import (
    _CELLPROFILER_FUNCTION_CONTRACT_EXECUTOR,
)
from openhcs.interop.cellprofiler.runtime.module_measurement_execution import (
    CellProfilerMeasurementExecutionMixin,
)
from openhcs.interop.cellprofiler.runtime.output_recording import (
    CellProfilerOutputRecorder,
)
from openhcs.interop.cellprofiler.runtime.profile_fields import (
    cellprofiler_profile_payload_fields,
)
from openhcs.interop.cellprofiler.runtime.runtime_profile import (
    CellProfilerRuntimeProfileLogger,
)

logger = logging.getLogger(__name__)


class CellProfilerRuntimeAdapterSpec(RuntimeAdapterSpec):
    """Derive CP invocation carriers from the module's declared input domain."""

    __slots__ = ()

    def invocation_domain_inputs(
        self, contract: CallableContract,
    ) -> ArtifactSpecCollection:
        module = CellProfilerModule.require_callable_contract_owner(contract)
        return ArtifactSpecCollection(
            module.invocation_domain_inputs(
                contract, contract.artifact_inputs.specs,
            )
        )

    def plane_projector_for(
        self,
        adapter_value: CellProfilerRuntimeAdapter,
        default: RuntimePlaneAxisProjector,
    ) -> RuntimePlaneAxisProjector:
        del default
        return adapter_value


def cellprofiler_runtime_adapter_spec() -> CellProfilerRuntimeAdapterSpec:
    """Return the sole compiled CellProfiler runtime-adapter declaration."""

    return CellProfilerRuntimeAdapterSpec(
        parameter_name=CellProfilerRuntimeAdapter.require_parameter_name(),
        factory=cellprofiler_runtime_adapter_factory,
        manages_artifact_inputs=True,
        artifact_output_policy=CellProfilerRecordedArtifactOutputPolicy,
        runtime_callable_factory=cellprofiler_runtime_callable_factory,
    )


def cellprofiler_runtime_adapter_factory(
    request: RuntimeAdapterRequest,
) -> CellProfilerRuntimeAdapter:
    """Build a CellProfiler adapter for one FunctionStep invocation."""
    return CellProfilerRuntimeAdapter(request=request)


def cellprofiler_runtime_callable_factory(
    registered_func: Callable[..., RuntimeFunctionOutput],
    callable_contract: CallableContract,
) -> CellProfilerModuleExecutor:
    """Build the runtime adapter callable from one compiled contract."""

    del registered_func
    return CellProfilerModuleExecutor(
        callable_contract.resolve_canonical_raw_callable(),
        callable_contract,
    )


@dataclass(slots=True)
class CellProfilerModuleExecutor(CellProfilerMeasurementExecutionMixin):
    """Execute one generated CellProfiler module against a typed runtime adapter."""

    def __post_init__(self) -> None:
        if not callable(self.raw_func):
            raise TypeError(
                "CellProfilerModuleExecutor.raw_func must be callable, got "
                f"{type(self.raw_func).__name__}."
            )
        self.callable_contract.require_processing_contract()
        runtime_adapter = self.callable_contract.runtime_adapter
        if (
            runtime_adapter is None
            or not runtime_adapter.manages_artifact_inputs
            or not self.callable_contract.artifact_output_policy.records_outputs
        ):
            raise TypeError(
                "CellProfilerModuleExecutor requires a RuntimeAdapterSpec that "
                "manages artifact inputs and outputs."
            )
        if self.raw_func is not self.callable_contract.resolve_canonical_raw_callable():
            raise ValueError(
                "Compiled CellProfiler callable identity "
                f"{self.callable_contract.function_name!r} does not match resolved "
                f"raw callable {self.raw_func.__name__!r}."
            )
        self.module_type()

    def prepare(self) -> None:
        """Resolve nominal policies used by this executor before timed execution."""
        for strategy_type in CellProfilerOutputRecorder.registered_strategy_types():
            CellProfilerOutputRecorder.for_artifact_type(strategy_type.artifact_type)

    def __call__(
        self,
        image: RuntimeCallableArgument,
        *,
        cellprofiler_runtime: CellProfilerRuntimeAdapter,
        **kwargs: RuntimeCallableArgument,
    ) -> RuntimeCallableArgument:
        """Call the absorbed function and record declared outputs through the adapter."""
        module_type = self.module_type()
        module_name = module_type.require_module_name()
        run_profile = RuntimeProfileTimer.start()
        phase_profile = RuntimeProfileTimer.start()
        adapter_execution = self.for_adapter(cellprofiler_runtime)
        active_inputs = adapter_execution.active_input_specs()
        object_inputs = active_inputs.of_artifact_type(ObjectLabelsArtifactType)
        active_outputs = adapter_execution.active_output_plans()
        CellProfilerRuntimeProfileLogger.log_module_profile(
            "cp_runs_per_image_check",
            phase_profile.elapsed(),
            module=module_name,
            function=self.callable_contract.function_name,
        )
        phase_profile = RuntimeProfileTimer.start()
        if module_type.executes_per_image_measurements(
            self.raw_func,
            object_inputs,
            callable_contract=self.callable_contract,
        ):
            result = self._run_per_image_measurement(
                image=image,
                adapter=cellprofiler_runtime,
                kwargs=kwargs,
                module_type=module_type,
                active_input_specs=active_inputs.specs,
                active_output_plans=active_outputs,
            )
            CellProfilerRuntimeProfileLogger.log_module_profile(
                "cp_run_per_image_measurement",
                phase_profile.elapsed(),
                module=module_name,
                function=self.callable_contract.function_name,
            )
        elif module_type.executes_per_object_measurements(object_inputs):
            primary_image_inputs = self._primary_image_inputs(
                image,
                cellprofiler_runtime,
                module_type=module_type,
            )
            CellProfilerRuntimeProfileLogger.log_module_profile(
                "cp_runs_per_object_check",
                0.0,
                module=module_name,
                function=self.callable_contract.function_name,
            )
            phase_profile = RuntimeProfileTimer.start()
            result = self._run_per_object_measurement(
                image=image,
                adapter=cellprofiler_runtime,
                kwargs=kwargs,
                image_inputs=primary_image_inputs,
                module_type=module_type,
                active_input_specs=active_inputs.specs,
                active_output_plans=active_outputs,
            )
            CellProfilerRuntimeProfileLogger.log_module_profile(
                "cp_run_per_object_measurement",
                phase_profile.elapsed(),
                module=module_name,
                function=self.callable_contract.function_name,
            )
        else:
            result = self._run_standard_image(
                image=image,
                adapter=cellprofiler_runtime,
                kwargs=kwargs,
                module_type=module_type,
                active_input_specs=active_inputs.specs,
            )
        CellProfilerRuntimeProfileLogger.log_module_profile(
            "cp_module_run_total",
            run_profile.elapsed(),
            module=module_name,
            function=self.callable_contract.function_name,
        )
        return result

    def _run_standard_image(
        self,
        *,
        image: RuntimeCallableArgument,
        adapter: CellProfilerRuntimeAdapter,
        kwargs: RuntimeCallableKwargs,
        module_type: type[CellProfilerModule],
        active_input_specs: tuple[ArtifactSpec, ...],
    ) -> RuntimeCallableArgument:
        module_name = module_type.require_module_name()
        phase_profile = RuntimeProfileTimer.start()
        image_request = self._image_request(
            image,
            adapter,
            module_type=module_type,
            active_input_specs=active_input_specs,
        )
        CellProfilerRuntimeProfileLogger.log_module_profile(
            "cp_image_request",
            phase_profile.elapsed(),
            module=module_name,
            function=self.callable_contract.function_name,
        )
        phase_profile = RuntimeProfileTimer.start()
        CellProfilerRuntimeProfileLogger.log_module_profile(
            "cp_runs_per_object_check",
            phase_profile.elapsed(),
            module=module_name,
            function=self.callable_contract.function_name,
        )
        phase_profile = RuntimeProfileTimer.start()
        invocation = self._invocation_request(
            image_request=image_request,
            adapter=adapter,
            current_image=image,
            kwargs=kwargs,
            module_type=module_type,
        )
        CellProfilerRuntimeProfileLogger.log_module_profile(
            "cp_invocation_request",
            phase_profile.elapsed(),
            module=module_name,
            function=self.callable_contract.function_name,
        )
        phase_profile = RuntimeProfileTimer.start()
        raw_output = _CELLPROFILER_FUNCTION_CONTRACT_EXECUTOR.execute(
            self.callable_contract,
            self.raw_func,
            invocation.payload,
            invocation.kwargs,
            execution_mode=invocation.execution_mode,
            plane_projection=invocation.plane_projection,
        )
        CellProfilerRuntimeProfileLogger.log_module_profile_deferred(
            "cp_contract_execute",
            phase_profile.elapsed(),
            lambda: {
                "module": module_name,
                "function": self.callable_contract.function_name,
                **cellprofiler_profile_payload_fields("input", invocation.payload),
                **cellprofiler_profile_payload_fields("output", raw_output),
            },
        )
        phase_profile = RuntimeProfileTimer.start()
        returned_values, matched_outputs = self._returned_output_values(
            raw_output,
            adapter,
        )
        CellProfilerRuntimeProfileLogger.log_module_profile(
            "cp_split_output",
            phase_profile.elapsed(),
            module=module_name,
            function=self.callable_contract.function_name,
        )
        phase_profile = RuntimeProfileTimer.start()
        declared_only_outputs = CellProfilerOutputRecorder.record_module_outputs(
            callable_contract=self.callable_contract,
            adapter=adapter,
            returned_values=returned_values,
            matched_outputs=matched_outputs,
            invocation=invocation,
            current_image=image,
        )
        CellProfilerRuntimeProfileLogger.log_module_profile(
            "cp_record_outputs",
            phase_profile.elapsed(),
            module=module_name,
            function=self.callable_contract.function_name,
        )
        phase_profile = RuntimeProfileTimer.start()
        result = self._published_active_main_flow_output(
            matched_outputs=matched_outputs,
            declared_only_outputs=declared_only_outputs,
            adapter=adapter,
            current_image=image,
            invocation_image=invocation.payload,
            plane_projection=invocation.plane_projection,
        )
        CellProfilerRuntimeProfileLogger.log_module_profile(
            "cp_replace_main_flow_check",
            phase_profile.elapsed(),
            module=module_name,
            function=self.callable_contract.function_name,
        )
        return result

    def _published_active_main_flow_output(
        self,
        *,
        matched_outputs: tuple[RuntimeMatchedOutput, ...],
        declared_only_outputs: Mapping[
            ArtifactSpecRef,
            RuntimeCallableArgument,
        ],
        adapter: CellProfilerRuntimeAdapter,
        current_image: RuntimeCallableArgument,
        invocation_image: RuntimeCallableArgument,
        plane_projection: RuntimePlaneAxisValueProjection | None,
    ) -> RuntimeCallableArgument:
        """Publish only outputs selected by the active compiled contract."""

        main_flow_refs = self.callable_contract.canonical_return_output_specs.ref_set()
        main_flow_matches = tuple(
            (plan, spec)
            for plan, spec, _value in matched_outputs
            if spec.ref() in main_flow_refs
        )
        if not main_flow_matches:
            return current_image
        return self._replacement_main_flow_output(
            outputs=main_flow_matches,
            declared_only_outputs=declared_only_outputs,
            adapter=adapter,
            current_image=current_image,
            invocation_image=invocation_image,
            plane_projection=plane_projection,
        )

    def _replacement_main_flow_output(
        self,
        *,
        outputs: tuple[tuple[ArtifactOutputPlan, ArtifactSpec], ...],
        declared_only_outputs: Mapping[
            ArtifactSpecRef,
            RuntimeCallableArgument,
        ],
        adapter: CellProfilerRuntimeAdapter,
        current_image: RuntimeCallableArgument,
        invocation_image: RuntimeCallableArgument,
        plane_projection: RuntimePlaneAxisValueProjection | None,
    ) -> RuntimeCallableArgument:
        if not outputs:
            raise ValueError("CellProfiler main-flow replacement requires an output.")
        output_values = tuple(
            (
                output_plan,
                spec,
                (
                    declared_only_outputs[spec.ref()]
                    if spec.ref() in declared_only_outputs
                    else adapter.artifact_output_value(output_plan)
                ),
            )
            for output_plan, spec in outputs
        )
        replacement = CellProfilerOutputRecorder.for_main_flow_outputs(
            output_values
        ).published_main_flow_output(
            invocation_image,
            output_values,
            plane_projection,
        )
        return self._merge_named_image_outputs(
            current_image,
            replacement,
            outputs,
        )

    @staticmethod
    def _merge_named_image_outputs(
        current_image: RuntimeCallableArgument,
        replacement: RuntimeCallableArgument,
        outputs: tuple[tuple[ArtifactOutputPlan, ArtifactSpec], ...],
    ) -> RuntimeCallableArgument:
        """Replace exact carried sources or append independent named outputs."""

        return ImagePayload.of(current_image).merge_named_image_outputs(
            replacement,
            outputs,
        )
