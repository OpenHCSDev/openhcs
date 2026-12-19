from __future__ import annotations
from openhcs.interop.cellprofiler.runtime.artifact_binding import coerce_cp_callable_argument, coerce_cp_function_output
from functools import singledispatch
"""Execution bridge from generated CellProfiler modules to OpenHCS runtime state."""


import logging
from collections.abc import Callable, Mapping
from dataclasses import dataclass

from arraypipe.array_artifacts.payload_kinds import (
    ImageArtifactType,
    MeasurementsArtifactType,
    ObjectLabelsArtifactType,
)
from arraypipe.artifacts.plans import ArtifactOutputPlan, ArtifactSpecRef
from arraypipe.artifacts.specs import ArtifactSpec, ArtifactSpecCollection
from arraypipe.array_callable.callable_contract import CallableContract
from arraypipe.array_callable.object_label_execution_modes import (
    NoSingletonRuntimeSlice,
    SelectedSingletonRuntimeSlice,
    SingletonRuntimeSlice,
)
from arraypipe.array_callable.runtime_adapter_request import RuntimeAdapterRequest
from arraypipe.orchestrator.dataset_step_execution import RuntimeAdapterSpec
from arraypipe.payload.aligned_image_execution_modes import NaturalExecution
from arraypipe.payload.aligned_image_slice_context import AlignedImageSliceContext
from arraypipe.payload.runtime_image_values import ImagePayload
from arraypipe.payload.runtime_output_matching import RuntimeMatchedOutput
from arraypipe.payload.runtime_plane_projection import (
    RuntimePlaneAxisProjector,
    RuntimePlaneAxisValueProjection,
)
from arraypipe.payload.runtime_profile import RuntimeProfileTimer
from arraypipe.array_steps.function_runtime import (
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
    execute_cellprofiler_function_contract,
)
from openhcs.interop.cellprofiler.runtime.output_recording import (
    CellProfilerOutputRecorder,
)
from openhcs.interop.cellprofiler.runtime.profile_fields import (
    cellprofiler_profile_payload_fields,
)
from openhcs.interop.cellprofiler.runtime.runtime_profile import (
    log_module_profile,
    log_module_profile_deferred,
    runtime_profile_enabled,
)
from openhcs.interop.cellprofiler.runtime.measurement_image_requests import (
    CellProfilerImageRequest,
    CellProfilerMeasurementImage,
)
from openhcs.interop.cellprofiler.runtime.output_record_request import CellProfilerOutputRecordRequest
from openhcs.interop.cellprofiler.runtime.runtime_profile import (
    CellProfilerRuntimeProfileEvent,
)
from openhcs.interop.cellprofiler.runtime.invocation import CellProfilerSourceCollection
from arraypipe.payload.runtime_tabular_values import ColumnarRows
from arraypipe.measurements.concatenated_columnar_rows import ConcatenatedColumnarRows
from arraypipe.payload.aligned_image_payload import ImagePayloadConsumption
from arraypipe.payload.runtime_image_values import ImagePayloadMetadata
from arraypipe.measurements.measurement_image_alignment import MeasurementImageReferenceDomain
from arraypipe.measurements.runtime_measurements import MeasurementRowAxisField
from arraypipe.measurements.qualified_measurement_rows import MeasurementRowOwnership
from arraypipe.measurements.measurement_sparse_columnar_rows import MeasurementSparseColumnarRows
from arraypipe.measurements.runtime_measurements import MeasurementTable
from arraypipe.object_labels.runtime_object_labels import ObjectLabelValue
from arraypipe.measurements.measurement_image_alignment import ObjectLabelsReference
from openhcs.interop.cellprofiler.runtime.measurement_execution_support import (
    PreparedObjectMeasurementInvocation,
    execute_and_record_object_measurements,
)
from openhcs.interop.cellprofiler.runtime.artifact_binding import RuntimeInputBindingRequest
from arraypipe.payload.runtime_plane_projection import RuntimeSlicePlaneAxis
from arraypipe.payload.runtime_slice_projection import RuntimeSliceProjection
from arraypipe.measurements.measurement_image_alignment import SourceImageReference
from arraypipe.measurements.measurement_table_joins import joined_measurement_source_provenance
from openhcs.interop.cellprofiler.runtime.measurement_source_names import (
    measurement_source_name_for_specs,
    single_source_name,
)
from openhcs.interop.cellprofiler.image_normalization import normalize_cellprofiler_image_payload
from arraypipe.array_callable.object_label_execution_modes import object_label_input_execution_mode_from_callable
from arraypipe.payload.runtime_projection_source_identity import preserved_image_plane_projection
from dataclasses import replace
import time

from collections.abc import Hashable
from arraypipe.array_callable.object_label_execution_modes import ObjectLabelInputExecutionMode
from arraypipe.payload.aligned_image_execution_modes import ImagePayloadExecutionMode
from openhcs.interop.cellprofiler.runtime.profile_fields import (
    dense_label_argument_stage_profile_fields,
    object_label_stage_profile_fields,
)

def object_measurement_runtime_inputs(
    *,
    object_label_execution: type[ObjectLabelInputExecutionMode],
    measurement_image: CellProfilerMeasurementImage,
    object_spec: ArtifactSpec,
    label_payload: RuntimeCallableArgument,
    adapter: CellProfilerRuntimeAdapter,
) -> tuple[
    CellProfilerMeasurementImage,
    RuntimeCallableArgument,
    RuntimeCallableArgument,
    type[ImagePayloadExecutionMode],
    tuple[CellProfilerRuntimeProfileEvent, ...],
    float,
    float,
]:
    """Prepare image, labels, payload, and execution mode for object measurement."""
    profile_enabled = runtime_profile_enabled()
    profile_events: list[CellProfilerRuntimeProfileEvent] = []
    label_payload_timer = RuntimeProfileTimer.start()
    prepared_labels = measurement_image.prepare_object_labels(
        label_payload,
        plane_projector=adapter,
    )
    if profile_enabled:
        profile_events.append(
            object_label_stage_event(
                "raw",
                measurement_image,
                object_spec,
                prepared_labels.source_projected_payload,
            )
        )
        profile_events.append(
            dense_label_stage_event(
                "measurement_image",
                measurement_image,
                object_spec,
                prepared_labels.source_projected_labels,
            )
        )
    label_payload_seconds = label_payload_timer.elapsed()

    label_align_timer = RuntimeProfileTimer.start()
    if profile_enabled:
        profile_events.append(
            dense_label_stage_event(
                "source_projected_labels",
                measurement_image,
                object_spec,
                prepared_labels.source_projected_labels,
            )
        )
    aligned_measurement_image = prepared_labels.aligned_source
    if not isinstance(aligned_measurement_image, CellProfilerMeasurementImage):
        raise TypeError(
            "CellProfiler object measurement preparation must preserve "
            "CellProfilerMeasurementImage, got "
            f"{type(aligned_measurement_image).__name__}."
        )
    measurement_labels = prepared_labels.measurement_labels
    if profile_enabled:
        profile_events.append(
            dense_label_stage_event(
                "final_labels",
                measurement_image,
                object_spec,
                measurement_labels,
            )
        )
    completion_label_payload = prepared_labels.completion_payload
    if profile_enabled:
        profile_events.append(
            object_label_stage_event(
                "completion_payload",
                measurement_image,
                object_spec,
                completion_label_payload,
            )
        )
    execution_policy = object_label_execution
    semantic_label_payload = execution_policy.semantic_label_payload(
        prepared_labels.source_projected_payload,
        completion_label_payload,
    )
    executable_labels = semantic_label_payload
    if profile_enabled:
        profile_events.append(
            dense_label_stage_event(
                "executable_labels",
                measurement_image,
                object_spec,
                executable_labels,
            )
        )
    label_align_seconds = label_align_timer.elapsed()
    execution_mode = execution_policy.image_execution_mode(
        semantic_label_payload,
        measurement_image.execution_mode,
        runtime_slice_count=len(
            RuntimeSliceProjection.alignment_slices(aligned_measurement_image.payload)
        ),
    )
    return (
        aligned_measurement_image,
        executable_labels,
        completion_label_payload,
        execution_mode,
        tuple(profile_events),
        label_payload_seconds,
        label_align_seconds,
    )

def object_measurement_batch_group_key(
    *,
    object_spec: ArtifactSpec,
    labels: RuntimeCallableArgument,
) -> tuple[Hashable, ...] | None:
    """Return a batch key only for labels with explicit object-label semantics."""
    return ImagePayload.of(labels).object_measurement_batch_group_key(object_spec)

def object_label_stage_event(
    stage: str,
    measurement_image: CellProfilerMeasurementImage,
    object_spec: ArtifactSpec,
    value: RuntimeCallableArgument,
) -> CellProfilerRuntimeProfileEvent:
    return CellProfilerRuntimeProfileEvent(
        "cp_per_object_label_stage",
        0.0,
        object_label_stage_profile_fields(
            stage,
            measurement_image,
            object_spec,
            value,
        ),
    )

def dense_label_stage_event(
    stage: str,
    measurement_image: CellProfilerMeasurementImage,
    object_spec: ArtifactSpec,
    value: RuntimeCallableArgument,
) -> CellProfilerRuntimeProfileEvent:
    return CellProfilerRuntimeProfileEvent(
        "cp_per_object_label_stage",
        0.0,
        dense_label_argument_stage_profile_fields(
            stage,
            measurement_image,
            object_spec,
            value,
        ),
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


@singledispatch
def _require_columnar_rows(value: object) -> ColumnarRows:
    raise TypeError(f'Expected ColumnarRows, got {type(value).__name__}')

@_require_columnar_rows.register(ColumnarRows)
def _(value: ColumnarRows) -> ColumnarRows:
    return value


@dataclass(slots=True)
class CellProfilerModuleExecutor:
    """Execute one generated CellProfiler module against a typed runtime adapter."""

    raw_func: Callable[..., RuntimeFunctionOutput]
    callable_contract: CallableContract

    def __post_init__(self) -> None:
        if not callable(self.raw_func):
            raise TypeError(
                "CellProfilerModuleExecutor.raw_func must be callable, got "
                f"{type(self.raw_func).__name__}."
            )
        self.callable_contract.require_processing_contract()
        runtime_adapter = self.callable_contract.runtime_adapter
        manages_io = (
            runtime_adapter is not None
            and runtime_adapter.manages_artifact_inputs
            and self.callable_contract.artifact_output_policy.records_outputs
        )
        if not manages_io:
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
        active_inputs = self.active_input_specs(cellprofiler_runtime)
        object_inputs = active_inputs.of_artifact_type(ObjectLabelsArtifactType)
        active_outputs = self.active_output_plans(cellprofiler_runtime)
        log_module_profile(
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
            log_module_profile(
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
            log_module_profile(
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
            log_module_profile(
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
        log_module_profile(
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
        log_module_profile(
            "cp_image_request",
            phase_profile.elapsed(),
            module=module_name,
            function=self.callable_contract.function_name,
        )
        phase_profile = RuntimeProfileTimer.start()
        log_module_profile(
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
        log_module_profile(
            "cp_invocation_request",
            phase_profile.elapsed(),
            module=module_name,
            function=self.callable_contract.function_name,
        )
        phase_profile = RuntimeProfileTimer.start()
        raw_output = execute_cellprofiler_function_contract(
            self.callable_contract,
            self.raw_func,
            invocation.payload,
            invocation.kwargs,
            execution_mode=invocation.execution_mode,
            plane_projection=invocation.plane_projection,
        )
        log_module_profile_deferred(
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
        log_module_profile(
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
        log_module_profile(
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
        log_module_profile(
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

    def _primary_image_inputs(
        self,
        current_image: RuntimeCallableArgument,
        adapter: CellProfilerRuntimeAdapter,
        *,
        module_type: type[CellProfilerModule],
    ) -> tuple[ArtifactSpec, ...]:
        """Apply nominal primary-image policy to exact non-parameter edges."""

        request = RuntimeInputBindingRequest.for_image(adapter, current_image)
        return module_type.primary_image_inputs(
            self.callable_contract,
            request.primary_image_inputs,
        )

    def _independent_measurement_image_inputs(
        self,
        adapter: CellProfilerRuntimeAdapter,
        current_image: RuntimeCallableArgument,
        *,
        module_type: type[CellProfilerModule],
    ) -> tuple[CellProfilerMeasurementImage, ...]:
        image_inputs = self._primary_image_inputs(
            current_image,
            adapter,
            module_type=module_type,
        )
        if image_inputs:
            return self._resolved_measurement_images(
                image_inputs,
                adapter,
                current_image,
            )
        return (
            CellProfilerMeasurementImage.unqualified(
                current_image,
                reference_domain=SourceImageReference,
            ),
        )

    def _resolved_measurement_images(
        self,
        image_inputs: tuple[ArtifactSpec, ...],
        adapter: CellProfilerRuntimeAdapter,
        current_image: RuntimeCallableArgument,
        *,
        reference_domain: type[MeasurementImageReferenceDomain] = (
            SourceImageReference
        ),
    ) -> tuple[CellProfilerMeasurementImage, ...]:
        source_aliases = ArtifactSpecCollection(image_inputs).names()
        return tuple(
            self._resolved_measurement_image(
                spec,
                adapter,
                current_image,
                source_aliases,
                reference_domain=reference_domain,
            )
            for spec in image_inputs
        )

    def _resolved_measurement_image(
        self,
        spec: ArtifactSpec,
        adapter: CellProfilerRuntimeAdapter,
        current_image: RuntimeCallableArgument,
        source_aliases: tuple[str, ...],
        *,
        reference_domain: type[MeasurementImageReferenceDomain],
    ) -> CellProfilerMeasurementImage:
        value = RuntimeInputBindingRequest.for_image(
            adapter,
            current_image,
        ).artifact_value_for_spec(spec)
        payload = normalize_cellprofiler_image_payload(
            CellProfilerOutputRecorder.for_input(spec, value).raw_runtime_input_value()
        )
        plane_projection = payload.metadata.plane_axis.preserved_leading_image_projection(
            payload, adapter, source_aliases, RuntimeSliceProjection
        )
        return CellProfilerMeasurementImage(
            source_image_name=spec.name,
            source_aliases=source_aliases,
            payload=payload,
            plane_projection=(
                replace(
                    plane_projection,
                    source_aliases=source_aliases,
                )
                if plane_projection is not None
                else None
            ),
            reference_domain=reference_domain,
        )

    def _object_label_measurement_image(
        self,
        spec: ArtifactSpec,
        adapter: CellProfilerRuntimeAdapter,
        current_image: RuntimeCallableArgument,
    ) -> CellProfilerMeasurementImage:
        payload = RuntimeInputBindingRequest.for_image(
            adapter,
            current_image,
        ).label_payload_for(spec)
        if not isinstance(payload, ObjectLabelValue):
            raise TypeError(
                f"Object measurement input {spec.name!r} requires ObjectLabelValue, "
                f"got {type(payload).__name__}."
            )
        reference_image = payload.measurement_reference_image()
        return CellProfilerMeasurementImage.unqualified(
            reference_image,
            reference_domain=ObjectLabelsReference,
            plane_projection=preserved_image_plane_projection(
                reference_image,
                adapter,
            ),
        )

    def _run_per_object_measurement(
        self,
        *,
        image: RuntimeCallableArgument,
        adapter: CellProfilerRuntimeAdapter,
        kwargs: RuntimeCallableKwargs,
        image_inputs: tuple[ArtifactSpec, ...],
        module_type: type[CellProfilerModule],
        active_input_specs: tuple[ArtifactSpec, ...],
        active_output_plans: tuple[ArtifactOutputPlan, ...],
    ) -> RuntimeCallableArgument:
        func = self.raw_func
        current_image = image
        input_image = image
        cellprofiler_runtime = adapter
        kwargs = dict(kwargs)
        function_name = self.callable_contract.function_name
        module_name = module_type.require_module_name()
        object_inputs = ArtifactSpecCollection(active_input_specs).of_artifact_type(
            ObjectLabelsArtifactType
        )
        measurement_output_plan = self.measurement_output_plan(active_output_plans)
        image_measurement_rows: list[ColumnarRows] = []
        profile_enabled = runtime_profile_enabled()
        if profile_enabled:
            measurement_images_started_at = time.perf_counter()
        if not image_inputs:
            measurement_images: tuple[CellProfilerMeasurementImage, ...] = ()
            source_image_name = None
        elif (
            self.callable_contract.image_payload_consumption
            is ImagePayloadConsumption.COMPOSED
        ):
            composed_request = self._image_request(
                current_image,
                cellprofiler_runtime,
                module_type=module_type,
                active_input_specs=active_input_specs,
            )
            measurement_images = (
                CellProfilerMeasurementImage(
                    source_image_name=measurement_source_name_for_specs(image_inputs),
                    source_aliases=ArtifactSpecCollection(image_inputs).names(),
                    payload=composed_request.payload,
                    align_to_labels=False,
                    execution_mode=composed_request.execution_mode,
                    plane_projection=composed_request.plane_projection,
                ),
            )
            source_image_name = composed_request.source_image_name
        else:
            measurement_images = self._resolved_measurement_images(
                image_inputs,
                cellprofiler_runtime,
                current_image,
                reference_domain=ObjectLabelsReference,
            )
            image_strategy = CellProfilerOutputRecorder.for_artifact_type(
                ImageArtifactType
            )
            runtime_projection = RuntimePlaneAxisValueProjection.from_projector(
                adapter,
                RuntimeSlicePlaneAxis,
                (),
            )
            projected_binding = (
                runtime_projection.runtime_input_binding_if_selected(
                    adapter=adapter,
                    current_image=current_image,
                    slice_projector=RuntimeSliceProjection,
                    binding_request_cls=RuntimeInputBindingRequest,
                )
                if runtime_projection is not None
                else None
            )
            source_names = []
            for spec, measurement_image in zip(
                image_inputs, measurement_images, strict=True
            ):
                edge = (
                    adapter.request.require_artifact_input_edge(spec.ref())
                    if projected_binding is not None
                    else None
                )
                source_name: str | None
                if edge is not None:
                    source_name = edge.main_flow_source_image_name(
                        spec=spec,
                        projected_binding=projected_binding,
                        measurement_payload=measurement_image.payload,
                        image_strategy=image_strategy,
                    )
                else:
                    source_name = image_strategy.source_image_name_from_value(
                        measurement_image.payload
                    )
                source_names.append(source_name)
            source_image_name = self._primary_image_source_name_from_sources(
                image_inputs,
                tuple(source_names),
            )
        if not measurement_images:
            measurement_images = tuple(
                self._object_label_measurement_image(
                    object_spec,
                    cellprofiler_runtime,
                    current_image,
                )
                for object_spec in object_inputs
            )
        profile_events: list[CellProfilerRuntimeProfileEvent] = []
        if profile_enabled:
            profile_events.append(
                CellProfilerRuntimeProfileEvent(
                    "cp_per_object_measurement_images",
                    time.perf_counter() - measurement_images_started_at,
                    (
                        ("images", len(measurement_images)),
                        ("objects", len(object_inputs)),
                    ),
                )
            )
        measurement_row_policy = module_type.runtime_object_measurement_row_policy()
        shared_runtime_kwargs = module_type.shared_object_measurement_runtime_kwargs(
            cellprofiler_runtime
        )
        label_payload_seconds = 0.0
        label_align_seconds = 0.0
        columnar_rows: list[ColumnarRows] = []
        processing_contract = self.callable_contract.require_processing_contract()
        measurement_invocations = tuple(
            measurement_row_policy.invocations(measurement_image, kwargs)
            for measurement_image in measurement_images
        )
        total_measurement_batch_count = sum(
            len(invocations) for invocations in measurement_invocations
        ) * (len(object_inputs) if image_inputs else 1)
        prepared_invocations: list[PreparedObjectMeasurementInvocation] = []
        for image_index, (measurement_image, invocations) in enumerate(
            zip(
                measurement_images,
                measurement_invocations,
                strict=True,
            )
        ):
            measured_objects = (
                object_inputs if image_inputs else (object_inputs[image_index],)
            )
            for object_index, object_spec in enumerate(measured_objects):
                include_image_measurements = object_index == 0
                label_payload = RuntimeInputBindingRequest.for_image(
                    cellprofiler_runtime,
                    measurement_image.payload,
                    kwargs=kwargs,
                ).label_payload_for(object_spec)
                (
                    aligned_measurement_image,
                    executable_labels,
                    completion_label_payload,
                    execution_mode,
                    preparation_profile_events,
                    label_payload_elapsed,
                    label_align_elapsed,
                ) = object_measurement_runtime_inputs(
                    object_label_execution=object_label_input_execution_mode_from_callable(
                        self.raw_func
                    ),
                    measurement_image=measurement_image,
                    object_spec=object_spec,
                    label_payload=label_payload,
                    adapter=cellprofiler_runtime,
                )
                profile_events.extend(preparation_profile_events)
                label_payload_seconds += label_payload_elapsed
                label_align_seconds += label_align_elapsed
                for invocation in invocations:
                    invocation_kwargs = (
                        module_type.object_measurement_invocation_kwargs(
                            invocation.lowered_kwargs(),
                            include_image_measurements=include_image_measurements,
                        )
                    )
                    prepared_invocations.append(
                        PreparedObjectMeasurementInvocation(
                            source_image_name=aligned_measurement_image.source_image_name,
                            execution_mode=execution_mode,
                            plane_projection=aligned_measurement_image.plane_projection,
                            func=func,
                            image=aligned_measurement_image.payload,
                            kwargs={
                                **invocation_kwargs,
                                **shared_runtime_kwargs,
                                **execution_mode.semantic_control_kwargs(
                                    processing_contract
                                ),
                                "labels": executable_labels,
                            },
                            batch_index=len(prepared_invocations),
                            batch_count=total_measurement_batch_count,
                            semantic_group_key=object_measurement_batch_group_key(
                                object_spec=object_spec, labels=completion_label_payload
                            ),
                            measurement_image=aligned_measurement_image,
                            object_spec=object_spec,
                            invocation=invocation,
                            completion_label_payload=completion_label_payload,
                        )
                    )
        (
            contract_execute_seconds,
            split_seconds,
            complete_rows_seconds,
            annotate_seconds,
        ) = execute_and_record_object_measurements(
            tuple(prepared_invocations),
            callable_contract=self.callable_contract,
            measurement_output_plan=measurement_output_plan,
            row_policy=measurement_row_policy,
            module_type=module_type,
            measurement_images=measurement_images,
            object_inputs=object_inputs,
            image_measurement_rows=image_measurement_rows,
            columnar_rows=columnar_rows,
        )
        if profile_enabled:
            profile_events.extend(
                (
                    CellProfilerRuntimeProfileEvent(
                        "cp_per_object_label_payload", label_payload_seconds
                    ),
                    CellProfilerRuntimeProfileEvent(
                        "cp_per_object_label_align", label_align_seconds
                    ),
                    CellProfilerRuntimeProfileEvent(
                        "cp_per_object_contract_execute", contract_execute_seconds
                    ),
                    CellProfilerRuntimeProfileEvent(
                        "cp_per_object_split_output", split_seconds
                    ),
                    CellProfilerRuntimeProfileEvent(
                        "cp_per_object_complete_rows",
                        complete_rows_seconds,
                    ),
                    CellProfilerRuntimeProfileEvent(
                        "cp_per_object_annotate_rows",
                        annotate_seconds,
                        (
                            (
                                "rows",
                                sum(
                                    rows.row_count()
                                    for rows in (
                                        *image_measurement_rows,
                                        *columnar_rows,
                                    )
                                ),
                            ),
                        ),
                    ),
                )
            )
        combined_source_image_name = measurement_row_policy.table_source_image_name(
            measurement_images, source_image_name
        )
        combined_source_metadata = CellProfilerSourceCollection(
            measurement_images
        ).aligned_source_metadata()
        if profile_enabled:
            record_started_at = time.perf_counter()
        table_groups = tuple(
            (row_batches, object_name)
            for row_batches, object_name in (
                (
                    tuple(image_measurement_rows),
                    measurement_row_policy.table_object_owner(
                        object_inputs,
                        contains_image_measurement_rows=True,
                    ),
                ),
                (
                    tuple(columnar_rows),
                    measurement_row_policy.table_object_owner(object_inputs),
                ),
            )
            if row_batches
        )
        if not table_groups:
            table_groups = (
                (
                    (MeasurementSparseColumnarRows.from_rows((), fields=()),),
                    measurement_row_policy.table_object_owner(object_inputs),
                ),
            )
        for row_batches, object_name in table_groups:
            rows = (
                row_batches[0]
                if len(row_batches) == 1
                else ConcatenatedColumnarRows(row_batches)
            )
            table = module_type.build_measurement_table(
                name=measurement_output_plan.name,
                rows=rows,
                subject=module_type.table_subject(
                    object_name, combined_source_image_name
                ),
                source_image_name=combined_source_image_name,
                source_metadata=combined_source_metadata,
            )
            measurement_row_policy.validate_table_ownership(table)
            cellprofiler_runtime.add_measurements(table)
        if profile_enabled:
            profile_events.append(
                CellProfilerRuntimeProfileEvent(
                    "cp_per_object_record_measurements",
                    time.perf_counter() - record_started_at,
                    (
                        (
                            "rows",
                            sum(
                                rows.row_count()
                                for rows in (*image_measurement_rows, *columnar_rows)
                            ),
                        ),
                    ),
                )
            )
            for event in profile_events:
                log_module_profile(
                    event.name,
                    event.elapsed,
                    module=module_name,
                    function=function_name,
                    **dict(event.fields),
                )
        return input_image

    def _run_per_image_measurement(
        self,
        *,
        image: RuntimeCallableArgument,
        adapter: CellProfilerRuntimeAdapter,
        kwargs: RuntimeCallableKwargs,
        module_type: type[CellProfilerModule],
        active_input_specs: tuple[ArtifactSpec, ...],
        active_output_plans: tuple[ArtifactOutputPlan, ...],
    ) -> RuntimeCallableArgument:
        func = self.raw_func
        input_image = image
        current_image = image
        cellprofiler_runtime = adapter
        kwargs = dict(kwargs)
        function_name = self.callable_contract.function_name
        module_name = module_type.require_module_name()
        measurement_output_plan = self.measurement_output_plan(active_output_plans)
        combined_rows: list[ColumnarRows] = []
        measurement_images_started_at = time.perf_counter()
        measurement_images = self._independent_measurement_image_inputs(
            cellprofiler_runtime,
            current_image,
            module_type=module_type,
        )
        log_module_profile(
            "cp_per_image_measurement_images",
            time.perf_counter() - measurement_images_started_at,
            module=module_name,
            function=function_name,
            images=len(measurement_images),
        )
        kwargs_started_at = time.perf_counter()
        runtime_kwargs = {
            **kwargs,
            **self.runtime_input_kwargs(
                cellprofiler_runtime,
                current_image,
                kwargs,
                module_type=module_type,
            ),
        }
        invocation_kwargs = runtime_kwargs
        log_module_profile(
            "cp_per_image_prepare_kwargs",
            time.perf_counter() - kwargs_started_at,
            module=module_name,
            function=function_name,
        )
        contract_execute_seconds = 0.0
        split_rows_seconds = 0.0
        combined_tables: list[MeasurementTable] = []
        for measurement_image in measurement_images:
            contract_started_at = time.perf_counter()
            raw_output = execute_cellprofiler_function_contract(
                self.callable_contract,
                func,
                measurement_image.payload,
                invocation_kwargs,
                execution_mode=measurement_image.execution_mode,
                plane_projection=measurement_image.plane_projection,
            )
            contract_execute_seconds += time.perf_counter() - contract_started_at
            split_rows_started_at = time.perf_counter()
            returned_values, matched_outputs = self._returned_output_values(
                coerce_cp_function_output(raw_output),
                cellprofiler_runtime,
            )
            measurement_output = next(
                matched_output
                for matched_output in matched_outputs
                if matched_output[0] is measurement_output_plan
            )
            matched_plan, matched_spec, matched_value = measurement_output
            measurement_record_request = CellProfilerOutputRecordRequest(
                callable_contract=self.callable_contract,
                active_input_edges=tuple(
                    cellprofiler_runtime.request.artifact_inputs.values()
                ),
                adapter=cellprofiler_runtime,
                spec=matched_spec,
                output_plan=matched_plan,
                output_value=matched_value,
                source=measurement_image,
                kwargs=invocation_kwargs,
                current_image=ImagePayload.of(measurement_image.payload),
                declared_only_outputs=CellProfilerOutputRecorder.transient_output_values(
                    callable_contract=self.callable_contract,
                    active_output_plans=active_output_plans,
                    returned_values=returned_values,
                ),
            )
            measurement_table = CellProfilerModule.measurement_table_for_request(
                measurement_record_request
            )
            combined_tables.append(measurement_table)
            combined_rows.append(
                _require_columnar_rows(
                    MeasurementRowOwnership(
                        source_image_name=measurement_table.source_image_name
                    ).annotate_rows(measurement_table.rows)
                )
            )
            split_rows_seconds += time.perf_counter() - split_rows_started_at
        log_module_profile(
            "cp_per_image_contract_execute",
            contract_execute_seconds,
            module=module_name,
            function=function_name,
        )
        log_module_profile(
            "cp_per_image_split_rows",
            split_rows_seconds,
            module=module_name,
            function=function_name,
            rows=sum(rows.row_count() for rows in combined_rows),
        )
        if not combined_rows:
            raise ValueError(
                f"{module_name} per-image measurement execution produced "
                "no measurement tables."
            )
        rows = (
            combined_rows[0]
            if len(combined_rows) == 1
            else ConcatenatedColumnarRows(tuple(combined_rows))
        )
        object_name_field = MeasurementRowAxisField.OBJECT_NAME.value
        rows_only_declare_object_name = rows.row_count() > 0 and all(
            object_name_field in row for row in rows.iter_row_mappings()
        )
        table_source_names = tuple(
            dict.fromkeys(table.source_image_name for table in combined_tables)
        )
        image_measurement_source_name = (
            table_source_names[0] if len(table_source_names) == 1 else None
        )
        if image_measurement_source_name is None:
            image_measurement_source_name = CellProfilerSourceCollection(
                measurement_images
            ).shared_source_image_name()
        if rows_only_declare_object_name:
            image_measurement_source_name = None
        source_metadata = ImagePayloadMetadata.from_mapping({}).with_source_provenance(
            joined_measurement_source_provenance(
                measurement_output_plan.name, tuple(combined_tables)
            )
        )
        record_started_at = time.perf_counter()
        cellprofiler_runtime.add_measurements(
            module_type.build_measurement_table(
                name=measurement_output_plan.name,
                rows=rows,
                subject=module_type.sample_table_subject(image_measurement_source_name),
                source_image_name=image_measurement_source_name,
                source_metadata=source_metadata,
            )
        )
        log_module_profile(
            "cp_per_image_record_measurements",
            time.perf_counter() - record_started_at,
            module=module_name,
            function=function_name,
            rows=rows.row_count(),
        )
        return input_image

    def active_input_specs(
        self,
        adapter: CellProfilerRuntimeAdapter,
    ) -> ArtifactSpecCollection:
        """Return exact callable inputs and validate compiled producer edges."""
        request_contract = adapter.request.require_callable_contract()
        if request_contract != self.callable_contract:
            raise ValueError(
                "CellProfiler runtime adapter request does not carry this "
                "executor's compiled CallableContract."
            )
        return adapter.request.selected_artifact_input_specs()

    @staticmethod
    def active_output_plans(
        adapter: CellProfilerRuntimeAdapter,
    ) -> tuple[ArtifactOutputPlan, ...]:
        """Return the exact runtime output plans selected by the compiler."""
        return tuple(adapter.request.artifact_outputs.values())

    def runtime_input_kwargs(
        self,
        adapter: CellProfilerRuntimeAdapter,
        current_image: RuntimeCallableArgument,
        kwargs: RuntimeCallableKwargs,
        *,
        module_type: type[CellProfilerModule],
        primary_image: RuntimeCallableArgument | None = None,
    ) -> dict[str, RuntimeCallableArgument]:
        return module_type._runtime_input_kwargs(
            self, adapter, kwargs, current_image, primary_image
        )

    @staticmethod
    def input_source_image_name(
        adapter: CellProfilerRuntimeAdapter,
        current_image: RuntimeCallableArgument,
        *,
        active_input_specs: tuple[ArtifactSpec, ...],
    ) -> str | None:
        input_binding = RuntimeInputBindingRequest.for_image(
            adapter, current_image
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
            else coerce_cp_callable_argument(
                runtime_projection.project_value(
                    current_image,
                    RuntimeSliceProjection,
                )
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
                current_image_payload = coerce_cp_callable_argument(
                    runtime_projection.project_value(
                        current_image_payload,
                        RuntimeSliceProjection,
                    )
                )
            return CellProfilerImageRequest(
                input_binding_request=binding_request,
                input_edges=input_edges,
                payload=current_image_payload,
                source_image_name=self.input_source_image_name(
                    adapter,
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
        input_binding = replace(
            input_binding, current_image=ImagePayload.of(current_runtime_payload)
        )
        primary_input_edges = []
        for spec in image_inputs:
            edge = input_binding.input_edge_for_spec(spec)
            scope = adapter.request.execution_scope
            if scope is not None and edge.for_edge_image_request(spec, adapter):
                value = coerce_cp_callable_argument(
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
        profile_enabled = runtime_profile_enabled()
        if profile_enabled:
            phase_started_at = time.perf_counter()
        else:
            phase_started_at = 0.0
        module_name = module_type.require_module_name()
        bound_runtime_kwargs = self.runtime_input_kwargs(
            adapter,
            current_image,
            kwargs,
            module_type=module_type,
            primary_image=image_request.payload,
        )
        if profile_enabled:
            log_module_profile(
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
            log_module_profile(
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
            runtime_kwargs = {
                k: coerce_cp_callable_argument(v)
                for k, v in runtime_projection.project_kwargs(
                    runtime_kwargs,
                    RuntimeSliceProjection,
                ).items()
            }
        if profile_enabled:
            log_module_profile(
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
            log_module_profile(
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
            semantic_controls=execution_mode.semantic_control_kwargs(
                self.callable_contract.require_processing_contract()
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
