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
from openhcs.interop.cellprofiler.runtime.output_recording import (
    CellProfilerOutputRecorder,
)
from openhcs.interop.cellprofiler.runtime.profile_fields import (
    cellprofiler_profile_payload_fields,
)
from openhcs.interop.cellprofiler.runtime.runtime_profile import (
    CellProfilerRuntimeProfileLogger,
)
from openhcs.interop.cellprofiler.runtime.measurement_image_requests import CellProfilerMeasurementImage
from openhcs.interop.cellprofiler.runtime.module_invocation_requests import CellProfilerModuleExecutionBase
from openhcs.interop.cellprofiler.runtime.output_record_request import CellProfilerOutputRecordRequest
from openhcs.interop.cellprofiler.runtime.runtime_profile import CellProfilerRuntimeProfileEvent
from openhcs.interop.cellprofiler.runtime.object_measurement_inputs import CellProfilerRuntimeProfiler
from openhcs.interop.cellprofiler.runtime.invocation import CellProfilerSourceCollection
from arraypipe.payload.runtime_tabular_values import ColumnarRows
from arraypipe.measurements.concatenated_columnar_rows import ConcatenatedColumnarRows
from arraypipe.artifacts.payload_kinds import ImageArtifactType
from arraypipe.callable.callable_declarations import ImagePayloadConsumption
from arraypipe.payload.runtime_image_values import ImagePayloadMetadata
from arraypipe.measurements.measurement_image_alignment import MeasurementImageReferenceDomain
from arraypipe.measurements.runtime_measurements import MeasurementRowAxisField
from arraypipe.measurements.qualified_measurement_rows import MeasurementRowOwnership
from arraypipe.measurements.measurement_sparse_columnar_rows import MeasurementSparseColumnarRows
from arraypipe.measurements.runtime_measurements import MeasurementTable
from arraypipe.object_labels.runtime_object_labels import ObjectLabelValue
from arraypipe.measurements.measurement_image_alignment import ObjectLabelsReference
from openhcs.interop.cellprofiler.runtime.measurement_execution_support import ObjectMeasurementOutputRecorder
from openhcs.interop.cellprofiler.runtime.measurement_execution_support import PreparedObjectMeasurementInvocation
from openhcs.interop.cellprofiler.runtime.artifact_binding import RuntimeInputBindingRequest
from arraypipe.payload.runtime_plane_projection import RuntimeSlicePlaneAxis
from arraypipe.payload.runtime_slice_projection import RuntimeSliceProjection
from arraypipe.measurements.measurement_image_alignment import SourceImageReference
from openhcs.interop.cellprofiler.runtime.module_invocation_requests import _execution_mode_semantic_control_kwargs
from typing import cast
from arraypipe.measurements.measurement_table_joins import joined_measurement_source_provenance
from openhcs.interop.cellprofiler.runtime.measurement_source_names import measurement_source_name_for_specs
from openhcs.interop.cellprofiler.image_normalization import normalize_cellprofiler_image_payload
from arraypipe.pipeline.function_contracts import object_label_input_execution_mode_from_callable
from openhcs.interop.cellprofiler.runtime.object_measurement_inputs import object_measurement_batch_group_key
from openhcs.interop.cellprofiler.runtime.object_measurement_inputs import object_measurement_runtime_inputs
from arraypipe.payload.runtime_projection_source_identity import preserved_image_plane_projection
from dataclasses import replace
import time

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
class CellProfilerModuleExecutor(CellProfilerModuleExecutionBase):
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
        profiler = CellProfilerRuntimeProfiler(
            module_type.require_module_name(),
            function_name,
        )
        object_inputs = ArtifactSpecCollection(active_input_specs).of_artifact_type(
            ObjectLabelsArtifactType
        )
        measurement_output_plan = self.measurement_output_plan(active_output_plans)
        image_measurement_rows: list[ColumnarRows] = []
        profile_enabled = CellProfilerRuntimeProfileLogger.enabled()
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
        contract_execute_seconds = 0.0
        columnar_rows: list[ColumnarRows] = []
        processing_contract = self.callable_contract.require_processing_contract()
        output_recorder = ObjectMeasurementOutputRecorder(
            callable_contract=self.callable_contract,
            measurement_output_plan=measurement_output_plan,
            row_policy=measurement_row_policy,
            module_type=module_type,
            measurement_images=measurement_images,
            object_inputs=object_inputs,
            image_measurement_rows=image_measurement_rows,
            columnar_rows=columnar_rows,
        )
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
                                **_execution_mode_semantic_control_kwargs(
                                    processing_contract,
                                    execution_mode,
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
        contract_execute_seconds = output_recorder.execute(tuple(prepared_invocations))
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
                        "cp_per_object_split_output", output_recorder.split_seconds
                    ),
                    CellProfilerRuntimeProfileEvent(
                        "cp_per_object_complete_rows",
                        output_recorder.complete_rows_seconds,
                    ),
                    CellProfilerRuntimeProfileEvent(
                        "cp_per_object_annotate_rows",
                        output_recorder.annotate_seconds,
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
            profiler.record_events(tuple(profile_events))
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
        profiler = CellProfilerRuntimeProfiler(
            module_name,
            function_name,
        )
        measurement_output_plan = self.measurement_output_plan(active_output_plans)
        combined_rows: list[ColumnarRows] = []
        measurement_images_started_at = time.perf_counter()
        measurement_images = self._independent_measurement_image_inputs(
            cellprofiler_runtime,
            current_image,
            module_type=module_type,
        )
        profiler.record(
            "cp_per_image_measurement_images",
            time.perf_counter() - measurement_images_started_at,
            images=len(measurement_images),
        )
        kwargs_started_at = time.perf_counter()
        runtime_kwargs = {
            **kwargs,
            **self.for_adapter(cellprofiler_runtime).runtime_input_kwargs(
                current_image,
                kwargs,
                module_type=module_type,
            ),
        }
        invocation_kwargs = runtime_kwargs
        profiler.record(
            "cp_per_image_prepare_kwargs",
            time.perf_counter() - kwargs_started_at,
        )
        contract_execute_seconds = 0.0
        split_rows_seconds = 0.0
        combined_tables: list[MeasurementTable] = []
        for measurement_image in measurement_images:
            contract_started_at = time.perf_counter()
            raw_output = _CELLPROFILER_FUNCTION_CONTRACT_EXECUTOR.execute(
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
                cast(RuntimeFunctionOutput, raw_output),
                cellprofiler_runtime,
            )
            measurement_output = next(
                matched_output
                for matched_output in matched_outputs
                if matched_output[0] is measurement_output_plan
            )
            matched_plan, matched_spec, matched_value = measurement_output
            measurement_record_request = CellProfilerOutputRecordRequest.for_output(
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
                current_image=measurement_image.payload,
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
                cast(
                    ColumnarRows,
                    MeasurementRowOwnership(
                        source_image_name=measurement_table.source_image_name
                    ).annotate_rows(measurement_table.rows),
                )
            )
            split_rows_seconds += time.perf_counter() - split_rows_started_at
        profiler.record("cp_per_image_contract_execute", contract_execute_seconds)
        profiler.record(
            "cp_per_image_split_rows",
            split_rows_seconds,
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
        profiler.record(
            "cp_per_image_record_measurements",
            time.perf_counter() - record_started_at,
            rows=rows.row_count(),
        )
        return input_image
