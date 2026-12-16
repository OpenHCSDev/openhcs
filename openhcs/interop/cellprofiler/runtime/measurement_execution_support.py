"""Shared support for CellProfiler measurement execution flows."""

from __future__ import annotations

from collections.abc import Callable, Sequence
from dataclasses import dataclass
from functools import partial
import time

from arraypipe.artifacts.plans import ArtifactOutputPlan
from arraypipe.artifacts.specs import ArtifactSpec
from arraypipe.callable.callable_contract import CallableContract
from arraypipe.callable.runtime_batch_contracts import RuntimeBatchInvocationRequest
from arraypipe.callable.runtime_batch_executors import RuntimeBatchExecutionDomain
from arraypipe.payload.runtime_image_values import ImagePayload
from arraypipe.payload.runtime_tabular_values import ColumnarRows
from arraypipe.steps.function_runtime import (
    RuntimeCallableArgument,
    RuntimeFunctionOutput,
)

from openhcs.interop.cellprofiler.runtime.function_contract_execution import (
    _execute_runtime_batch_invocation,
)
from openhcs.interop.cellprofiler.runtime.measurement_image_requests import CellProfilerMeasurementImage
from openhcs.interop.cellprofiler.runtime.measurement_rows import (
    measurement_table_rows,
)
from openhcs.interop.cellprofiler.runtime.runtime_profile import CellProfilerRuntimeProfileLogger

from openhcs.interop.cellprofiler.module_declarations import CellProfilerModule
from openhcs.interop.cellprofiler.runtime.object_measurement_row_policies import (
    CellProfilerObjectMeasurementRowPolicy,
    ObjectMeasurementInvocation,
)
ObjectMeasurementBatchExecutor = Callable[
    [
        Callable[..., RuntimeFunctionOutput],
        tuple[RuntimeBatchInvocationRequest, ...],
        Callable[
            [Callable[..., RuntimeFunctionOutput], RuntimeBatchInvocationRequest],
            RuntimeCallableArgument,
        ],
    ],
    Sequence[RuntimeCallableArgument],
]


@dataclass(frozen=True, slots=True, kw_only=True)
class PreparedObjectMeasurementInvocation(RuntimeBatchInvocationRequest):
    """One prepared object-measurement invocation plus output ownership context."""

    measurement_image: CellProfilerMeasurementImage
    object_spec: ArtifactSpec
    invocation: ObjectMeasurementInvocation
    completion_label_payload: RuntimeCallableArgument

    def handle_object_intensity_prepared_labels_for_batch_group(self, ObjectIntensityMeasurementContext, ObjectIntensityPreparedLabels):
        context = ObjectIntensityMeasurementContext.from_runtime_request(self)
        return ImagePayload.of(
            self.completion_label_payload
        ).prepare_batch_object_intensity_labels(
            image_data=self.image.data,
            slice_index=context.slice_index,
            prepared_labels_cls=ObjectIntensityPreparedLabels,
        )

    def handle_object_label_context(self, label_payload):
        return self.completion_label_payload


def execute_and_record_object_measurements(
    invocations: tuple[PreparedObjectMeasurementInvocation, ...],
    *,
    callable_contract: CallableContract,
    measurement_output_plan: ArtifactOutputPlan,
    row_policy: CellProfilerObjectMeasurementRowPolicy,
    module_type: type[CellProfilerModule],
    measurement_images: tuple[CellProfilerMeasurementImage, ...],
    object_inputs: tuple[ArtifactSpec, ...],
    image_measurement_rows: list[ColumnarRows],
    columnar_rows: list[ColumnarRows],
) -> tuple[float, float, float, float]:
    """Execute an ordered object-measurement roster and record its outputs.

    Returns ``(contract_execute_seconds, split_seconds, complete_rows_seconds, annotate_seconds)``.
    """
    split_seconds = 0.0
    complete_rows_seconds = 0.0
    annotate_seconds = 0.0

    def _record(
        raw_output: RuntimeCallableArgument,
        prepared_invocation: PreparedObjectMeasurementInvocation,
    ) -> None:
        nonlocal split_seconds, complete_rows_seconds, annotate_seconds
        split_started_at = time.perf_counter()
        _returned_values, matched_outputs = (
            callable_contract.resolve_returned_plan_values(
                raw_output,
                (measurement_output_plan,),
            )
        )
        split_seconds += time.perf_counter() - split_started_at
        _output_plan, _output_spec, output_value = matched_outputs[0]
        emitted_measurement_rows = measurement_table_rows(output_value)
        CellProfilerRuntimeProfileLogger.log_module_profile(
            "cp_per_object_output_rows",
            0.0,
            artifact_count=len(matched_outputs),
            emitted_type=type(emitted_measurement_rows).__name__,
            emitted_rows=len(emitted_measurement_rows),
        )
        raw_measurement_rows = row_policy.project_rows(
            emitted_measurement_rows,
            prepared_invocation.invocation,
        )
        object_measurement_rows, non_object_measurement_rows = (
            row_policy.split_scoped_rows(raw_measurement_rows)
        )
        complete_rows_started_at = time.perf_counter()
        measurement_rows = row_policy.complete_rows(
            object_measurement_rows,
            label_payload=prepared_invocation.completion_label_payload,
        )
        complete_rows_seconds += time.perf_counter() - complete_rows_started_at
        measurement_image = prepared_invocation.measurement_image
        if non_object_measurement_rows.row_count():
            annotate_started_at = time.perf_counter()
            ownership = row_policy.row_ownership_for_image(
                measurement_image=measurement_image,
                measurement_images=measurement_images,
            )
            image_measurement_rows.append(
                module_type.prepare_measurement_record_rows(
                    ownership.annotate_rows(non_object_measurement_rows),
                    source_image_name=measurement_image.source_image_name,
                )
            )
            annotate_seconds += time.perf_counter() - annotate_started_at
        annotate_started_at = time.perf_counter()
        ownership = row_policy.row_ownership(
            measurement_image=measurement_image,
            measurement_images=measurement_images,
            object_name=prepared_invocation.object_spec.name,
            object_inputs=object_inputs,
            contains_image_measurement_rows=bool(image_measurement_rows),
        )
        columnar_rows.append(
            module_type.prepare_measurement_record_rows(
                ownership.annotate_rows(measurement_rows),
                source_image_name=measurement_image.source_image_name,
            )
        )
        annotate_seconds += time.perf_counter() - annotate_started_at

    func = callable_contract.resolve_canonical_raw_callable()
    batch_executor = callable_contract.runtime_batch_executor(
        RuntimeBatchExecutionDomain.MEASUREMENT_IMAGES
    )
    executable_requests = None
    if batch_executor is not None:
        processing_contract = callable_contract.require_processing_contract()
        batch_requests = tuple(
            invocation.batch_executor_request(processing_contract=processing_contract)
            for invocation in invocations
        )
        if all(request is not None for request in batch_requests):
            executable_requests = tuple(
                request for request in batch_requests if request is not None
            )

    if batch_executor is not None and executable_requests is not None:
        contract_started_at = time.perf_counter()
        raw_outputs = tuple(
            batch_executor(
                func,
                executable_requests,
                partial(_execute_runtime_batch_invocation, callable_contract),
            )
        )
        contract_execute_seconds = time.perf_counter() - contract_started_at
        if len(raw_outputs) != len(invocations):
            raise ValueError(
                f"{callable_contract.function_name} measurement-image batch executor returned "
                f"{len(raw_outputs)} outputs for {len(invocations)} requests."
            )
        ordered_batch_outputs = {
            prepared_invocation.batch_index: (raw_output, prepared_invocation)
            for raw_output, prepared_invocation in zip(
                raw_outputs, invocations, strict=True
            )
        }
        for order_index in range(len(ordered_batch_outputs)):
            raw_output, prepared_invocation = ordered_batch_outputs[order_index]
            _record(raw_output, prepared_invocation)
    else:
        contract_execute_seconds = 0.0
        for prepared_invocation in invocations:
            contract_started_at = time.perf_counter()
            raw_output = _execute_runtime_batch_invocation(
                callable_contract, func, prepared_invocation
            )
            contract_execute_seconds += time.perf_counter() - contract_started_at
            _record(raw_output, prepared_invocation)

    return (
        contract_execute_seconds,
        split_seconds,
        complete_rows_seconds,
        annotate_seconds,
    )
