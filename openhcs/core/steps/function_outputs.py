"""Output finalization for FunctionStep execution."""

from __future__ import annotations

import logging
import time
from collections.abc import Callable
from dataclasses import replace
from typing import TypeVar


from openhcs.constants.constants import Backend
from openhcs.core.execution.compiled_step_plan import CompiledStepPlan
from openhcs.core.payload.image_file_serialization import ImageFileFormat
from openhcs.core.payload.runtime_profile import RuntimeProfileLogger
from openhcs.core.context.step_execution_observation import StepExecutionObservation
from openhcs.core.steps.function_artifact_materialization import ArtifactMaterializationTargetPlan
from openhcs.core.steps.function_io import (
    prepare_storage_image_payloads,
    save_materialized_data,
    zarr_output_batch_layout,
)
from openhcs.core.steps.function_output_manifest import step_output_manifest
from openhcs.core.steps.metadata_targets import OpenHCSMetadataTarget
from openhcs.core.steps.stream_output_batch import StreamOutputsAuthority, StreamPayload


logger = logging.getLogger(__name__)


def finalize_function_step_outputs(
    context: ExecutingContext,
    plan: CompiledStepPlan,
) -> StepExecutionObservation:
    """Save and publish one step's actual outputs before releasing their payloads."""
    if not RuntimeProfileLogger.enabled():
        MemoryOutputWriter.write_if_needed(context, plan)
        MaterializedImageOutputWriter.write_if_needed(context, plan)
        StreamOutputsAuthority.stream_outputs(context, plan)
        materializations = ArtifactMaterializationTargetPlan.materialize(context, plan)
        projection_entries = OpenHCSMetadataTarget.observe_for_step(
            context, plan, artifact_materializations=materializations
        )
    else:
        _profile_finalization_phase(
            "finalize_memory_outputs",
            lambda: MemoryOutputWriter.write_if_needed(context, plan),
            plan,
        )
        _profile_finalization_phase(
            "finalize_materialized_images",
            lambda: MaterializedImageOutputWriter.write_if_needed(context, plan),
            plan,
        )
        _profile_finalization_phase(
            "finalize_stream_outputs",
            lambda: StreamOutputsAuthority.stream_outputs(context, plan),
            plan,
        )
        materializations = _profile_finalization_phase(
            "finalize_runtime_artifacts",
            lambda: ArtifactMaterializationTargetPlan.materialize(context, plan),
            plan,
        )
        projection_entries = _profile_finalization_phase(
            "finalize_openhcs_metadata",
            lambda: OpenHCSMetadataTarget.observe_for_step(
                context, plan, artifact_materializations=materializations
            ),
            plan,
        )
    return replace(
        StepExecutionObservation.combine(
            item.observation(plan, context) for item in materializations
        ),
        source_projection_entries_by_target=projection_entries,
    )


_FinalizationResult = TypeVar("_FinalizationResult")


def _profile_finalization_phase(
    label: str,
    operation: Callable[[], _FinalizationResult],
    plan: CompiledStepPlan,
) -> _FinalizationResult:
    started_at = time.perf_counter()
    result = operation()
    RuntimeProfileLogger.log(
        logger,
        label,
        time.perf_counter() - started_at,
        step=plan.step_index,
        step_name=plan.step_name,
        axis_id=plan.axis_id,
    )
    return result


class MemoryOutputWriter:
    """Writes memory-backed step outputs to the configured write backend."""

    @classmethod
    def write_if_needed(
        cls,
        context: ExecutingContext,
        plan: CompiledStepPlan,
    ) -> None:
        if plan.write_backend == Backend.MEMORY.value:
            return

        produced_outputs = step_output_manifest(context).image_records_for(plan)
        if not produced_outputs:
            return
        memory_paths = [record.memory_path(plan) for record in produced_outputs]
        memory_data = context.filemanager.load_batch(
            memory_paths,
            Backend.MEMORY.value,
        )
        output_paths = [
            record.path_under(plan.output_dir) for record in produced_outputs
        ]
        handler = context.microscope_handler
        parser = handler.parser
        microscope_type = handler.source_name
        row, col = parser.extract_component_coordinates(plan.axis_id)
        context.filemanager.ensure_directory(
            plan.output_dir,
            plan.write_backend,
        )
        payloads = cls.payloads(memory_data, output_paths, plan)
        tiff_config = context.tiff_config
        if plan.write_backend != Backend.DISK.value:
            batches = ((tuple(range(len(output_paths))), None),)
        elif tiff_config is None:
            batches = ImageFileFormat.storage_write_batches(
                memory_data, output_paths
            )
        else:
            batches = ImageFileFormat.storage_write_batches_with_config(
                memory_data, output_paths, tiff_config
            )
        for indices, config in batches:
            context.filemanager.save_batch(
                [payloads[index] for index in indices],
                [output_paths[index] for index in indices],
                plan.write_backend,
                chunk_name=plan.axis_id,
                zarr_config=plan.zarr_config,
                batch_layout=zarr_output_batch_layout(
                    tuple(produced_outputs[index] for index in indices)
                ),
                row=row,
                col=col,
                parser_name=parser.__class__.__name__,
                microscope_type=microscope_type,
                **({"tiff_config": config} if config is not None else {}),
            )

    @staticmethod
    def payloads(
        memory_data: list[StreamPayload],
        memory_paths: list[str],
        plan: CompiledStepPlan,
    ) -> list[StreamPayload]:
        return prepare_storage_image_payloads(
            memory_data,
            memory_paths,
            plan.write_backend,
        )


class MaterializedImageOutputWriter:
    """Materializes image outputs for steps configured with materialized output."""

    @staticmethod
    def write_if_needed(
        context: ExecutingContext,
        plan: CompiledStepPlan,
    ) -> None:
        materialized_output = plan.materialized_output
        if materialized_output is None:
            return

        produced_outputs = step_output_manifest(context).image_records_for(plan)
        memory_paths = [record.memory_path(plan) for record in produced_outputs]
        if not produced_outputs:
            return
        memory_data = context.filemanager.load_batch(
            memory_paths,
            Backend.MEMORY.value,
        )
        materialized_paths = [
            record.path_under(materialized_output.output_dir)
            for record in produced_outputs
        ]

        context.filemanager.ensure_directory(
            materialized_output.output_dir,
            materialized_output.backend,
        )
        save_materialized_data(
            context.filemanager,
            memory_data,
            materialized_paths,
            materialized_output.backend,
            plan.zarr_config,
            context,
            plan.axis_id,
            output_identities=produced_outputs,
        )
        logger.info(
            "Materialized %s files to %s",
            len(materialized_paths),
            materialized_output.output_dir,
        )
