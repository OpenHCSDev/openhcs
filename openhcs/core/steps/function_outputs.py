"""Output finalization for FunctionStep execution."""

from __future__ import annotations

import logging
import time
from collections.abc import Callable, Sequence
from dataclasses import dataclass, field, replace
from pathlib import Path
from typing import TypeVar

import numpy as np
from polystore.streaming.identity import StreamProducerIdentity
from polystore.streaming.viewer_transport import ViewerStreamProducer, ViewerStreamSourceMetadata

from openhcs.constants.constants import Backend
from openhcs.core.axes.axis_filter import step_axis_allows_config
from openhcs.core.execution.compiled_step_plan import CompiledStepPlan
from openhcs.core.payload.image_file_serialization import ImageFileFormat
from openhcs.core.payload.runtime_array_values import RuntimeArrayData
from openhcs.core.payload.runtime_profile import RuntimeProfileLogger
from openhcs.core.payload.runtime_projection_source_identity import (
    RequiredSourceComponentMetadata,
    RuntimeProjectionSourceIdentityRequest,
)
from openhcs.core.source.source_image_identity import SourceImageIdentity
from openhcs.core.context.step_execution_observation import StepExecutionObservation
from openhcs.core.steps.function_artifact_materialization import ArtifactMaterializationTargetPlan
from openhcs.core.steps.function_io import (
    prepare_storage_image_payloads,
    save_materialized_data,
    zarr_output_batch_layout,
)
from openhcs.core.steps.function_output_identity import (
    FunctionOutputIdentity,
)
from openhcs.core.steps.function_output_manifest import step_output_manifest
from openhcs.core.steps.metadata_targets import OpenHCSMetadataTarget
from openhcs.core.steps.stream_component_semantics import StreamComponentMessageExtraAuthority
from openhcs.core.payload.runtime_slice_projection import RuntimeProjectedPayloadItem
from openhcs.core.steps.stream_payload_metadata_projector import (
    StreamImagePayloadMetadataProjector,
    StreamSourceComponentMetadataItems,
    StreamViewerComponentMetadataProjector,
)


logger = logging.getLogger(__name__)
StreamPayload = RuntimeArrayData


def stream_payload_summary(data: object) -> str:
    """Return bounded facts about streamed item data for runtime diagnostics."""
    if not isinstance(data, np.ndarray):
        return f"type={type(data).__name__}"

    summary = (
        f"shape={tuple(int(axis) for axis in data.shape)} "
        f"dtype={data.dtype} size={int(data.size)} "
        f"nonzero={int(np.count_nonzero(data))}"
    )
    if not data.size:
        return summary
    return f"{summary} min={data.min()} max={data.max()}"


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


@dataclass(frozen=True)
class StreamOutputItem(RuntimeProjectedPayloadItem):
    """One projected image payload and its stream-visible output path."""

    output_path: str = field(kw_only=True)
    producer_identity: StreamProducerIdentity = field(kw_only=True)

    @property
    def source_component_metadata(self) -> SourceComponentMetadata:
        return self.require_source_component_metadata()


@dataclass(frozen=True)
class StreamOutputBatch:
    """Projected viewer stream items with one authoritative display projection."""

    items: tuple[StreamOutputItem, ...]
    producer: ViewerStreamProducer

    @staticmethod
    def _validate_inputs(
        payloads: Sequence[StreamPayload],
        paths: Sequence[str],
        produced_outputs: tuple[ProducedOutputSemantics, ...],
    ) -> None:
        if len(payloads) != len(paths):
            raise ValueError(
                "Streaming payload/path cardinality mismatch: "
                f"{len(payloads)} payloads for {len(paths)} paths."
            )
        if len(payloads) != len(produced_outputs):
            raise ValueError(
                "Streaming payload/output-record cardinality mismatch: "
                f"{len(payloads)} payloads for "
                f"{len(produced_outputs)} output records."
            )
        if not produced_outputs:
            raise ValueError("Streaming requires at least one produced output record.")

    @classmethod
    def from_projection(
        cls,
        *,
        parser: FilenameParser,
        payloads: Sequence[StreamPayload],
        paths: Sequence[str],
        produced_outputs: tuple[ProducedOutputSemantics, ...],
    ) -> StreamOutputBatch:
        payloads = tuple(payloads)
        paths = tuple(paths)
        cls._validate_inputs(payloads, paths, produced_outputs)
        projection = produced_outputs[0].producer_identity.route_parts()
        for produced_output in produced_outputs[1:]:
            if produced_output.producer_identity.route_parts() != projection:
                raise ValueError(
                    "A viewer stream batch cannot mix producer projections."
                )

        items: list[StreamOutputItem] = []
        for payload, path, produced_output in zip(
            payloads,
            paths,
            produced_outputs,
            strict=True,
        ):
            projected_items = tuple(
                cls.project_item(
                    RuntimeProjectionSourceIdentityRequest(
                        value=produced_output.contextualize_image_payload(payload),
                        source_description=path,
                    )
                )
            )
            for projected_item in projected_items:
                stream_path = cls.stream_path_for_projected_item(
                    projected_item,
                    produced_path=path,
                    produced_output=produced_output,
                    parser=parser,
                    projected_item_count=len(projected_items),
                )
                source_metadata = projected_item.require_source_component_metadata()
                logger.info(
                    "🔬 STREAM SEND: path=%s components=%s %s",
                    stream_path,
                    dict(source_metadata),
                    stream_payload_summary(projected_item.data),
                )
                items.append(
                    StreamOutputItem(
                        value=projected_item.value,
                        source_description=projected_item.source_description,
                        runtime_plane_metadata=projected_item.runtime_plane_metadata,
                        output_path=stream_path,
                        producer_identity=produced_output.producer_identity,
                    )
                )

        return cls(
            items=tuple(items),
            producer=ViewerStreamProducer.from_identities(
                tuple(item.producer_identity for item in items)
            ),
        )

    @classmethod
    def from_projection_groups(
        cls,
        *,
        parser: FilenameParser,
        payloads: Sequence[StreamPayload],
        paths: Sequence[str],
        produced_outputs: tuple[ProducedOutputSemantics, ...],
    ) -> tuple[StreamOutputBatch, ...]:
        payloads = tuple(payloads)
        paths = tuple(paths)
        cls._validate_inputs(payloads, paths, produced_outputs)
        projections: dict[
            tuple[str, ...], list[tuple[StreamPayload, str, ProducedOutputSemantics]]
        ] = {}
        for payload, path, produced_output in zip(
            payloads,
            paths,
            produced_outputs,
            strict=True,
        ):
            projection = produced_output.producer_identity.route_parts()
            projections.setdefault(projection, []).append(
                (payload, path, produced_output)
            )
        return tuple(
            cls.from_projection(
                parser=parser,
                payloads=tuple(payload for payload, _path, _record in members),
                paths=tuple(path for _payload, path, _record in members),
                produced_outputs=tuple(record for _payload, _path, record in members),
            )
            for members in projections.values()
        )

    @property
    def is_empty(self) -> bool:
        return not self.items

    @property
    def data_list(self) -> list[StreamPayload]:
        return [item.data for item in self.items]

    @property
    def paths(self) -> list[str]:
        return [item.output_path for item in self.items]

    @property
    def source_metadata_items(self) -> StreamSourceComponentMetadataItems:
        return StreamSourceComponentMetadataItems.from_values(
            values
            for item in self.items
            for values in StreamSourceComponentMetadataItems.from_image_metadata(
                item.metadata,
                fallback_source_identity=SourceImageIdentity(
                    component_metadata=item.source_component_metadata,
                ),
            ).values
        )

    def viewer_source_metadata(
        self, component_order: tuple[str, ...]
    ) -> ViewerStreamSourceMetadata:
        """Keep one scalar route address per image, excluding its plane axes."""
        return StreamViewerComponentMetadataProjector.for_item_fields(
            component_order,
            self.item_fields(component_order),
        ).indexed_source_metadata(
            tuple(item.source_component_metadata for item in self.items)
        )

    def item_fields(self, component_order: tuple[str, ...]) -> dict:
        fields_by_item = tuple(
            StreamImagePayloadMetadataProjector.item_fields(
                item.metadata,
                component_order,
            )
            for item in self.items
        )
        if not fields_by_item:
            return {}
        item_fields = fields_by_item[0]
        if any(fields != item_fields for fields in fields_by_item[1:]):
            raise ValueError(
                "One viewer stream batch cannot mix image-axis metadata fields."
            )
        return item_fields

    def partition_by_item_fields(
        self,
        component_order: tuple[str, ...],
    ) -> tuple[StreamOutputBatch, ...]:
        """Partition this producer projection into transport-homogeneous batches."""
        return tuple(
            type(self)(
                items=tuple(self.items[index] for index in indices),
                producer=ViewerStreamProducer.from_identities(
                    tuple(self.items[index].producer_identity for index in indices)
                ),
            )
            for indices in StreamImagePayloadMetadataProjector.partition_indices(
                (item.metadata for item in self.items), component_order
            )
        )

    @staticmethod
    def project_item(
        request: RuntimeProjectionSourceIdentityRequest,
    ) -> tuple[RuntimeProjectedPayloadItem, ...]:
        return (
            RequiredSourceComponentMetadata
        ).project_payload_items(request)

    @staticmethod
    def stream_path_for_projected_item(
        projected_item: RuntimeProjectedPayloadItem,
        *,
        produced_path: str,
        produced_output: ProducedOutputSemantics,
        parser: FilenameParser,
        projected_item_count: int,
    ) -> str:
        """Return the stream-visible path for one projected payload item."""
        if projected_item_count <= 1:
            return produced_path
        identity = FunctionOutputIdentity.from_metadata(
            parser,
            projected_item.metadata,
            fallback_identity_path=produced_path,
        )
        if identity is None:
            return produced_path
        identity = produced_output.apply_filename_qualifier(identity)
        filename = identity.filename(parser)
        return str(Path(produced_path).parent / filename)


class StreamOutputsAuthority:
    """Streams step image outputs through viewer backends."""

    @staticmethod
    def stream_outputs(
        context: ExecutingContext,
        plan: CompiledStepPlan,
    ) -> None:
        for config_instance in plan.streaming_configs.values():
            if not step_axis_allows_config(
                context.step_axis_filters,
                step_index=plan.step_index,
                config=config_instance,
                axis_id=context.axis_id,
            ):
                logger.debug(
                    "Skipping %s streaming for step %s, axis %s (filtered out)",
                    type(config_instance).__name__,
                    plan.step_name,
                    context.axis_id,
                )
                continue
            produced_outputs = step_output_manifest(context).image_records_for(plan)
            memory_paths = [record.memory_path(plan) for record in produced_outputs]
            if not memory_paths:
                logger.info(
                    "No produced image outputs to stream for step %s.",
                    plan.step_name,
                )
                continue
            streaming_paths = plan.streaming_paths_for(
                produced_outputs, memory_paths
            )

            streaming_payloads: list[StreamPayload] = list(
                context.filemanager.load_batch(
                    memory_paths,
                    Backend.MEMORY.value,
                )
            )
            stream_batches = StreamOutputBatch.from_projection_groups(
                parser=context.microscope_handler.parser,
                payloads=streaming_payloads,
                paths=streaming_paths,
                produced_outputs=produced_outputs,
            )
            stream_batches = tuple(
                stream_batch
                for stream_batch in stream_batches
                if not stream_batch.is_empty
            )
            if not stream_batches:
                logger.info(
                    "No streamable image outputs for step %s after stack projection.",
                    plan.step_name,
                )
                continue
            viewer_surface = config_instance.streaming_viewer_surface(context)
            for producer_batch in stream_batches:
                producer_metadata = StreamComponentMessageExtraAuthority.from_context(
                    viewer_surface,
                    context=context,
                    source_metadata_items=producer_batch.source_metadata_items,
                )
                for stream_batch in producer_batch.partition_by_item_fields(
                    producer_metadata.layout.component_order
                ):
                    stream_backend_kwargs = (
                        StreamComponentMessageExtraAuthority.from_context(
                            viewer_surface,
                            context=context,
                            source_metadata_items=stream_batch.source_metadata_items,
                        ).viewer_backend_kwargs(
                            producer=stream_batch.producer,
                            source_metadata=stream_batch.viewer_source_metadata(
                                producer_metadata.layout.component_order,
                            ),
                        )
                    )
                    stream_backend_kwargs = stream_backend_kwargs.with_item_fields(
                        stream_batch.item_fields(
                            stream_backend_kwargs.stream_request.display_semantics.component_order
                        )
                    )
                    context.filemanager.save_batch(
                        stream_batch.data_list,
                        stream_batch.paths,
                        config_instance.viewer_family.backend.value,
                        **stream_backend_kwargs.to_kwargs(),
                    )
