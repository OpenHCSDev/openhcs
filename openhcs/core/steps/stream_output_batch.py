from __future__ import annotations

import logging
from collections.abc import Sequence
from dataclasses import dataclass, field
from pathlib import Path

import numpy as np
from polystore.streaming.identity import StreamProducerIdentity
from polystore.streaming.viewer_transport import (
    ViewerStreamProducer,
    ViewerStreamSourceMetadata,
)

from openhcs.constants.constants import Backend
from openhcs.core.axes.axis_filter import step_axis_allows_config
from openhcs.core.execution.compiled_step_plan import CompiledStepPlan
from openhcs.core.payload.runtime_array_values import RuntimeArrayData
from openhcs.core.payload.runtime_projection_source_identity import (
    RequiredSourceComponentMetadata,
    RuntimeProjectionSourceIdentityRequest,
)
from openhcs.core.payload.runtime_slice_projection import RuntimeProjectedPayloadItem
from openhcs.core.source.source_image_identity import SourceImageIdentity
from openhcs.core.steps.function_output_identity import FunctionOutputIdentity
from openhcs.core.steps.function_output_manifest import step_output_manifest
from openhcs.core.steps.stream_component_semantics import StreamComponentMessageExtraAuthority
from openhcs.core.steps.stream_image_metadata_projector import StreamImagePayloadMetadataProjector
from openhcs.core.steps.stream_payload_metadata_projector import (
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
