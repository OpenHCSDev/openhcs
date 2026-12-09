"""Portable neurite demo source builder for installed MCP smoke runs."""

from __future__ import annotations

import copy
from collections.abc import Sequence
from dataclasses import replace
from pathlib import Path

from arraypipe.axes.axis_declarations import Axis
from zmqruntime.config import TransportMode

from openhcs.agent.dto.plate import PlateFileQueryRecordSummary, PlateFileQueryResult
from openhcs.application.zmq_config import OPENHCS_ZMQ_CONFIG
from openhcs.domains.microscopy.plate.plate_file_inventory import PlateFileKind
from openhcs.runtime.viewer.viewer_streaming_configs import LazyNapariStreamingConfig
from openhcs.core.io.pipeline_document import PipelineDocumentCodec
from openhcs.core.steps.function_step import FunctionStep
from openhcs.domains.microscopy.axes import Microscopy
from openhcs.mcp.installed_demo_steps import InstalledDemoFailure
from openhcs.processing.presets.pipelines.loose_operaphenix_neurite_outgrowth import (
    LooseOperaPhenixNeuriteInputs,
    SemanticImageSource,
    build_loose_operaphenix_neurite_pipeline,
)
from openhcs.runtime.viewer.viewer_control_protocol import ViewerRuntimeEndpoint


def _source_records(
    query: PlateFileQueryResult,
) -> tuple[PlateFileQueryRecordSummary, ...]:
    image_records = tuple(
        record for record in query.records if record.kind is PlateFileKind.IMAGE
    )
    if len(image_records) != 2:
        raise InstalledDemoFailure(
            "Portable neurite input requires exactly two generated image records; "
            f"received {len(image_records)}."
        )
    return image_records


def _record_component(
    record: PlateFileQueryRecordSummary, component: type[Axis]
) -> str:
    # A record's metadata is a dynamic JSON object keyed by axis name.
    value = record.metadata.get(component.name)
    if value is None:
        raise InstalledDemoFailure(
            f"Generated image record is missing {component.name!r} metadata."
        )
    return str(value)


def _record_filename(record: PlateFileQueryRecordSummary) -> str:
    if not record.source_path:
        raise InstalledDemoFailure("Generated image record has no source path.")
    return Path(record.source_path).name


def _neurite_inputs(
    *,
    plate_path: Path,
    output_root: Path,
    viewer_port: int,
    records: Sequence[PlateFileQueryRecordSummary],
) -> LooseOperaPhenixNeuriteInputs:
    ordered = sorted(
        records,
        key=lambda record: int(_record_component(record, Microscopy.Channel)),
    )
    first, second = ordered
    shared_components = (
        Microscopy.Well,
        Microscopy.Site,
        Microscopy.ZIndex,
        Microscopy.Timepoint,
    )
    for component in shared_components:
        values = {_record_component(record, component) for record in ordered}
        if len(values) != 1:
            raise InstalledDemoFailure(
                "Generated image records disagree on "
                f"{component.name}: {sorted(values)}"
            )
    return LooseOperaPhenixNeuriteInputs(
        plate_path=plate_path,
        output_root=output_root,
        well=_record_component(first, Microscopy.Well),
        site=_record_component(first, Microscopy.Site),
        z_index=_record_component(first, Microscopy.ZIndex),
        timepoint=_record_component(first, Microscopy.Timepoint),
        viewer_port=viewer_port,
        hoechst=SemanticImageSource(
            alias="Hoechst",
            filename=_record_filename(first),
            channel=_record_component(first, Microscopy.Channel),
        ),
        map2=None,
        smi312=SemanticImageSource(
            alias="SMI312",
            filename=_record_filename(second),
            channel=_record_component(second, Microscopy.Channel),
        ),
    )


def _configure_viewer(
    steps: Sequence[FunctionStep],
    *,
    enabled: bool,
    viewer_port: int,
) -> list[FunctionStep]:
    configured_steps: list[FunctionStep] = []
    for step in steps:
        configured_step = copy.copy(step)
        streaming_config = step.napari_streaming_config or LazyNapariStreamingConfig()
        configured_step.napari_streaming_config = replace(
            streaming_config,
            enabled=enabled,
            persistent=enabled,
            host="127.0.0.1",
            port=viewer_port,
            transport_mode=TransportMode.TCP,
        )
        configured_steps.append(configured_step)
    return configured_steps


def build_portable_neurite_source(
    *,
    plate_path: Path,
    output_root: Path,
    viewer_port: int,
    source_records: Sequence[PlateFileQueryRecordSummary],
    viewer: bool,
) -> tuple[str, ViewerRuntimeEndpoint]:
    """Render the authoritative neurite preset for exact generated inputs."""

    inputs = _neurite_inputs(
        plate_path=plate_path,
        output_root=output_root,
        viewer_port=viewer_port,
        records=source_records,
    )
    pipeline_config, pipeline_steps = build_loose_operaphenix_neurite_pipeline(inputs)
    configured_steps = _configure_viewer(
        pipeline_steps,
        enabled=viewer,
        viewer_port=viewer_port,
    )
    document = PipelineDocumentCodec.from_values(
        pipeline_config=pipeline_config,
        pipeline_steps=configured_steps,
    )
    endpoint_config = configured_steps[0].napari_streaming_config
    endpoint = ViewerRuntimeEndpoint(
        endpoint_config.viewer_runtime_config().transport_endpoint,
        OPENHCS_ZMQ_CONFIG,
    )
    return PipelineDocumentCodec.render(document), endpoint
