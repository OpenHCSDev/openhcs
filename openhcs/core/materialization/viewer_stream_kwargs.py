"""Viewer stream backend kwarg projection for materialization."""

from __future__ import annotations

from collections.abc import Mapping, Sequence
from dataclasses import dataclass, replace
from pathlib import Path

from polystore.streaming.viewer_transport import (
    PathMappedViewerStreamSourceMetadata,
    ViewerDisplayConfigABC,
    ViewerStreamBackendKwargs,
)
from zmqruntime.viewer_protocol import ViewerWireValue

from openhcs.core.materialization.outputs import (
    BackendCallKwargs,
    MaterializationValue,
    Output,
)
from openhcs.core.steps.function_output_identity import FunctionOutputIdentity
from openhcs.core.steps.stream_component_semantics import (
    StreamImagePayloadMetadataProjector,
    StreamViewerComponentMetadataProjector,
)


@dataclass(frozen=True)
class ViewerStreamBackendCallKwargs(BackendCallKwargs):
    """Viewer stream kwargs with per-output component metadata applied in-band."""

    backend_kwargs_kind = "viewer_stream"
    values: ViewerStreamBackendKwargs

    def to_filemanager_kwargs(
        self,
        output: Output,
    ) -> dict:
        projected_outputs = self.projected_outputs((output,))
        if len(projected_outputs) != 1 or projected_outputs[0] is not output:
            raise ValueError("Projected viewer materialization requires batch saving.")
        output_fields = self._output_fields(projected_outputs[0])
        if output_fields is None:
            return self.values.to_kwargs()
        component_metadata, item_fields, display_config = output_fields
        return self._stream_kwargs(display_config, item_fields).with_single_item_source(
            component_metadata,
            item_fields,
        ).to_kwargs()

    def _stream_kwargs(
        self,
        display_config: ViewerDisplayConfigABC,
        item_fields: Mapping[str, ViewerWireValue],
    ) -> ViewerStreamBackendKwargs:
        """Apply one source-owned display scope to the original typed request."""
        request = self.values.with_item_fields(item_fields).stream_request
        return ViewerStreamBackendKwargs(replace(request, display_config=display_config))

    def filemanager_batches(
        self,
        outputs: Sequence[Output],
    ) -> tuple[tuple[tuple[Output, ...], dict], ...]:
        grouped: list[
            tuple[
                dict[str, ViewerWireValue],
                ViewerDisplayConfigABC,
                list[Output],
                list[dict[str, MaterializationValue]],
            ]
        ] = []
        unprojected_outputs: list[Output] = []
        for output in self.projected_outputs(outputs):
            output_fields = self._output_fields(output)
            if output_fields is None:
                unprojected_outputs.append(output)
                continue
            component_metadata, item_fields, display_config = output_fields
            group = next(
                (candidate for candidate in grouped
                 if candidate[0] == item_fields and candidate[1] == display_config),
                None,
            )
            if group is None:
                group = (item_fields, display_config, [], [])
                grouped.append(group)
            group[2].append(output)
            group[3].append(component_metadata)

        batches: list[tuple[tuple[Output, ...], dict]] = []
        if unprojected_outputs:
            batches.append((tuple(unprojected_outputs), self.values.to_kwargs()))
        for item_fields, display_config, batch_outputs, component_metadata in grouped:
            metadata_by_path = dict(
                zip(
                    (output.path for output in batch_outputs),
                    component_metadata,
                    strict=True,
                )
            )
            if len(metadata_by_path) != len(batch_outputs):
                raise ValueError(
                    "Viewer materialization batch requires unique output paths."
                )
            stream_request = self._stream_kwargs(display_config, item_fields).stream_request
            stream_request = replace(
                stream_request,
                source=replace(
                    stream_request.source,
                    metadata=PathMappedViewerStreamSourceMetadata(
                        metadata_by_path=metadata_by_path
                    ),
                ),
            )
            batches.append(
                (
                    tuple(batch_outputs),
                    ViewerStreamBackendKwargs(stream_request).to_kwargs(),
                )
            )
        return tuple(batches)

    def projected_outputs(self, outputs: Sequence[Output]) -> tuple[Output, ...]:
        """Derive stream items without changing persisted aggregate outputs."""
        result: list[Output] = []
        display_semantics = self.values.stream_request.display_semantics
        parser = self.values.stream_request.source.identity.microscope_handler.parser
        for output in outputs:
            def _project_image_output(metadata, _output=output) -> list[Output]:
                items = StreamImagePayloadMetadataProjector.payload_items_for_display(
                    _output.content,
                    metadata=metadata,
                    plane_components=_output.variable_components,
                    component_modes=display_semantics.component_modes,
                    source_description=_output.path,
                )
                if len(items) == 1 and items[0].value is _output.content:
                    return [_output]
                output_path = Path(_output.path)
                projected: list[Output] = []
                for item in items:
                    identity = FunctionOutputIdentity.from_metadata(
                        parser,
                        item.metadata,
                        fallback_identity_path=_output.path,
                    )
                    if identity is None:
                        raise ValueError("Projected viewer output requires a filename identity.")
                    identity = replace(identity, extension=output_path.suffix)
                    filename = identity.with_filename_qualifier(output_path.stem).filename(parser)
                    projected.append(
                        replace(
                            _output,
                            path=str(output_path.parent / filename),
                            content=item.data,
                            metadata=item.metadata,
                        )
                    )
                return projected

            result.extend(
                output.with_image_metadata_or(
                    on_metadata=_project_image_output,
                    on_plain=lambda _output=output: [_output],
                )
            )
        return tuple(result)

    def _output_fields(
        self,
        output: Output,
    ) -> tuple[
        dict[str, MaterializationValue],
        dict[str, ViewerWireValue],
        ViewerDisplayConfigABC,
    ] | None:
        source_identity = output.viewer_source_identity
        if source_identity is not None:
            source_identity = source_identity.with_parsed_path_components(
                self.values.stream_request.source.identity.microscope_handler.parser
            )
        component_metadata = (
            source_identity.component_metadata if source_identity is not None else None
        )
        if component_metadata is None:
            output.validate_viewer_stream_component_metadata(component_metadata)
            return None
        item_fields = output.viewer_item_fields()
        display_config = output.viewer_display_config(
            self.values.stream_request.display_config
        )
        projected_metadata = StreamViewerComponentMetadataProjector.for_item_fields(
            display_config.COMPONENT_ORDER,
            item_fields,
        ).project_required(index=0, metadata=component_metadata)
        return projected_metadata, item_fields, display_config
