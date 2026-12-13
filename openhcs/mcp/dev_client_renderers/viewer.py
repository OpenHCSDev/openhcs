"""Viewer, runtime-server, and snapshot renderers for the MCP dev client."""

from __future__ import annotations


import json
from collections.abc import Mapping
from pathlib import Path

from arraypipe.agent.dto.viewer import (
    ViewerWindowLayerIsolationResult,
    ViewerWindowLayerVisibilityRecord,
    ViewerWindowNavigationResult,
    ViewerWindowPayloadResult,
    ViewerWindowSnapshotResult,
)
from arraypipe.agent.dto.viewer_sample_roi_dto import ViewerWindowImageSampleResult
from arraypipe.mcp.dev_client_render_options import ViewerImageSampleRenderOptions
from arraypipe.mcp.dev_client_renderers.runtime_debug import SnapshotResourceRenderer
from arraypipe.mcp.dev_client_rendering import McpDevOutputRenderer
from python_introspect import to_jsonable



class ViewerResultRenderer(McpDevOutputRenderer):
    """Presentation vocabulary shared by viewer result renderers."""

    @classmethod
    def viewer_text(cls, viewer) -> str:
        if viewer is None:
            return "type=<none> title=<none>"
        return f"type={cls.text(viewer.viewer_type)} title={cls.quoted(viewer.title)}"

    @classmethod
    def mapping_text(cls, value: Mapping | None) -> str:
        """``key=value`` pairs sorted by key; sequence values joined by commas."""
        if not value:
            return "<none>"
        parts: list[str] = []
        for key, item in sorted(value.items(), key=lambda entry: str(entry[0])):
            item_text = (
                ",".join(cls.text(part) for part in item)
                if isinstance(item, list | tuple)
                else cls.text(item)
            )
            parts.append(f"{key}={item_text}")
        return ", ".join(parts)

    @classmethod
    def axis_text(cls, value) -> str:
        """Axis selectors are either positional indices or named indices."""
        if value is None:
            return "<none>"
        if isinstance(value, Mapping):
            return cls.mapping_text(value)
        return cls.sequence_text(value)

    @classmethod
    def path_text(cls, value: str | None) -> str:
        """Do not imply that a streamed (virtual) payload path exists on disk."""
        text = cls.text(value)
        if not value:
            return text
        path = Path(value)
        if not path.is_absolute() or path.exists():
            return text
        return f"{text} (streamed/non-materialized)"

    @classmethod
    def position_line(cls, payload) -> str:
        return (
            "Position: "
            f"axes={cls.sequence_text(payload.axis_labels)} "
            f"current_step={cls.json_text(payload.current_step)} "
            f"active_route={cls.text(payload.active_dimension_label_route)}"
        )

    @classmethod
    def visibility_lines(
        cls, label: str, layers: tuple[ViewerWindowLayerVisibilityRecord, ...]
    ) -> list[str]:
        if not layers:
            return []
        return [
            f"{label}:",
            *(
                f"- {layer.route_key}: visible={layer.visible} "
                f"selected={layer.selected} title={cls.quoted(layer.title)}"
                for layer in layers
            ),
        ]


class ViewerPayloadRenderer(ViewerResultRenderer):
    """Compact renderer for viewer payload inspection records."""

    output_contract = ViewerWindowPayloadResult
    unavailable_summary = "Viewer payloads: failed"

    @classmethod
    def render_payload(cls, payload: ViewerWindowPayloadResult, options) -> str:
        lines = [
            f"Viewer payloads: observed={payload.observed} layers={payload.layer_count}"
        ]
        if payload.layers:
            lines.append("Layers:")
            for layer in payload.layers:
                payloads = layer.payloads
                lines.append(
                    "- "
                    f"{layer.route_key}: "
                    f"title={cls.quoted(layer.title)} "
                    f"mounted={layer.mounted} items={layer.item_count} "
                    f"axes={cls.sequence_text(layer.axis_labels)} "
                    f"stack={cls.sequence_text(layer.stack_axes)} "
                    f"payloads={len(payloads)} "
                    f"pending={layer.pending_update}"
                )
                lines.extend(cls._payload_line(record) for record in payloads[:5])
                if len(payloads) > 5:
                    lines.append(f"  ...<truncated {len(payloads) - 5} payloads>")
        return "\n".join(lines)

    @classmethod
    def _payload_line(cls, payload) -> str:
        summary = payload.summary
        array_summary = payload.array_value_summary
        return (
            "  payload "
            f"type={payload.data_type} "
            f"axis={cls.axis_text(payload.axis_indices)} "
            f"aggregate_axis={cls.axis_text(payload.aggregate_axis_indices)} "
            f"components={cls.mapping_text(payload.components)} "
            f"shape={cls.json_text(summary.optional(summary.shape))} "
            f"dtype={cls.text(summary.optional(summary.dtype))} "
            f"nonzero={cls.text(summary.known_nonzero_count)} "
            f"shape_members={cls.text(summary.optional(summary.shape_payload_count))} "
            f"returned_shapes={len(payload.shape_payloads)} semantic_rois=use-viewer-rois "
            f"array=included={cls.text(array_summary.optional(array_summary.included))} "
            f"sample_shape={cls.json_text(array_summary.optional(array_summary.shape))} "
            f"reason={cls.text(array_summary.optional(array_summary.omitted_reason))} "
            f"path={cls.path_text(payload.path)}"
        )


class ViewerImageSampleRenderer(ViewerResultRenderer):
    """Compact renderer for viewer image samples."""

    output_contract = ViewerWindowImageSampleResult
    render_options_type = ViewerImageSampleRenderOptions
    unavailable_summary = "Viewer image sample: failed"

    @classmethod
    def render_payload(
        cls,
        payload: ViewerWindowImageSampleResult,
        options: ViewerImageSampleRenderOptions,
    ) -> str:
        lines = [
            (
                "Viewer image sample: "
                f"observed={payload.observed} "
                f"route={cls.text(payload.route_key)} "
                f"axis={cls.axis_text(payload.axis_indices)} "
                f"slices={cls.json_text(payload.array_slices)}"
            ),
            (
                "Records: "
                f"matched={payload.record_count} returned={payload.returned_record_count} "
                f"truncated={payload.records_truncated_count} image={payload.raw_image_record_count} "
                f"total_payloads={payload.total_payload_record_count} "
                f"sample_supported={payload.sample_protocol_supported} "
                f"included={payload.sample_included_count} omitted={payload.sample_omitted_count}"
            ),
        ]
        if payload.candidate_image_route_keys:
            lines.append(
                f"Image routes: {cls.sequence_text(payload.candidate_image_route_keys)}"
            )
        if payload.records:
            lines.append("Image records:")
            lines.extend(
                cls._record_lines(
                    payload.records,
                    include_array_values_requested=options.include_array_values_requested,
                )
            )
        return "\n".join(lines)

    @classmethod
    def _record_lines(
        cls,
        records,
        *,
        include_array_values_requested: bool | None,
    ) -> list[str]:
        lines: list[str] = []
        for record in records:
            array_summary = record.array_value_summary
            summary = record.summary
            omission = array_summary.presentation_omission(
                include_requested=include_array_values_requested,
            )
            reason_text = omission.reason_text
            max_elements_text = "".join(
                cls.optional_lines(
                    array_summary.optional(array_summary.max_array_elements),
                    lambda value: (f" max_elements={value}",),
                )
            )
            rerun_hint = omission.rerun_hint(array_summary)
            lines.append(
                "- "
                f"{record.payload_route_key}: layer={record.layer_route_key} "
                f"axis={cls.axis_text(record.axis_indices)} "
                f"path={cls.path_text(record.path)} "
                f"shape={cls.json_text(summary.optional(summary.shape))} "
                f"dtype={cls.text(summary.optional(summary.dtype))} "
                f"min={cls.text(summary.optional(summary.min))} "
                f"max={cls.text(summary.optional(summary.max))} "
                f"nonzero={cls.text(summary.known_nonzero_count)} "
                f"included={cls.text(array_summary.optional(array_summary.included))} "
                f"sample_shape={cls.json_text(array_summary.optional(array_summary.shape))}"
                f"{reason_text}"
                f"{max_elements_text}"
                f"{rerun_hint}"
            )
            if (
                array_summary.sample_included
                and cls.json_value_count(record.array_values) <= 64
            ):
                lines.append(
                    f"  sample values: {json.dumps(to_jsonable(record.array_values))}"
                )
        return lines


class ViewerNavigationRenderer(ViewerResultRenderer):
    """Compact renderer for viewer navigation results."""

    output_contract = ViewerWindowNavigationResult
    unavailable_summary = "Viewer navigation: failed"

    @classmethod
    def render_payload(cls, payload: ViewerWindowNavigationResult, options) -> str:
        return "\n".join(
            (
                "Viewer navigation: "
                f"observed={payload.observed} "
                f"route={cls.text(payload.route_key)} "
                f"visible={cls.text(payload.visible)} "
                f"selected={cls.text(payload.selected)}",
                cls.position_line(payload),
                *cls.visibility_lines("Available layers", payload.available_layers),
            )
        )


class ViewerLayerIsolationRenderer(ViewerResultRenderer):
    """Compact renderer for viewer layer isolation results."""

    output_contract = ViewerWindowLayerIsolationResult
    unavailable_summary = "Viewer isolation: failed"

    @classmethod
    def render_payload(
        cls, payload: ViewerWindowLayerIsolationResult, options
    ) -> str:
        lines = [
            (
                "Viewer isolation: "
                f"observed={payload.observed} "
                f"applied={payload.applied} "
                f"selected={cls.text(payload.selected_route_key)} "
                f"changed={payload.changed_route_count} "
                f"layers={payload.layer_count}"
            ),
            cls.position_line(payload),
            f"Visible: {cls.sequence_text(payload.visible_route_keys)}",
            f"Hidden: {cls.sequence_text(payload.hidden_route_keys)}",
        ]
        if payload.missing_route_keys:
            lines.append(
                f"Missing routes: {cls.sequence_text(payload.missing_route_keys)}"
            )
        lines.extend(cls.visibility_lines("Available layers", payload.available_layers))
        lines.extend(cls.visibility_lines("Visible layers", payload.visible_layers))
        return "\n".join(lines)


class ViewerSnapshotRenderer(SnapshotResourceRenderer, ViewerResultRenderer):
    """Compact renderer for viewer snapshot resources."""

    output_contract = ViewerWindowSnapshotResult
    unavailable_summary = "Viewer snapshot: unavailable"

    @classmethod
    def render_payload(cls, payload: ViewerWindowSnapshotResult, options) -> str:
        return "\n".join(
            (
                "Viewer snapshot: "
                f"captured={payload.captured} "
                f"{cls.viewer_text(payload.viewer)} "
                f"scope={cls.text(payload.capture_scope)}",
                *cls.resource_lines(payload),
            )
        )
