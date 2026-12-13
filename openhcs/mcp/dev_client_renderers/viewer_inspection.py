from __future__ import annotations

from arraypipe.agent.dto.viewer import ViewerWindowProbeResult, ViewerWindowStateResult
from arraypipe.agent.dto.viewer_sample_roi_dto import ViewerWindowRoiSummaryResult
from arraypipe.agent.dto.viewer_validation_dto import ViewerWindowValidationSummaryResult
from arraypipe.mcp.dev_client_render_options import McpDevOutputRenderOptions
from objectstate import ScopeKey

from openhcs.mcp.dev_client_renderers.viewer import ViewerResultRenderer


class ViewerValidationRenderer(ViewerResultRenderer):
    """Compact renderer for viewer validation summaries."""

    output_contract = ViewerWindowValidationSummaryResult
    unavailable_summary = "Viewer validation: failed"

    @classmethod
    def render_payload(
        cls,
        payload: ViewerWindowValidationSummaryResult,
        options: McpDevOutputRenderOptions,
    ) -> str:
        policy = payload.validation_policy
        connection = payload.connection
        lines = [
            (
                "Viewer validation: "
                f"valid={payload.valid} observed={payload.observed} "
                f"layers={payload.layer_count} mounted={payload.mounted_layer_count} "
                f"pending={payload.pending_update_count}"
            ),
            (
                "Payloads: "
                f"total={payload.payload_count} nonzero={payload.nonzero_payload_count} "
                f"zero={payload.zero_payload_count} "
                f"missing={payload.missing_payload_coordinate_count} "
                f"duplicates={payload.duplicate_payload_coordinate_count}"
            ),
            (
                "Policy: "
                f"expected_layers={cls.text(policy.expected_layer_count)} "
                f"required_axes={cls.sequence_text(policy.required_axis_labels)} "
                "required_components="
                f"{cls.sequence_text(policy.required_component_labels)} "
                f"require_nonzero={policy.require_nonzero_payloads}"
            ),
            (
                "Connection: "
                f"{connection.host}:{connection.port} "
                f"transport={cls.text(connection.transport_mode)}"
            ),
        ]
        if payload.layer_summaries:
            lines.append("Layers:")
            lines.extend(
                "- "
                f"{layer.route_key}: valid={layer.valid} mounted={layer.mounted} "
                f"items={layer.item_count} axes={cls.sequence_text(layer.axis_labels)} "
                f"stack={cls.sequence_text(layer.stack_axes)} "
                f"payloads={layer.payload_count} nonzero={layer.nonzero_payload_count} "
                f"gaps={layer.coordinate_gap_count} "
                f"missing_axes={cls.sequence_text(layer.missing_required_axis_labels)} "
                f"components={cls.sequence_text(layer.component_labels)} "
                "missing_components="
                f"{cls.sequence_text(layer.missing_required_component_labels)} "
                "axis_as_components="
                f"{cls.sequence_text(layer.axis_labels_present_as_components)} "
                f"title={cls.quoted(layer.title)}"
                for layer in payload.layer_summaries
            )
        return "\n".join(lines)


class ViewerStateRenderer(ViewerResultRenderer):
    """Compact renderer for viewer state and layer component metadata."""

    output_contract = ViewerWindowStateResult
    unavailable_summary = "Viewer state: failed"

    @classmethod
    def render_payload(
        cls, payload: ViewerWindowStateResult, options: McpDevOutputRenderOptions
    ) -> str:
        lines = [
            f"Viewer state: observed={payload.observed} {cls.viewer_text(payload.viewer)}",
            (
                "Window: "
                f"layers={payload.layer_count} ndim={payload.viewer_ndim} "
                f"axes={cls.sequence_text(payload.axis_labels)} "
                f"current_step={cls.json_text(payload.current_step)} "
                f"active_route={cls.text(payload.active_dimension_label_route)}"
            ),
            (
                "Components: "
                f"groups={payload.component_group_count} items={payload.component_item_count}"
            ),
        ]
        lines.extend(cls.optional_lines(payload.native_viewport, cls._viewport_lines))
        lines.extend(cls.optional_lines(payload.native_dimensions, cls._dimension_lines))
        if payload.layers:
            lines.append("Layers:")
            lines.extend(cls._layer_lines(payload.layers))
        return "\n".join(lines)

    @classmethod
    def _viewport_lines(cls, viewport) -> tuple[str, ...]:
        return (
            "Native viewport: "
            f"center={cls.json_text(viewport.center)} zoom={viewport.zoom}",
        )

    @classmethod
    def _dimension_lines(cls, dimensions) -> tuple[str, ...]:
        return (
            "Native dimensions: "
            f"displayed_axes={cls.sequence_text(dimensions.displayed_axes)} "
            f"ndisplay={dimensions.ndisplay} order={cls.json_text(dimensions.order)} "
            f"point={cls.json_text(dimensions.point)} "
            f"camera_angles={cls.json_text(dimensions.camera_angles)}",
            *cls.optional_lines(
                dimensions.canvas_size,
                lambda size: (f"Native canvas: width={size[0]} height={size[1]}",),
            ),
        )

    @classmethod
    def _layer_lines(cls, layers) -> list[str]:
        lines: list[str] = []
        for layer in layers:
            lines.append(
                "- "
                f"{layer.route_key}: "
                f"title={cls.quoted(layer.title)} "
                f"visible={layer.visible} selected={layer.selected} items={layer.item_count} "
                f"types={cls.sequence_text(layer.data_types)} "
                f"axes={cls.sequence_text(layer.axis_labels)} "
                f"stack={cls.sequence_text(layer.stack_axes)} "
                f"shape={cls.json_text(layer.data_shape)}"
            )
            lines.append(
                f"  components: {cls._component_values_text(layer.component_values)}"
            )
            lines.extend(
                cls.optional_lines(
                    layer.native_intensity,
                    lambda intensity: (
                        "  native intensity: "
                        f"contrast_limits={cls.json_text(intensity.contrast_limits)} "
                        f"gamma={intensity.gamma}",
                    ),
                )
            )
            if layer.native_transform.scale:
                lines.append(
                    "  native transform: "
                    f"scale={cls.json_text(layer.native_transform.scale)} "
                    f"translate={cls.json_text(layer.native_transform.translate)}"
                )
            if layer.axis_component_values:
                lines.append(
                    f"  axis values: {cls.mapping_text(layer.axis_component_values)}"
                )
            if layer.routed_component_values:
                lines.append(
                    f"  routed values: {cls.mapping_text(layer.routed_component_values)}"
                )
            if layer.payload_summaries:
                lines.append(
                    "  payload summaries: "
                    f"{layer.payload_summary_count} "
                    f"truncated={layer.payload_summaries_truncated}"
                )
                lines.extend(
                    f"  payload summary: {cls.json_text(summary)}"
                    for summary in layer.payload_summaries[:3]
                )
        return lines

    @classmethod
    def _component_values_text(cls, values) -> str:
        """Merge the distinct values seen for each component across a layer."""
        merged: dict[str, list[str]] = {}
        for item in values:
            for key, component_value in item.items():
                seen = merged.setdefault(str(key), [])
                text = cls.text(component_value)
                if text not in seen:
                    seen.append(text)
        if not merged:
            return "<none>"
        return ", ".join(
            f"{key}={','.join(seen)}" for key, seen in sorted(merged.items())
        )


class ViewerRoiSummaryRenderer(ViewerResultRenderer):
    """Compact renderer for viewer ROI summaries."""

    output_contract = ViewerWindowRoiSummaryResult
    unavailable_summary = "Viewer ROIs: failed"

    @classmethod
    def render_payload(cls, payload: ViewerWindowRoiSummaryResult, options) -> str:
        lines = [
            (
                "Viewer ROIs: "
                f"observed={payload.observed} "
                f"route={cls.text(payload.route_key)} "
                f"axis={cls.axis_text(payload.axis_indices)} "
                f"layers={payload.layer_count} records={payload.payload_record_count} "
                f"payloads={payload.roi_payload_count}"
            ),
            (
                "ROIs: "
                f"total={payload.total_roi_count} returned={payload.returned_roi_count} "
                f"exact={payload.roi_count_exact} members={payload.total_roi_member_count}/"
                f"{payload.returned_roi_member_count} truncated={payload.roi_payloads_truncated}"
            ),
        ]
        if payload.payload_type_counts:
            lines.append(f"Payload types: {cls.mapping_text(payload.payload_type_counts)}")
        if payload.payloads:
            lines.append("Payloads:")
            lines.extend(cls._payload_lines(payload.payloads))
        else:
            lines.extend(cls._no_roi_guidance(payload))
        return "\n".join(lines)

    @classmethod
    def _no_roi_guidance(cls, payload: ViewerWindowRoiSummaryResult) -> list[str]:
        if payload.errors or payload.total_roi_count != 0:
            return []
        route_key = payload.route_key
        lines = [
            (
                "Interpretation: no ROI/shapes payloads were found for the "
                "requested viewer" + (" route." if route_key else ".")
            ),
            "Next:",
            "- Run `viewer-state <port>` to list layer route keys, layer types, and visible image layers.",
        ]
        if route_key:
            lines.append(
                "- Check that the selected route is a shapes/ROI layer, or stream ROI artifacts to the viewer."
            )
        else:
            lines.append(
                "- If `viewer-state` shows a shapes layer, rerun `viewer-rois <port> <route_key>` for that route."
            )
        if payload.payload_type_counts:
            lines.append(
                "- If payload types are image-only, this pipeline/viewer state has no streamed ROI layer."
            )
        lines.append(
            "- To validate output artifacts, query selected output files and stream ROI files if they exist."
        )
        return lines

    @classmethod
    def _payload_lines(cls, roi_payloads) -> list[str]:
        lines: list[str] = []
        for roi_payload in roi_payloads:
            lines.append(
                "- "
                f"title={cls.quoted(cls.text(roi_payload.layer_title))} "
                f"layer_route={roi_payload.layer_route_key} "
                f"payload_route={cls._route_summary(roi_payload.payload_route_key)} "
                f"axis={cls.axis_text(roi_payload.axis_indices)} "
                f"components={cls.mapping_text(roi_payload.components)} "
                f"roi_count={roi_payload.roi_count} returned={roi_payload.returned_roi_count} "
                f"exact={roi_payload.roi_count_exact} members={roi_payload.roi_member_count}/"
                f"{roi_payload.returned_roi_member_count} duplicate_members={roi_payload.roi_duplicate_member_count} "
                f"truncated={roi_payload.roi_payloads_truncated} "
                f"area={cls._stats_text(roi_payload.area)} perimeter={cls._stats_text(roi_payload.perimeter)} "
                f"bounds={cls.json_text(roi_payload.bounds_yx)} "
                f"coords={cls.text(roi_payload.coordinate_count)} "
                f"source_origin={cls.json_text(roi_payload.spatial_origin_yx)} "
                f"source_shape={cls.json_text(roi_payload.source_spatial_shape_yx)} "
                f"out_of_bounds={cls.text(roi_payload.out_of_source_bounds_count)}"
            )
            lines.extend(
                "  example "
                f"label={cls.text(example.label)} "
                f"area={cls.text(example.area)} "
                f"centroid={cls.json_text(example.centroid_yx)} "
                f"bbox={cls.json_text(example.bbox_yxyx)}"
                for example in roi_payload.example_rois[:2]
            )
        return lines

    @classmethod
    def _route_summary(cls, value: str | None) -> str:
        text = cls.text(value)
        if len(text) <= 80:
            return text
        route = ScopeKey(text)
        if route.depth > 1:
            return f"...{ScopeKey.SEPARATOR}{route.last}"
        return f"{text[:32]}...{text[-32:]}"

    @classmethod
    def _stats_text(cls, value) -> str:
        if value is None:
            return "<none>"
        return f"min={value.min},median={value.median},mean={value.mean},max={value.max}"


class ViewerProbeRenderer(ViewerResultRenderer):
    """Compact renderer for cheap viewer reachability probes."""

    output_contract = ViewerWindowProbeResult
    unavailable_summary = "Viewer probe: unavailable"

    @classmethod
    def render_payload(
        cls, payload: ViewerWindowProbeResult, options: McpDevOutputRenderOptions
    ) -> str:
        return "\n".join(
            (
                "Viewer probe: "
                f"reachable={payload.reachable} observed={payload.observed} "
                f"{cls.viewer_text(payload.viewer)}",
                "Window: "
                f"port={payload.connection.port} layers={payload.layer_count} "
                f"component_groups={payload.component_group_count} "
                f"component_items={payload.component_item_count}",
            )
        )
