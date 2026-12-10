"""Viewer window capability declarations for the OpenHCS agent surface."""

from __future__ import annotations

from abc import abstractmethod
from argparse import ArgumentParser, Namespace
from collections.abc import Mapping
from inspect import Parameter
from inspect import signature as inspect_signature
from typing import get_type_hints

from arraypipe.agent.capability_declarations import (
    AgentCapabilityDeclaration,
    AgentServiceInvocation,
    CapabilityMcpBinder,
)
from arraypipe.agent.capability_exposition import (
    AgentCapabilityExposition,
    CapabilityRole,
    CapabilityTargetContext,
    CapabilityVisibility,
    CapabilityWorkflowGroup,
    CapabilityWorkflowStage,
)
from arraypipe.agent.capability_transport import (
    CapabilityCliProjection,
    ToolName,
    _keyword_parameter,
    require_agent_type_contract,
)
from python_introspect import JsonValue
from zmqruntime.client import EndpointShutdownResult

from openhcs.agent.dto.viewer import (
    ViewerWindowCloseRequest,
    ViewerWindowImageColorRequest,
    ViewerWindowImageColorResult,
    ViewerWindowImageIntensityRequest,
    ViewerWindowImageIntensityResult,
    ViewerWindowIntensityWindowRequest,
    ViewerWindowIntensityWindowResult,
    ViewerWindowLayerIsolationRequest,
    ViewerWindowLayerIsolationResult,
    ViewerWindowLayerRetirementRequest,
    ViewerWindowLayerRetirementResult,
    ViewerWindowNativePresentationRequest,
    ViewerWindowNativePresentationResult,
    ViewerWindowNavigationRequest,
    ViewerWindowNavigationResult,
    ViewerWindowPayloadRequest,
    ViewerWindowPayloadResult,
    ViewerWindowPolylineMeasurementRequest,
    ViewerWindowPolylineMeasurementResult,
    ViewerWindowProbeResult,
    ViewerWindowRegionMeasurementRequest,
    ViewerWindowRegionMeasurementResult,
    ViewerWindowSnapshotRequest,
    ViewerWindowSnapshotResult,
    ViewerWindowStateRequest,
    ViewerWindowStateResult,
    ViewerWindowViewportRequest,
    ViewerWindowViewportResult,
)
from openhcs.agent.dto.viewer_sample_roi_dto import (
    ViewerWindowImageSampleRequest,
    ViewerWindowImageSampleResult,
    ViewerWindowRoiSummaryRequest,
    ViewerWindowRoiSummaryResult,
)
from openhcs.agent.dto.viewer_validation_dto import (
    ViewerWindowValidationRequest,
    ViewerWindowValidationSummaryResult,
)
from openhcs.agent.dto.viewer_window_control_request import ViewerWindowControlRequest
from openhcs.runtime.viewer.viewer_navigation_controls import (
    ViewerNavigationControlOptions,
)


class ViewerCapabilityMcpBinder(CapabilityMcpBinder):
    """An MCP binder that resolves viewer window connections."""

    @staticmethod
    @abstractmethod
    def viewer_connection_parameters() -> tuple[Parameter, ...]:
        ...

    @staticmethod
    @abstractmethod
    def viewer_control(arguments: Mapping[str, JsonValue]) -> ViewerWindowControlRequest:
        ...


class ViewerCapabilityCliProjection(CapabilityCliProjection):
    """A dev-client projection that carries viewer window connections."""

    @staticmethod
    @abstractmethod
    def configure_viewer_connection(parser: ArgumentParser) -> None:
        ...

    @staticmethod
    @abstractmethod
    def viewer_connection_arguments(args: Namespace) -> dict[str, JsonValue]:
        ...

class AgentViewerWindowConnectionMixin:
    """Viewer endpoint connection fields building the declared request."""

    __slots__ = ()

    @staticmethod
    def request_type(
        declaration: type[AgentCapabilityDeclaration],
    ) -> type[ViewerWindowControlRequest]:
        contract = require_agent_type_contract(declaration.input_contract)
        if not issubclass(contract, ViewerWindowControlRequest):
            raise TypeError(
                f"{declaration.__name__} requires a ViewerWindowControlRequest "
                f"input contract, got {contract!r}."
            )
        return contract

    def option_parameters(
        self,
        request_type: type[ViewerWindowControlRequest],
    ) -> tuple[Parameter, ...]:
        return ()

    def viewer_request(self, request_type, control, arguments):
        del arguments
        return request_type(
            connection=control.connection,
            timeout_ms=control.timeout_ms,
        )

    def tool_parameters(self, declaration, binder):
        return (
            *binder.viewer_connection_parameters(),
            *self.option_parameters(self.request_type(declaration)),
            *super().tool_parameters(declaration, binder),
        )

    def call_arguments(self, declaration, binder, arguments):
        return (
            self.viewer_request(
                self.request_type(declaration),
                binder.viewer_control(arguments),
                arguments,
            ),
            *super().call_arguments(declaration, binder, arguments),
        )

    def configure_cli(self, declaration, parser, cli):
        cli.configure_viewer_connection(parser)
        super().configure_cli(declaration, parser, cli)

    def cli_tool_arguments(self, declaration, args, cli):
        return {
            **cli.viewer_connection_arguments(args),
            **super().cli_tool_arguments(declaration, args, cli),
        }


class AgentViewerWindowOptionsMixin(AgentViewerWindowConnectionMixin):
    """Viewer connection plus the request factory's own option fields."""

    __slots__ = ()

    def option_parameters(self, request_type):
        factory = request_type.from_fields
        type_hints = get_type_hints(factory, include_extras=True)
        injected_names = ViewerWindowControlRequest.factory_injected_field_names()
        return tuple(
            _keyword_parameter(
                parameter.name, type_hints[parameter.name], parameter.default
            )
            for parameter in inspect_signature(factory).parameters.values()
            if parameter.name not in injected_names
        )

    def viewer_request(self, request_type, control, arguments):
        return request_type.from_fields(
            connection=control.connection,
            timeout_ms=control.timeout_ms,
            **{
                parameter.name: arguments[parameter.name]
                for parameter in self.option_parameters(request_type)
            },
        )


class AgentViewerWindowConnectionServiceInvocation(
    AgentViewerWindowConnectionMixin,
    AgentServiceInvocation,
):
    __slots__ = ()


class AgentViewerWindowRequestServiceInvocation(
    AgentViewerWindowOptionsMixin,
    AgentServiceInvocation,
):
    __slots__ = ()


class ViewerWindowCapability(AgentCapabilityDeclaration):
    """Capability that targets a running viewer window endpoint."""

    exposition = AgentCapabilityExposition(
        workflow_group=CapabilityWorkflowGroup.VIEWER_REVIEW,
        workflow_stage=CapabilityWorkflowStage.INSPECTION,
        target_context=CapabilityTargetContext.VIEWER_WINDOW,
        visibility=CapabilityVisibility.STANDARD,
    )
    service = "viewer_window"


class ViewerSnapshotWindowCapability(ViewerWindowCapability):
    wire_name = ToolName("viewer_snapshot_window")
    cli_command = "snapshot-viewer"
    title = "Snapshot viewer window"
    description = "Captures a running OpenHCS viewer window, such as Napari, through its ZMQ control socket."
    mutating = True
    side_effects = ("writes_agent_output_file",)
    runtime_requirements = ("running_openhcs_viewer_server",)
    data_exposure = ("viewer_screenshot", "local_output_path")
    security_requirements = ("agent_path_policy",)
    input_contract = ViewerWindowSnapshotRequest
    output_contract = ViewerWindowSnapshotResult
    invocation = AgentViewerWindowRequestServiceInvocation(
        service=lambda context: context.viewer_window_service,
        method=lambda service, request: service.snapshot_window(request),
    )


class CloseViewerWindowCapability(ViewerWindowCapability):
    wire_name = ToolName("close_viewer_window")
    title = "Close viewer window"
    description = (
        "Closes one explicitly selected running viewer through its declared ZMQ "
        "lifecycle endpoint and verifies that the viewer process terminates. "
        "Requires confirmed=true."
    )
    mutating = True
    side_effects = ("closes_viewer_window", "terminates_viewer_process")
    runtime_requirements = ("running_openhcs_viewer_server",)
    security_requirements = ("explicit_user_confirmation",)
    input_contract = ViewerWindowCloseRequest
    output_contract = EndpointShutdownResult
    exposition = ViewerWindowCapability.exposition.refine(
        workflow_stage=CapabilityWorkflowStage.CONTROL,
        role=CapabilityRole.EXPERT,
    )
    invocation = AgentViewerWindowRequestServiceInvocation(
        service=lambda context: context.viewer_window_service,
        method=lambda service, request: service.close_window(request),
    )


class GetViewerWindowStateCapability(ViewerWindowCapability):
    wire_name = ToolName("get_viewer_window_state")
    cli_command = "viewer-state"
    title = "Get viewer window state"
    description = (
        "Returns bounded structured layer, component, axis, payload-summary, and "
        "shape-bound state from a running OpenHCS viewer through its ZMQ "
        "control socket."
    )
    runtime_requirements = ("running_openhcs_viewer_server",)
    data_exposure = (
        "viewer_layer_state",
        "viewer_axis_state",
        "viewer_payload_summaries",
        "viewer_shape_bounds",
    )
    input_contract = ViewerWindowStateRequest
    output_contract = ViewerWindowStateResult
    invocation = AgentViewerWindowRequestServiceInvocation(
        service=lambda context: context.viewer_window_service,
        method=lambda service, request: service.window_state(request),
    )


class GetViewerWindowPayloadsCapability(ViewerWindowCapability):
    wire_name = ToolName("get_viewer_window_payloads")
    cli_command = "viewer-payloads"
    title = "Get viewer window payloads"
    description = (
        "Returns bounded per-layer, per-axis image and shape payload records, "
        "including exact optional arrays and shapes, from a running viewer "
        "control endpoint. Array values are omitted by default: explicitly set "
        "include_array_values=true with a sufficient max_array_elements, or use "
        "the image-sampling capability for bounded tiles."
    )
    runtime_requirements = ("running_openhcs_viewer_server",)
    data_exposure = (
        "viewer_payload_records",
        "viewer_axis_coordinates",
        "viewer_shape_payloads",
        "viewer_array_values",
    )
    input_contract = ViewerWindowPayloadRequest
    output_contract = ViewerWindowPayloadResult
    invocation = AgentViewerWindowRequestServiceInvocation(
        service=lambda context: context.viewer_window_service,
        method=lambda service, request: service.window_payloads(request),
    )


class MeasureViewerPolylineCapability(ViewerWindowCapability):
    wire_name = ToolName("measure_viewer_polyline")
    title = "Measure native viewer polyline and intensity profile"
    description = (
        "Read-only bounded source-native (y,x) ruler/polyline with exact route and route-local axis_indices. "
        "Returns data/pixel length versus chord, transformed world geometry and endpoint-inclusive raw intensity "
        "profile. line_width uses a centred perpendicular band reduced by mean; interpolation_order0 nearest/1 bilinear. "
        "Requires one scalar2D original plane; rejects ambiguous/sparse-padding/OOB geometry before interpolation. "
        "Does not alter pixels, contrast, layers, axes or camera; world scale/units are not verified physical calibration."
    )
    runtime_requirements = ("running_openhcs_napari_viewer_server",)
    data_exposure = (
        "viewer_native_measurements",
        "viewer_source_coordinates",
        "bounded_raw_intensity_profile",
    )
    input_contract = ViewerWindowPolylineMeasurementRequest
    output_contract = ViewerWindowPolylineMeasurementResult
    invocation = AgentViewerWindowRequestServiceInvocation(
        service=lambda context: context.viewer_window_service,
        method=lambda service, request: service.measure_polyline(request),
    )


class MeasureViewerRegionCapability(ViewerWindowCapability):
    wire_name = ToolName("measure_viewer_region")
    title = "Measure independent native region and background support"
    description = (
        "Read-only bounded independent simple polygon on one exact scalar2D original image route/axis coordinate. "
        "Returns continuous polygon and raster pixel-centre area/extent/roundness, actual transformed world geometry, "
        "raw intensity statistics and optional separately authored non-overlapping background polygon. "
        "Support is raw value strictly greater than support_threshold, or background mean + background_sigma*population std. "
        "This region is NOT a biological mask; world scale1 is not proof of micrometres. "
        "Rejects nonfinite, ambiguous, invalid axes, padding/OOB or pixel/work-budget excess before allocating masks."
    )
    runtime_requirements = ("running_openhcs_napari_viewer_server",)
    data_exposure = (
        "viewer_native_measurements",
        "viewer_source_coordinates",
        "bounded_raw_intensity_statistics",
    )
    input_contract = ViewerWindowRegionMeasurementRequest
    output_contract = ViewerWindowRegionMeasurementResult
    invocation = AgentViewerWindowRequestServiceInvocation(
        service=lambda context: context.viewer_window_service,
        method=lambda service, request: service.measure_region(request),
    )


class SampleViewerWindowImageCapability(ViewerWindowCapability):
    wire_name = ToolName("sample_viewer_window_image")
    cli_command = "sample-viewer-image"
    title = "Sample viewer image payload"
    description = (
        "Returns native-resolution bounded image records and bounded pixel samples "
        "for routed image payloads from a running viewer control endpoint. Pixel "
        "values are omitted by default: set include_array_values=true and keep "
        "height*width within max_array_elements; tile a field when exact pixels "
        "are needed beyond that bound."
    )
    runtime_requirements = ("running_openhcs_viewer_server",)
    data_exposure = (
        "viewer_payload_records",
        "viewer_axis_coordinates",
        "viewer_array_values",
    )
    input_contract = ViewerWindowImageSampleRequest
    output_contract = ViewerWindowImageSampleResult
    invocation = AgentViewerWindowRequestServiceInvocation(
        service=lambda context: context.viewer_window_service,
        method=lambda service, request: service.sample_image(request),
    )


class SummarizeViewerWindowRoisCapability(ViewerWindowCapability):
    wire_name = ToolName("summarize_viewer_window_rois")
    cli_command = "viewer-rois"
    title = "Summarize viewer ROI payload"
    description = (
        "Returns compact ROI counts, bounds, area statistics, and examples "
        "for shape payloads from a running viewer control endpoint, optionally "
        "filtered to one route."
    )
    runtime_requirements = ("running_openhcs_viewer_server",)
    data_exposure = (
        "viewer_shape_payloads",
        "viewer_shape_bounds",
        "viewer_roi_statistics",
    )
    input_contract = ViewerWindowRoiSummaryRequest
    output_contract = ViewerWindowRoiSummaryResult
    invocation = AgentViewerWindowRequestServiceInvocation(
        service=lambda context: context.viewer_window_service,
        method=lambda service, request: service.summarize_rois(request),
    )


class ViewerNativePresentationCapability(ViewerWindowCapability):
    """Original derived exposure and shared native-presentation invocation."""

    mutating = True
    side_effects = ("mutates_viewer_window_presentation",)
    runtime_requirements = ("running_openhcs_viewer_server",)
    invocation = AgentViewerWindowRequestServiceInvocation(
        service=lambda context: context.viewer_window_service,
        method=lambda service, request: service.presentation(request),
    )


class SetViewerViewportCapability(ViewerNativePresentationCapability):
    wire_name = ToolName("set_viewer_viewport")
    cli_command = "viewer-viewport"
    title = "Set native viewer viewport"
    description = (
        "Sets finite native 2D camera center (three world coordinates) and positive zoom. "
        "Read native_viewport from viewer state to preserve either member. Returns actual "
        "native readback, without changing pixels, axes, selection or layer transforms. "
        "Unsupported viewer modes fail closed. Settle and snapshot after presentation changes."
    )
    data_exposure = ("viewer_native_viewport",)
    input_contract = ViewerWindowViewportRequest
    output_contract = ViewerWindowViewportResult


class SetViewerImageColorCapability(ViewerNativePresentationCapability):
    wire_name = ToolName("set_viewer_image_color")
    cli_command = "viewer-image-color"
    title = "Set native image colormap and blending"
    description = (
        "Set an installed Napari colormap and blending mode on one exact mounted scalar "
        "image route. Returns actual native readback. Use colour_mode=LAYER in the "
        "stream's original display_config for simultaneous channel composition, and "
        "the existing image-intensity tool for each route's numeric window. No pixels, "
        "axes, transforms or physical source identities change. RGB images fail closed."
    )
    data_exposure = ("viewer_native_image_color",)
    input_contract = ViewerWindowImageColorRequest
    output_contract = ViewerWindowImageColorResult


class SetViewerNativeWindowCapability(ViewerNativePresentationCapability):
    wire_name = ToolName("set_viewer_native_window")
    cli_command = "viewer-native-window"
    title = "Read, focus or position the exact detached viewer window"
    description = (
        "Read actual window geometry/focus with presentation={}, or set focus=true "
        "and/or a complete Qt logical client geometry bounded by its current screen. "
        "Addresses only the supplied running viewer endpoint through its native Qt "
        "control action, not the GUI bridge or OS input. Missing endpoints fail without "
        "launch/restart/adoption. Camera, layers, pixel values and axes are unchanged. "
        "Returns native readback; window-manager focus may settle before a later read."
    )
    data_exposure = ("viewer_native_window",)
    input_contract = ViewerWindowNativePresentationRequest
    output_contract = ViewerWindowNativePresentationResult


class SetViewerImageIntensityCapability(ViewerWindowCapability):
    wire_name = ToolName("set_viewer_image_intensity")
    title = "Set native viewer image intensity"
    description = (
        "Applies complete finite ordered contrast_limits and positive finite gamma "
        "to one mounted native image route, without changing source pixels, "
        "segmentation, transforms, camera, axes or layer selection. Read current "
        "native_intensity from viewer state to preserve either member. Returns "
        "actual native presentation readback, not an echo of the request."
    )
    mutating = True
    side_effects = ("mutates_viewer_window_presentation",)
    runtime_requirements = ("running_openhcs_viewer_server",)
    data_exposure = ("viewer_native_image_intensity",)
    input_contract = ViewerWindowImageIntensityRequest
    output_contract = ViewerWindowImageIntensityResult
    invocation = AgentViewerWindowRequestServiceInvocation(
        service=lambda context: context.viewer_window_service,
        method=lambda service, request: service.image_intensity(request),
    )


class NavigateViewerWindowCapability(ViewerWindowCapability):
    wire_name = ToolName("navigate_viewer_window")
    cli_command = "navigate-viewer"
    title = "Navigate viewer window"
    description = (
        "Sets a viewer layer visible or selected, moves zero-based route-local "
        "axis indices, and can select one zero-based data_index on a native "
        "feature-bearing result layer. display_axes selects an ordered semantic "
        "spatial pair (y/x, z_index/x or z_index/y) for native orthogonal review; "
        "hide planar Shapes before cross-section changes. The returned "
        "native_dimensions reports actual orientation, world position and canvas. "
        "The result reports feature_row_count and "
        "selected_data_indices so agents can verify the visible overlay and "
        "Napari feature-table selection are linked. "
        f"{ViewerNavigationControlOptions.DATA_INDEX_SEMANTICS}."
    )
    mutating = True
    side_effects = ("mutates_viewer_window_state",)
    runtime_requirements = ("running_openhcs_viewer_server",)
    data_exposure = (
        "viewer_layer_state",
        "viewer_axis_state",
        "viewer_feature_row_count",
        "viewer_selected_data_indices",
    )
    input_contract = ViewerWindowNavigationRequest
    output_contract = ViewerWindowNavigationResult
    invocation = AgentViewerWindowRequestServiceInvocation(
        service=lambda context: context.viewer_window_service,
        method=lambda service, request: service.navigate_window(request),
    )


class RetireViewerWindowLayersCapability(ViewerNativePresentationCapability):
    wire_name = ToolName("retire_viewer_window_layers")
    cli_command = "retire-viewer"
    title = "Retire explicit viewer layers"
    description = (
        "After viewer settlement, removes only explicitly selected mounted routes "
        "and releases their native layers and receiver payload caches. Supply "
        "expected_producers as a route-key mapping to each route's complete "
        "producer_identities from viewer state, including invocation_key. The "
        "whole set is checked before removal. Pending intake/display mutations "
        "must reach a known terminal state first; known terminal failed candidates "
        "can be retired. Untargeted routes and persisted source/results remain "
        "intact. Hiding layers is not retirement."
    )
    side_effects = ("retires_explicit_viewer_layers",)
    data_exposure = ("viewer_layer_retirement",)
    input_contract = ViewerWindowLayerRetirementRequest
    output_contract = ViewerWindowLayerRetirementResult


class IsolateViewerWindowLayersCapability(ViewerWindowCapability):
    wire_name = ToolName("isolate_viewer_window_layers")
    cli_command = "isolate-viewer"
    title = "Isolate viewer layers"
    description = (
        "Shows only selected viewer layers, hides all non-selected viewer "
        "layers, selects one layer, and applies route-local axis indices."
    )
    mutating = True
    side_effects = ("mutates_viewer_window_state",)
    runtime_requirements = ("running_openhcs_viewer_server",)
    data_exposure = ("viewer_layer_state", "viewer_axis_state")
    input_contract = ViewerWindowLayerIsolationRequest
    output_contract = ViewerWindowLayerIsolationResult
    invocation = AgentViewerWindowRequestServiceInvocation(
        service=lambda context: context.viewer_window_service,
        method=lambda service, request: service.isolate_layers(request),
    )


class ApplyViewerIntensityWindowCapability(ViewerWindowCapability):
    wire_name = ToolName("apply_viewer_intensity_window")
    cli_command = "viewer-intensity-window"
    title = "Apply viewer intensity window"
    description = (
        "Computes one finite percentile window over the actual routed image "
        "payload records matching a semantic route coordinate and applies the "
        "resolved absolute limits to the native Napari image layer. Omitted "
        "axis_indices select every real payload coordinate on the route; sparse "
        "display padding is never sampled."
    )
    mutating = True
    side_effects = ("mutates_viewer_window_contrast",)
    runtime_requirements = ("running_openhcs_viewer_server",)
    data_exposure = (
        "viewer_payload_identities",
        "viewer_image_intensity_statistics",
    )
    input_contract = ViewerWindowIntensityWindowRequest
    output_contract = ViewerWindowIntensityWindowResult
    invocation = AgentViewerWindowRequestServiceInvocation(
        service=lambda context: context.viewer_window_service,
        method=lambda service, request: service.apply_intensity_window(request),
    )


class ProbeViewerWindowCapability(ViewerWindowCapability):
    wire_name = ToolName("probe_viewer_window")
    cli_command = "probe-viewer"
    title = "Probe viewer window"
    description = "Quickly reports whether a running OpenHCS viewer control endpoint is reachable."
    exposition = ViewerWindowCapability.exposition.refine(
        workflow_stage=CapabilityWorkflowStage.DIAGNOSTIC,
        role=CapabilityRole.DIAGNOSTIC,
    )
    runtime_requirements = ("running_openhcs_viewer_server",)
    data_exposure = ("viewer_identity", "viewer_layer_counts")
    input_contract = ViewerWindowStateRequest
    output_contract = ViewerWindowProbeResult
    invocation = AgentViewerWindowConnectionServiceInvocation(
        service=lambda context: context.viewer_window_service,
        method=lambda service, request: service.probe_window(request),
    )


class ValidateViewerWindowStateCapability(ViewerWindowCapability):
    wire_name = ToolName("validate_viewer_window_state")
    cli_command = "validate-viewer"
    title = "Validate viewer window state"
    description = (
        "Validates mounted layers, expected axis labels, payload nonzero "
        "metadata, routed coordinate coverage, duplicate/missing payload "
        "coordinates, and payload spatial compatibility for a running "
        "OpenHCS viewer."
    )
    runtime_requirements = ("running_openhcs_viewer_server",)
    data_exposure = (
        "viewer_layer_state",
        "viewer_axis_state",
        "viewer_payload_summaries",
        "viewer_coordinate_coverage",
        "viewer_payload_spatial_compatibility",
    )
    input_contract = ViewerWindowValidationRequest
    output_contract = ViewerWindowValidationSummaryResult
    invocation = AgentViewerWindowRequestServiceInvocation(
        service=lambda context: context.viewer_window_service,
        method=lambda service, request: service.validation_summary(request),
    )
