from __future__ import annotations

from collections.abc import Mapping

import numpy as np
from arraypipe.agent.dto.viewer import ViewerWindowLayerRetirementRequest
from arraypipe.runtime.viewer.viewer_control_protocol import (
    ApplicationViewerControlMessageType,
    ViewerControlField,
)
from arraypipe.runtime.viewer.viewer_controls import ViewerIntensityWindowControlOptions
from arraypipe.runtime.viewer.viewer_payload_summary import ViewerPayloadField
from arraypipe.runtime.viewer.viewer_protocol import (
    ViewerControlMessageType,
    ViewerControlReplyHeader,
    ViewerControlReplyPayload,
    ViewerControlResponseField,
    ViewerIntensityWindowField,
    ViewerLayerIsolationControlOptions,
    ViewerLayerIsolationField,
    ViewerLayerRetirementResult,
)
from polystore.streaming.receivers.napari.image_presentation import NapariNativeImageIntensityPresentation
from polystore.streaming_constants import StreamingDataType
from zmqruntime.viewer_protocol import (
    ViewerImageIntensityControlOptions,
    ViewerProtocolStatus,
)

from openhcs.runtime.napari.napari_display_coordinator import (
    NapariComponentAwareDisplayCoordinator,
)
from openhcs.runtime.napari.napari_navigation_actions import (
    NapariMountedRouteControlAction,
    NapariNavigationControlAction,
    NapariResidentFrameMutationControlAction,
)
from openhcs.runtime.napari.napari_viewer_projections import NapariViewerStateProjection
from openhcs.runtime.napari.napari_viewer_server import NapariViewerServer


class NapariImageIntensityControlAction(NapariMountedRouteControlAction):
    """Apply a typed native image presentation on the owning Qt thread."""

    message_type = ViewerControlMessageType.IMAGE_INTENSITY.value

    def _state_reply(
        self,
        server: NapariViewerServer,
        request: ViewerImageIntensityControlOptions,
        header: ViewerControlReplyHeader,
    ) -> dict[str, object]:
        response: dict[str, object] = dict(
            NapariViewerStateProjection.compact_for_server(
                server,
                route_key=request.route_key,
            ).to_wire_mapping()
        )
        response.update(header.to_wire_mapping())
        return response

    def handle(
        self,
        server: NapariViewerServer,
        message: Mapping[str, object],
    ) -> dict[str, object]:
        request = message.get(ViewerControlResponseField.PAYLOAD.value)
        acknowledgement = ViewerControlMessageType.IMAGE_INTENSITY.acknowledgement_type
        try:
            server.require_viewer()
            if not isinstance(request, ViewerImageIntensityControlOptions):
                raise TypeError(
                    "Image intensity payload must be ViewerImageIntensityControlOptions."
                )
            layer = self._mounted_layer(server, request.route_key)
            control = NapariNativeImageIntensityPresentation.for_layer(layer)
            if control is None:
                raise TypeError(
                    "The mounted route does not expose native image intensity controls."
                )
            control.apply(request.presentation)
            return self._state_reply(
                server,
                request,
                ViewerControlReplyHeader(
                    ViewerProtocolStatus.SUCCESS,
                    response_type=acknowledgement,
                    message="Native image presentation applied.",
                ),
            )
        except (LookupError, OSError, RuntimeError, TypeError, ValueError) as exc:
            header = ViewerControlReplyHeader(
                ViewerProtocolStatus.ERROR,
                response_type=acknowledgement,
                message=str(exc),
            )
            if server.has_viewer and isinstance(
                request, ViewerImageIntensityControlOptions
            ):
                try:
                    return self._state_reply(server, request, header)
                except (LookupError, OSError, RuntimeError, TypeError, ValueError) as snapshot_error:
                    header = ViewerControlReplyHeader(
                        ViewerProtocolStatus.ERROR,
                        response_type=acknowledgement,
                        message=f"{exc}; native state readback failed: {snapshot_error}",
                    )
            return ViewerControlReplyPayload(
                header,
            ).to_wire_mapping()


class NapariIntensityWindowControlAction(NapariMountedRouteControlAction):
    """Apply one percentile window derived from native routed image payloads."""

    message_type = ViewerControlMessageType.APPLY_INTENSITY_WINDOW.value

    def handle(
        self,
        server: NapariViewerServer,
        message: Mapping[str, object],
    ) -> dict[str, object]:
        try:
            server.require_viewer()
            request = message.get(ViewerControlResponseField.PAYLOAD.value)
            if not isinstance(request, ViewerIntensityWindowControlOptions):
                raise TypeError(
                    "Napari intensity-window payload must be "
                    "ViewerIntensityWindowControlOptions."
                )
            return self._apply(server, request)
        except (LookupError, OSError, RuntimeError, TypeError, ValueError) as exc:
            return self._error(str(exc))

    @classmethod
    def _apply(
        cls,
        server: NapariViewerServer,
        request: ViewerIntensityWindowControlOptions,
    ) -> dict[str, object]:
        route_key = request.route_key
        viewer = server.viewer
        if viewer is None:
            raise RuntimeError("Napari viewer is not available.")
        route_handle = server.layer_route_state.route(route_key)
        if not route_handle.has_layer():
            raise ValueError(
                f"No Napari layer is registered for route_key {route_key!r}."
            )
        layer = route_handle.layer()
        if layer not in viewer.layers:
            raise ValueError(
                f"Napari layer for route_key {route_key!r} is not mounted."
            )
        items = server.component_groups.group(route_key).existing_items()
        if not items:
            raise ValueError(
                f"Napari route {route_key!r} has no routed image payloads."
            )
        non_image_types = tuple(
            dict.fromkeys(
                item.address.stream_layer_data_type.value
                for item in items
                if item.address.stream_layer_data_type is not StreamingDataType.IMAGE
            )
        )
        if non_image_types:
            raise ValueError(
                f"Napari route {route_key!r} is not an image route; "
                f"payload types are {non_image_types!r}."
            )
        dimension_state = route_handle.dimension_state()
        records = cls.matched_image_records(items, dimension_state, request)
        if not records:
            raise ValueError(
                f"Napari image route {route_key!r} has no payload records matching "
                f"axis_indices {dict(request.axis_indices)!r}."
            )
        finite_payloads: list[np.ndarray] = []
        contributing_payload_count = 0
        contributing_pixel_count = 0
        matched_payload_identities: list[dict[str, object]] = []
        for item, data, components, axis_indices, aggregate_indices in records:
            matched_payload_identities.append(
                {
                    ViewerPayloadField.PATH.value: item.address.path,
                    ViewerPayloadField.COMPONENTS.value: components,
                    ViewerPayloadField.AXIS_INDICES.value: axis_indices,
                    ViewerPayloadField.AGGREGATE_AXIS_INDICES.value: aggregate_indices,
                }
            )
            if not isinstance(data, np.ndarray):
                raise TypeError(
                    f"Napari image route {route_key!r} contains a non-array payload."
                )
            try:
                finite_values = data[np.isfinite(data)].reshape(-1)
            except TypeError as exc:
                raise TypeError(
                    f"Napari image route {route_key!r} contains non-numeric data."
                ) from exc
            if not finite_values.size:
                continue
            finite_payloads.append(finite_values)
            contributing_payload_count += 1
            contributing_pixel_count += int(finite_values.size)
        if not finite_payloads:
            raise ValueError(
                f"Napari image route {route_key!r} has no finite pixel data."
            )
        pixels = np.concatenate(finite_payloads)
        resolved = np.percentile(
            pixels,
            (request.low_percentile, request.high_percentile),
        )
        low_limit, high_limit = (float(resolved[0]), float(resolved[1]))
        if (
            not np.isfinite(low_limit)
            or not np.isfinite(high_limit)
            or low_limit >= high_limit
        ):
            raise ValueError(
                "Resolved viewer intensity limits must be finite and strictly "
                f"increasing, got {(low_limit, high_limit)!r}."
            )
        if not hasattr(layer, "contrast_limits"):
            raise TypeError(
                f"Napari image route {route_key!r} does not expose native "
                "contrast_limits."
            )
        layer.contrast_limits = (low_limit, high_limit)
        response = ViewerControlReplyPayload(
            ViewerControlReplyHeader(
                ViewerProtocolStatus.SUCCESS,
                response_type="intensity_window_ack",
                message="Viewer intensity window applied.",
            )
        ).to_wire_mapping()
        response.update(
            {
                ViewerIntensityWindowField.ROUTE_KEY.value: route_key,
                ViewerIntensityWindowField.REQUESTED_PERCENTILES.value: (
                    float(request.low_percentile),
                    float(request.high_percentile),
                ),
                ViewerIntensityWindowField.AXIS_INDICES.value: dict(
                    request.axis_indices
                ),
                ViewerIntensityWindowField.RESOLVED_LIMITS.value: (
                    low_limit,
                    high_limit,
                ),
                ViewerIntensityWindowField.MATCHED_PAYLOAD_COUNT.value: len(records),
                ViewerIntensityWindowField.MATCHED_PAYLOAD_IDENTITIES.value: tuple(
                    matched_payload_identities
                ),
                ViewerIntensityWindowField.CONTRIBUTING_PAYLOAD_COUNT.value: (
                    contributing_payload_count
                ),
                ViewerIntensityWindowField.CONTRIBUTING_PIXEL_COUNT.value: (
                    contributing_pixel_count
                ),
            }
        )
        return response

    @staticmethod
    def _error(message: str) -> dict[str, object]:
        return ViewerControlReplyPayload(
            ViewerControlReplyHeader(
                ViewerProtocolStatus.ERROR,
                response_type="intensity_window_ack",
                message=message,
            )
        ).to_wire_mapping()


class NapariLayerRetirementControlAction(NapariResidentFrameMutationControlAction):
    """Qt-owned registered action; the coordinator owns the retirement recipe."""

    message_type = ApplicationViewerControlMessageType.RETIRE_LAYERS.value

    def handle(self, server, message) -> dict[str, object]:
        try:
            request = message.get(ViewerControlResponseField.PAYLOAD.value)
            if not isinstance(request, ViewerWindowLayerRetirementRequest):
                raise TypeError("Retirement requires ViewerWindowLayerRetirementRequest.")
            retired = NapariComponentAwareDisplayCoordinator(server).retire_layers(request)
            record = ViewerLayerRetirementResult(
                applied=True, retired_route_keys=retired,
                remaining_route_keys=tuple(server.layer_route_state.layers),
            )
            response = ViewerControlReplyHeader(
                ViewerProtocolStatus.SUCCESS, response_type="layer_retirement_ack",
            ).to_wire_mapping()
            response[ViewerControlField.RETIREMENT.value] = record.to_wire_mapping()
            return response
        except (LookupError, OSError, RuntimeError, TypeError, ValueError) as error:
            return ViewerControlReplyHeader(
                ViewerProtocolStatus.ERROR, response_type="layer_retirement_ack",
                message=str(error),
            ).to_wire_mapping()


class NapariLayerIsolationControlAction(NapariResidentFrameMutationControlAction):
    """Apply one atomic visibility and selection projection to mounted layers."""

    message_type = ViewerControlMessageType.ISOLATE_LAYERS.value

    def handle(
        self,
        server: NapariViewerServer,
        message: Mapping[str, object],
    ) -> dict[str, object]:
        try:
            server.require_viewer()
            request = message.get(ViewerControlResponseField.PAYLOAD.value)
            if not isinstance(request, ViewerLayerIsolationControlOptions):
                raise TypeError(
                    "Napari layer isolation payload must be "
                    "ViewerLayerIsolationControlOptions."
                )
            changed_route_count, missing_route_keys = self._apply(server, request)
        except (LookupError, OSError, RuntimeError, TypeError, ValueError) as exc:
            return ViewerControlReplyPayload(
                ViewerControlReplyHeader(
                    ViewerProtocolStatus.ERROR,
                    response_type="layer_isolation_ack",
                    message=str(exc),
                )
            ).to_wire_mapping()

        applied = not missing_route_keys
        response: dict[str, object] = dict(
            NapariViewerStateProjection.compact_for_server(server).to_wire_mapping()
        )
        response[ViewerControlResponseField.TYPE.value] = "layer_isolation_ack"
        response[ViewerControlResponseField.MESSAGE.value] = (
            "Viewer layer isolation applied."
            if applied
            else "Viewer layer isolation was not applied because routes are missing."
        )
        response[ViewerLayerIsolationField.APPLIED.value] = applied
        response[ViewerLayerIsolationField.CHANGED_ROUTE_COUNT.value] = (
            changed_route_count
        )
        response[ViewerLayerIsolationField.MISSING_ROUTE_KEYS.value] = (
            missing_route_keys
        )
        return response

    @staticmethod
    def _apply(
        server: NapariViewerServer,
        request: ViewerLayerIsolationControlOptions,
    ) -> tuple[int, tuple[str, ...]]:
        mounted_layers = tuple(
            (route_key, layer)
            for layer in server.require_viewer().layers
            if (route_key := server.layer_route_state.route_for_layer(layer))
            is not None
        )
        mounted_routes = frozenset(route_key for route_key, _ in mounted_layers)
        missing_route_keys = tuple(
            route_key
            for route_key in request.effective_visible_route_keys
            if route_key not in mounted_routes
        )
        if missing_route_keys:
            return 0, missing_route_keys

        navigation_action = NapariNavigationControlAction()
        prepared_navigations = tuple(
            navigation_action.prepare(server, request.navigation_for(route_key))
            for route_key, _ in mounted_layers
        )
        changed_route_count = sum(
            prepared.changes_viewer_state(server) for prepared in prepared_navigations
        )
        for prepared in prepared_navigations:
            navigation_action.apply_prepared(
                server,
                prepared,
                refresh_overlay=False,
            )
        server.display_pipeline.dimension_label_overlay.refresh()
        return changed_route_count, ()
