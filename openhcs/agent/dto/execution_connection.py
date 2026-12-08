"""Typed connection declaration shared by execution and lightweight clients."""

from __future__ import annotations

from dataclasses import dataclass, field, replace

from formbridge.connection import EndpointConnectionFields, EndpointConnectionSpec
from python_introspect import project_dataclass



@dataclass(frozen=True, slots=True)
class ExecutionConnectionSpec(EndpointConnectionSpec):
    """Connection to an OpenHCS execution server."""

    def apply_to_session(self, session) -> None:
        """Apply this connection override to ``session`` when a port was specified."""
        if self.port is not None:
            config = session.client.config
            session.set_transport_config(
                replace(
                    config,
                    default_port=self.port,
                    client_host=self.host,
                    transport_mode=self.transport_endpoint(config).transport_mode,
                    persistent=self.persistent,
                )
            )

    def public_connection(self) -> ExecutionConnectionSpec:
        """Return the credential-free execution connection declaration."""

        return project_dataclass(ExecutionConnectionSpec, self)

    def for_connection_render_payload(self, payload, owner, lines) -> None:
        """Handle connection presence for PlateFileStreamRenderer.render_payload."""
        if self.port is not None:
            viewer_options = owner._viewer_command_options(self)
            lines.append('Next:')
            lines.append(f'- validate-viewer {viewer_options} --require-nonzero-payloads')
            lines.append(f'- viewer-state {viewer_options}')
            if payload.streamed_roi_paths:
                lines.append(f'- viewer-rois {viewer_options} --limit 5')

    def for_connection_viewer_command_options(self, parts, owner) -> None:
        """Handle connection presence for PlateFileStreamRenderer._viewer_command_options."""
        if self.transport_mode is not None:
            parts.append(f'--transport-mode {owner.text(self.transport_mode)}')


@dataclass(frozen=True, kw_only=True)
class ExecutionConnectionFields(EndpointConnectionFields):
    """A request or result that carries one execution connection."""

    connection: ExecutionConnectionSpec = field(default_factory=ExecutionConnectionSpec)
