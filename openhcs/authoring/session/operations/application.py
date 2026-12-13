"""OpenHCS desktop release-update operation (desktop renderer only)."""

from __future__ import annotations

from arraypipe.authoring.session.operations import RendererOperation


class CheckForUpdates(RendererOperation):
    operation_id = "check_for_updates"
    label = "Check for Updates"
    tooltip = "Check the trusted release service for an OpenHCS update"
    description = "Checks for an OpenHCS update and may open an update confirmation."
    side_effects = ("checks_trusted_release_service", "may_open_update_confirmation")
