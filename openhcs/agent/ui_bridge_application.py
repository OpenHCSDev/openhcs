"""OpenHCS's declaration of its running-UI bridge."""

from __future__ import annotations

from arraypipe.agent.ui_bridge_application import ApplicationUiBridgeApplication


class OpenHCSUiBridgeApplication(ApplicationUiBridgeApplication):
    protocol_version = "openhcs.ui_bridge.v4"
