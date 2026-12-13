"""OpenHCS's declaration of its running-UI bridge."""

from __future__ import annotations

from arraypipe.agent.ui_bridge_application import ApplicationUiBridgeApplication

from openhcs.agent.services.ui_bridge_environment import UiBridgeEnvironment


class OpenHCSUiBridgeApplication(ApplicationUiBridgeApplication):
    protocol_version = "openhcs.ui_bridge.v4"

    @classmethod
    def connection_environment(cls) -> UiBridgeEnvironment:
        return UiBridgeEnvironment()
