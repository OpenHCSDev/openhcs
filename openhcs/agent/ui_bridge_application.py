"""OpenHCS's declaration of its running-UI bridge."""

from __future__ import annotations

from pathlib import Path

from arraypipe.agent.path_policy import (
    AgentPathLocationAuthority,
    AgentPathPolicy,
)
from formbridge.bridge.application import UiBridgeApplication

from arraypipe.runtime.log_files import get_current_log_file_path
from openhcs.application.zmq_config import OPENHCS_ZMQ_CONFIG
from openhcs.agent.services.ui_bridge_environment import UiBridgeEnvironment
from openhcs.application import OpenHCS


class OpenHCSUiBridgeApplication(UiBridgeApplication):
    protocol_version = "openhcs.ui_bridge.v4"
    endpoint_application = OpenHCS.endpoint_application()
    transport_config = OPENHCS_ZMQ_CONFIG
    runtime_name = "OpenHCS"
    descriptor_file_variable = OpenHCS.ui_bridge_descriptor_file_variable
    descriptor_directory_variable = OpenHCS.ui_bridge_descriptor_directory_variable
    server_name = "OpenHCSUiBridgeServer"
    service_name = "openhcs.ui_bridge"

    @classmethod
    def window_snapshot_dir(cls) -> Path:

        return AgentPathLocationAuthority.default_window_snapshot_dir()

    @classmethod
    def connection_environment(cls):

        return UiBridgeEnvironment()

    @classmethod
    def output_path_policy(cls):

        return AgentPathPolicy.from_environment()

    @classmethod
    def log_file_path(cls) -> str | None:

        return get_current_log_file_path()

