"""OpenHCS's declaration of its running-UI bridge."""

from __future__ import annotations

from pathlib import Path

from formbridge.bridge.application import UiBridgeApplication

from openhcs.agent.path_policy import DEFAULT_AGENT_WINDOW_SNAPSHOT_DIR, AgentPathPolicy
from openhcs.application.log_files import get_current_log_file_path
from openhcs.application.zmq_config import OPENHCS_ZMQ_CONFIG
from openhcs.agent.services.ui_bridge_environment import UiBridgeEnvironment
from openhcs.runtime.zmq.zmq_application import OPENHCS_ENDPOINT_APPLICATION


class OpenHCSUiBridgeApplication(UiBridgeApplication):
    protocol_version = "openhcs.ui_bridge.v4"
    endpoint_application = OPENHCS_ENDPOINT_APPLICATION
    transport_config = OPENHCS_ZMQ_CONFIG
    runtime_name = "OpenHCS"
    descriptor_file_variable = "OPENHCS_UI_BRIDGE_DESCRIPTOR"
    descriptor_directory_variable = "OPENHCS_UI_BRIDGE_DESCRIPTOR_DIR"
    server_name = "OpenHCSUiBridgeServer"
    service_name = "openhcs.ui_bridge"

    @classmethod
    def window_snapshot_dir(cls) -> Path:

        return DEFAULT_AGENT_WINDOW_SNAPSHOT_DIR

    @classmethod
    def connection_environment(cls):

        return UiBridgeEnvironment()

    @classmethod
    def output_path_policy(cls):

        return AgentPathPolicy.from_environment()

    @classmethod
    def log_file_path(cls) -> str | None:

        return get_current_log_file_path()

