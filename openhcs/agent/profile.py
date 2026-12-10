"""How OpenHCS presents itself to agents: its workflows and its domain operating guidance."""

from __future__ import annotations

from arraypipe.agent.profile import AgentProfile
from arraypipe.agent.services.config_declarations import AnswerDraftableAgentConfigDeclaration

from openhcs.authoring.session.openhcs_session import OpenHCSSession
from openhcs.pyqt_gui.config import UIConfig

import openhcs.agent.authoring_contexts  # noqa: F401  OpenHCS's guides register with this profile
import openhcs.agent.cellprofiler_recipe_knowledge  # noqa: F401  its CellProfiler recipe knowledge projection too
import openhcs.agent.capabilities  # noqa: F401  and its own agent capabilities


class OpenHCSAgentProfile(AgentProfile):
    """OpenHCS's high-content microscopy guidance for local agents."""

    application = "openhcs"
    workflow_subject = "high-content microscopy"
    session_type = OpenHCSSession
    source_package_names = ("openhcs", "formbridge", "arraypipe")
    mcp_server_profile_module = "openhcs.mcp.binder"


    @classmethod
    def local_onboarding_guidance(cls) -> str:
        from arraypipe.agent.capability_declarations import agent_capabilities
        from arraypipe.application import Application

        application = Application.active()
        return (
            f"If {application.display_name} is unfamiliar, call "
            f"{agent_capabilities.get_authoring_context.name} with "
            "kind='first_use' before choosing tools. That context is a compact orientation and "
            "intent router: follow it with the one task-specific context relevant to the request "
            "instead of loading every guide. "
            "Return to these operating guides after a handoff or when the task changes; "
            "they are useful beyond first use. "
        )


    local_domain_guidance = (
        "For multisite image assembly or image-result quality control, use the registered "
        "image_analysis_workflow context as the canonical operating guide rather than "
        "reconstructing its rules from onboarding text. "
        "Inspect the source model and take bounded representative samples "
        "before authoring or loading image data. Keep ingestion and semantic selection "
        "separate: recognized HCS layouts retain their native handler; CZI, OME-TIFF, and "
        "other supported rich containers retain Bio-Formats/store decoding. "
        "SourceBindingsConfig may name or select the planes emitted after discovery; "
        "SourceBindingsSource is the fallback ingestion owner only for an otherwise "
        "unrecognized arbitrary-file folder. "
        "Choose the state owner from user intent. A UI-visible request uses capabilities for "
        "the already-running OpenHCS GUI; use a headless route only when UI visibility is not "
        "required. Both routes project the same typed declarations. "
        "Use exposed MCP capabilities for UI and viewer interaction; do not inject "
        "keyboard or mouse input through operating-system automation or a viewer console. "
        "Validate execution results against bounded viewer evidence. "
    )


class UiAgentConfigDeclaration(AnswerDraftableAgentConfigDeclaration):
    """Expose OpenHCS's UIConfig for help and reference without making it a draft config."""

    config_name = UIConfig.__name__
    config_type = UIConfig
    aliases = ("ui", "ui_config")
    authoring_path = "ObjectState[openhcs.pyqt_gui.config.UIConfig]"

