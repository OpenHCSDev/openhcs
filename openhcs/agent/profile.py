"""How OpenHCS presents itself to agents: its workflows and its domain operating guidance."""

from __future__ import annotations

from arraypipe.agent.profile import AgentProfile
from arraypipe.agent.services.config_declarations import AgentConfigDeclaration

from openhcs.authoring.session.openhcs_session import OpenHCSSession
from openhcs.pyqt_gui.config import UIConfig

import openhcs.agent.cellprofiler_recipe_knowledge  # noqa: F401  its CellProfiler recipe knowledge projection
import openhcs.agent.capabilities  # noqa: F401  and its own agent capabilities


class OpenHCSAgentProfile(AgentProfile):
    """OpenHCS's high-content microscopy guidance for local agents."""

    application = "openhcs"
    workflow_subject = "high-content microscopy"
    session_type = OpenHCSSession
    source_package_names = ("openhcs", "formbridge", "arraypipe")
    mcp_server_profile_module = "openhcs.mcp.binder"
    authoring_context_modules = (
        *AgentProfile.authoring_context_modules,
        "openhcs.agent.authoring_contexts",
        "openhcs.agent.services.llm_context_service",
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


class UiAgentConfigDeclaration(AgentConfigDeclaration):
    """Expose OpenHCS's UIConfig for help and reference without making it a draft config."""

    draftable = False
    config_name = UIConfig.__name__
    config_type = UIConfig
    aliases = ("ui", "ui_config")
    authoring_path = "ObjectState[openhcs.pyqt_gui.config.UIConfig]"

    @classmethod
    def answer_draftable(cls) -> tuple[type[AgentConfigDeclaration], ...]:
        return ()

