"""Where OpenHCS keeps its agent knowledge, for code that cannot import OpenHCS.

The release build loads this file by path, so it imports only the standard
library.
"""

from pathlib import Path

KNOWLEDGE_MANIFEST_RELATIVE_PATH = Path(
    "docs/source/development/mcp_knowledge_base_manifest.json"
)
AGENT_PLUGIN_MANIFEST_PATH = Path(
    "packaging/codex/openhcs/.codex-plugin/plugin.json"
)
PACKAGED_KNOWLEDGE_ROOT = Path("openhcs/agent/resources/knowledge")
"""The packaged knowledge root, relative to site-packages."""

# Windows without long-path support rejects installed paths of 260 characters
# or more. The installer places the knowledge root at
# <install root>/env-XXXXXXXX/Lib/site-packages/openhcs/agent/resources/knowledge,
# so every resource path relative to that root must stay within this budget.
PACKAGED_KNOWLEDGE_PATH_BUDGET = 120
