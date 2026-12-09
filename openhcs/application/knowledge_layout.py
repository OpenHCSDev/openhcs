"""Where OpenHCS keeps its agent knowledge, and the CellProfiler sources it brings."""

from __future__ import annotations

from collections.abc import Callable, Mapping
from pathlib import Path

from arraypipe.agent.knowledge_layout import KnowledgeLayout

from openhcs.agent.cellprofiler_recipe_manifest import (
    ComparisonManifestSnapshot,
    PackagedComparisonManifestSnapshot,
    recipe_source_closures,
)
from openhcs.application.knowledge_paths import (
    KNOWLEDGE_MANIFEST_RELATIVE_PATH,
    PACKAGED_KNOWLEDGE_ROOT,
)


class OpenHCSKnowledgeLayout(KnowledgeLayout):
    """OpenHCS's layout: recipe manifests also bring their CellProfiler sources."""

    def recipe_snapshot_type(self, root: Path) -> type[ComparisonManifestSnapshot]:
        """Installed recipe sources sit in the resource projection, not caches."""
        if self.is_packaged(root):
            return PackagedComparisonManifestSnapshot
        return ComparisonManifestSnapshot

    def document_closures(
        self, root: Path
    ) -> Mapping[str, Callable[[Path], Mapping[Path, Path]]]:
        return recipe_source_closures(self.recipe_snapshot_type(root), root)


_CHECKOUT_ROOT = Path(__file__).resolve().parents[2]
"""The source checkout this package was loaded from, or site-packages when installed."""

OPENHCS_KNOWLEDGE_LAYOUT = OpenHCSKnowledgeLayout(
    source_checkout_root=_CHECKOUT_ROOT,
    packaged_root=_CHECKOUT_ROOT / PACKAGED_KNOWLEDGE_ROOT,
    manifest_relative_path=KNOWLEDGE_MANIFEST_RELATIVE_PATH,
)
