"""Knowledge-base manifest declarations shared by services and MCP."""

from __future__ import annotations

from pathlib import Path

from openhcs.agent.cellprofiler_recipe_manifest import (
    ComparisonManifestSnapshot,
    PackagedComparisonManifestSnapshot,
    recipe_source_closures,
)
from openhcs.agent.knowledge_manifest_schema import (
    DEFAULT_KNOWLEDGE_BASE_MANIFEST_PATH,
    PACKAGED_KNOWLEDGE_BASE_ROOT,
    knowledge_source_projections,
)


def source_checkout_root() -> Path:
    """Return the repository root implied by this module's source location."""
    return Path(__file__).resolve().parents[2]


def packaged_knowledge_base_root() -> Path:
    """Return the package-resource root populated by the release build."""
    return Path(__file__).resolve().parent / PACKAGED_KNOWLEDGE_BASE_ROOT


def default_repo_root() -> Path:
    """Return the available root containing the canonical knowledge projection."""
    source_root = source_checkout_root()
    if (source_root / DEFAULT_KNOWLEDGE_BASE_MANIFEST_PATH).is_file():
        return source_root
    packaged_root = packaged_knowledge_base_root()
    if (packaged_root / DEFAULT_KNOWLEDGE_BASE_MANIFEST_PATH).is_file():
        return packaged_root
    return source_root


def default_knowledge_base_manifest_path() -> Path:
    """Return the default knowledge-base manifest source path."""
    return default_repo_root() / DEFAULT_KNOWLEDGE_BASE_MANIFEST_PATH


def python_source_root(knowledge_root: Path) -> Path:
    """Resolve Python references against their owning checkout or installation.

    Installed documents live in a resource projection; their Python sources
    remain in the installed package. Explicit checkout roots stay isolated.
    """
    root = knowledge_root.resolve()
    if root == packaged_knowledge_base_root().resolve():
        return source_checkout_root().resolve()
    return root


def knowledge_base_source_paths_from_manifest(
    manifest_path: Path | None = None,
) -> tuple[Path, ...]:
    """Return manifest and declared document paths without importing services."""
    selected_manifest_path = manifest_path or default_knowledge_base_manifest_path()
    repo_root = _knowledge_base_root_for_manifest(selected_manifest_path)
    try:
        projections = knowledge_source_projections(
            selected_manifest_path,
            source_root=repo_root,
            document_closures=recipe_source_closures(
                comparison_manifest_type_for_root(repo_root), repo_root
            ),
        )
    except FileNotFoundError:
        return (selected_manifest_path,)
    return tuple(dict.fromkeys(path.resolve() for path in projections.values()))


def comparison_manifest_type_for_root(
    root: Path,
) -> type[ComparisonManifestSnapshot]:
    """Select the existing canonical or installed knowledge-source identity once."""
    if root.resolve() == packaged_knowledge_base_root().resolve():
        return PackagedComparisonManifestSnapshot
    return ComparisonManifestSnapshot


def _knowledge_base_root_for_manifest(manifest_path: Path) -> Path:
    """Recover the root that owns a canonical-relative manifest path."""
    resolved_manifest_path = manifest_path.resolve()
    relative_parts = DEFAULT_KNOWLEDGE_BASE_MANIFEST_PATH.parts
    if resolved_manifest_path.parts[-len(relative_parts) :] == relative_parts:
        root = resolved_manifest_path
        for _ in relative_parts:
            root = root.parent
        return root
    return default_repo_root()
