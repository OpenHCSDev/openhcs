"""Dependency-free schema authority for the agent knowledge manifest."""

from __future__ import annotations

import json
from collections.abc import Callable, Mapping
from enum import Enum
from pathlib import Path

DEFAULT_KNOWLEDGE_BASE_MANIFEST_PATH = Path(
    "docs/source/development/mcp_knowledge_base_manifest.json"
)
PACKAGED_KNOWLEDGE_BASE_ROOT = Path("resources/knowledge")
# Windows without long-path support rejects installed paths of 260 characters
# or more. The installer places the knowledge root at
# <install root>/env-XXXXXXXX/Lib/site-packages/openhcs/agent/resources/knowledge,
# so every resource path relative to that root must stay within this budget.
PACKAGED_KNOWLEDGE_PATH_BUDGET = 120




class KnowledgeBaseManifestField(str, Enum):
    """JSON field names for the source-backed knowledge-base manifest."""

    DOCUMENTS = "documents"
    DOCUMENT_ID = "document_id"
    TITLE = "title"
    SUMMARY = "summary"
    SOURCE_PATH = "source_path"
    TAGS = "tags"
    SECTION_COUNT = "section_count"
    PROJECTION = "projection"












def knowledge_source_projections(
    manifest_path: Path,
    *,
    source_root: Path,
    document_closures: Mapping[str, Callable[[Path], Mapping[Path, Path]]] = {},
) -> dict[Path, Path]:
    """Derive the full declared knowledge closure.

    A document whose declared projection has a closure in ``document_closures``
    also brings the source files that closure returns for it.
    """
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    if not isinstance(manifest, Mapping):
        raise ValueError("MCP knowledge manifest root must be an object.")
    documents = manifest.get(KnowledgeBaseManifestField.DOCUMENTS.value)
    if not isinstance(documents, list) or not documents:
        raise ValueError("MCP knowledge manifest must declare documents.")
    relative_paths = [manifest_path.resolve().relative_to(source_root.resolve())]
    closures: list[tuple[Callable[[Path], Mapping[Path, Path]], Path]] = []
    for document in documents:
        if not isinstance(document, Mapping):
            raise ValueError("MCP knowledge manifest documents must be objects.")
        raw_path = document.get(KnowledgeBaseManifestField.SOURCE_PATH.value)
        if not isinstance(raw_path, str) or not raw_path:
            raise ValueError("MCP knowledge document source_path must be a string.")
        path = Path(raw_path)
        if path.is_absolute() or ".." in path.parts:
            raise ValueError(
                f"MCP knowledge source path must stay within the project: {raw_path}"
            )
        if path in relative_paths:
            raise ValueError(
                f"MCP knowledge source path is declared more than once: {raw_path}"
            )
        relative_paths.append(path)
        closure = document_closures.get(
            str(document.get(KnowledgeBaseManifestField.PROJECTION.value))
        )
        if closure is not None:
            closures.append((closure, source_root / path))
    projections = {path: source_root / path for path in relative_paths}
    for closure, document_path in closures:
        if not document_path.is_file():
            continue
        for relative, source in closure(document_path).items():
            if relative in projections and projections[relative] != source:
                raise ValueError(f"Conflicting knowledge resource placement: {relative}")
            projections[relative] = source
    return projections
