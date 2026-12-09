"""How a knowledge document becomes display lines, and how its sections behave.

Each manifest document names its projection. Prose is the default; an
application adds its own projections from its agent profile.
"""

from __future__ import annotations

from abc import ABC, abstractmethod
from dataclasses import dataclass
from pathlib import Path
from typing import ClassVar

from arraypipe.agent.dto.knowledge import (
    KnowledgeBaseDocumentSummary,
    KnowledgeBaseSectionSummary,
)
from arraypipe.agent.profile import AgentProfile
from arraypipe.agent.services.config_reference_service import (
    expand_config_reference_directives,
)
from arraypipe.application import Application
from formbridge.contracts import AgentError
from metaclass_registry import AutoRegisterMeta

from openhcs.agent.knowledge_manifest import python_source_root
from openhcs.agent.services.knowledge_base_search import (
    KnowledgeBaseSearchQuery,
    _native_example_query_is_specific_to_source,
    _native_example_source_files,
)

@dataclass(frozen=True)
class ProjectedDocument:
    """A document's display lines. Members override how its sections behave."""

    lines: tuple[str, ...]

    def with_sections(
        self, sections: tuple[KnowledgeBaseSectionSummary, ...]
    ) -> ProjectedDocument:
        """Bind the sections parsed from these lines."""
        return self

    def section_content_lines(
        self, section: KnowledgeBaseSectionSummary
    ) -> tuple[tuple[str, ...], AgentError | None]:
        return section.span.line_slice(self.lines), None

    def search_score(
        self,
        query: KnowledgeBaseSearchQuery,
        section: KnowledgeBaseSectionSummary,
        section_text: str,
        score: int,
    ) -> int:
        return score


class KnowledgeDocumentProjection(ABC, metaclass=AutoRegisterMeta):
    """One way of projecting a knowledge document, named by the manifest."""

    __registry_key__ = "projection_name"
    __skip_if_no_key__ = True

    projection_name: ClassVar[str | None] = None

    @classmethod
    @abstractmethod
    def project(
        cls,
        document: KnowledgeBaseDocumentSummary,
        text: str,
        *,
        source_path: Path,
        repo_root: Path,
    ) -> ProjectedDocument: ...

    @classmethod
    def named(cls, name: str) -> type[KnowledgeDocumentProjection]:
        """The projection a manifest names, the active application's own included."""
        AgentProfile.active()
        return cls.__registry__[name]


class ProseProjection(KnowledgeDocumentProjection):
    """Documentation text, with its config-reference directives expanded."""

    projection_name = "prose"

    @classmethod
    def project(cls, document, text, *, source_path, repo_root) -> ProjectedDocument:
        return ProjectedDocument(
            lines=expand_config_reference_directives(tuple(text.splitlines()))
        )


@dataclass(frozen=True)
class NativeExampleSourceDocument(ProjectedDocument):
    """Prose followed by the source of every Python example it lists."""

    @staticmethod
    def _is_source_section(section: KnowledgeBaseSectionSummary) -> bool:
        return section.title.endswith(".py")

    def search_score(self, query, section, section_text, score) -> int:
        if self._is_source_section(section) and not (
            _native_example_query_is_specific_to_source(query)
        ):
            return max(0, score - 80)
        return score


class NativeExampleSourceProjection(KnowledgeDocumentProjection):
    """Index the Python examples a document lists, with their source."""

    projection_name = "native_example_source"

    @classmethod
    def project(cls, document, text, *, source_path, repo_root) -> ProjectedDocument:
        lines = expand_config_reference_directives(tuple(text.splitlines()))
        return NativeExampleSourceDocument(
            lines=(*lines, *cls._source_index_lines(lines, repo_root))
        )

    @staticmethod
    def _source_index_lines(
        lines: tuple[str, ...], repo_root: Path
    ) -> tuple[str, ...]:
        source_files = _native_example_source_files(
            lines, python_source_root(repo_root)
        )
        if not source_files:
            return ()

        projected_lines = [
            "",
            "Native Example Source Index",
            "---------------------------",
            "",
            "Generated from the Python paths declared in the Native "
            f"{Application.active().display_name} "
            "Examples section. Use the file-path section ids to inspect actual "
            "source without duplicating example code in the documentation.",
            "",
        ]
        for source_file in source_files:
            projected_lines.append(
                f"* ``{source_file.relative_path.as_posix()}`` "
                f"({source_file.line_count} lines)"
            )

        for source_file in source_files:
            title = source_file.relative_path.as_posix()
            projected_lines.extend(("", title, "-" * len(title), ""))
            projected_lines.append(f"Source path: {title}")
            projected_lines.append(f"Lines included: {source_file.line_count}")
            projected_lines.extend(("", ".. code-block:: python", ""))
            projected_lines.extend(
                f"   {line}" if line else ""
                for line in source_file.source_text.splitlines()
            )
        return tuple(projected_lines)
