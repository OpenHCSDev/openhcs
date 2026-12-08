"""Knowledge-base DTOs for OpenHCS agent integrations."""

from __future__ import annotations
import dataclasses

from collections.abc import Callable, Sequence
from dataclasses import dataclass, field, fields, replace
from typing import Any, Self

from openhcs.agent.dto.execution import CliFieldSpec
from formbridge.contracts import AgentCliArgumentSpec, AgentCliRequest, AgentResultEnvelope
from python_introspect import JsonObject


@dataclass(frozen=True, slots=True)
class KnowledgeBaseDocumentSourceProjection:
    source_path: str
    section_count: int


@dataclass(frozen=True, slots=True)
class KnowledgeBaseDocumentSummary:
    document_id: str
    title: str
    summary: str
    source_path: str
    tags: tuple[str, ...]
    section_count: int

    def with_source_projection(
        self,
        projection: KnowledgeBaseDocumentSourceProjection,
    ) -> Self:
        return replace(
            self,
            source_path=projection.source_path,
            section_count=projection.section_count,
        )

    def matches_query(self, normalized_query: str) -> bool:
        return (
            normalized_query in self.document_id.casefold()
            or normalized_query in self.title.casefold()
            or normalized_query in self.summary.casefold()
            or any(normalized_query in tag.casefold() for tag in self.tags)
        )


@dataclass(frozen=True, slots=True)
class KnowledgeBaseSourceSpan:
    start_line: int
    end_line: int

    def line_slice(self, lines: tuple[str, ...]) -> tuple[str, ...]:
        return lines[self.start_line - 1 : self.end_line]

    def close_before(self, next_start_line: int) -> Self:
        return replace(
            self,
            end_line=max(self.start_line, next_start_line - 1),
        )


@dataclass(frozen=True, slots=True)
class KnowledgeBaseSectionSummary:
    section_id: str
    title: str
    level: int
    span: KnowledgeBaseSourceSpan

    def with_span(self, span: KnowledgeBaseSourceSpan) -> Self:
        return replace(
            self,
            span=span,
        )


@dataclass(frozen=True, slots=True)
class KnowledgeBaseDocumentTarget:
    document_id: str = field(
        metadata={
            "cli": CliFieldSpec(
                positional=True,
                help="Document id from `knowledge` / openhcs_list_knowledge_documents.",
            ),
        }
    )
    section_id: str | None = field(
        default=None,
        metadata={
            "cli": CliFieldSpec(
                flags=("--section-id",),
                help="Optional section id from the document's section list.",
            ),
        },
    )

    def find_section(
        self,
        sections: tuple[KnowledgeBaseSectionSummary, ...],
    ) -> KnowledgeBaseSectionSummary | None:
        if self.section_id is None:
            return None
        for section in sections:
            if section.section_id == self.section_id:
                return section
        return None

    def for_target_render_knowledge_targets(self, target_id):
        """Handle target presence for AgentAuthoringContextService.render_knowledge_targets."""
        if self.section_id is not None:
            return f'{target_id}#{self.section_id}'
        return target_id


@dataclass(frozen=True, slots=True)
class KnowledgeBaseContentBounds:
    max_chars: int = field(
        default=12_000,
        metadata={
            "cli": CliFieldSpec(
                flags=("--max-chars",),
                help="Maximum content characters returned from the selected document or section.",
            ),
        },
    )

    def effective_max_chars(self, maximum: int) -> int:
        return max(1, min(self.max_chars, maximum))

    def apply(self, content: str, maximum: int) -> tuple[str, bool, int]:
        effective_max_chars = self.effective_max_chars(maximum)
        if len(content) <= effective_max_chars:
            return content, False, effective_max_chars
        return content[:effective_max_chars], True, effective_max_chars


@dataclass(frozen=True, slots=True)
class KnowledgeBaseDocumentRequest(AgentCliRequest):
    target: KnowledgeBaseDocumentTarget
    bounds: KnowledgeBaseContentBounds = KnowledgeBaseContentBounds()

    @classmethod
    def agent_cli_factory(cls):
        return cls.from_cli_fields

    @classmethod
    def agent_cli_argument_specs(cls) -> tuple[AgentCliArgumentSpec, ...]:
        return tuple(
            spec.to_argument_spec(f.name)
            for owner in (KnowledgeBaseDocumentTarget, KnowledgeBaseContentBounds)
            for f in fields(owner)
            if (spec := f.metadata.get("cli")) is not None
        )

    @classmethod
    def from_cli_fields(
        cls,
        *,
        document_id: str,
        section_id: str | None = None,
        max_chars: int = 12_000,
    ) -> Self:
        resolved_document_id = document_id
        resolved_section_id = section_id
        if resolved_section_id is None and "#" in resolved_document_id:
            resolved_document_id, resolved_section_id = resolved_document_id.split(
                "#", 1
            )
        return cls.from_fields(
            document_id=resolved_document_id,
            section_id=resolved_section_id,
            max_chars=max_chars,
        )

    @classmethod
    def from_fields(
        cls,
        *,
        document_id: str,
        section_id: str | None = None,
        max_chars: int = 12_000,
    ) -> Self:
        return cls(
            target=KnowledgeBaseDocumentTarget(
                document_id=document_id,
                section_id=section_id,
            ),
            bounds=KnowledgeBaseContentBounds(max_chars=max_chars),
        )

    def as_tool_arguments(self) -> JsonObject:
        return {
            **{
                field.name: getattr(
                    self.target,
                    field.name,
                )
                for field in dataclasses.fields(
                    KnowledgeBaseDocumentTarget
                )
            },
            "max_chars": self.bounds.max_chars,
        }


@dataclass(frozen=True, slots=True)
class KnowledgeBaseSearchRequest(AgentCliRequest):
    query: str
    limit: int = 10

    @classmethod
    def agent_cli_factory(cls):
        return cls.from_cli_fields

    @classmethod
    def agent_cli_argument_specs(cls) -> tuple[AgentCliArgumentSpec, ...]:
        return (
            AgentCliArgumentSpec(
                field_name="query",
                positional=True,
                nargs="*",
                help="Case-insensitive text searched across allowlisted knowledge docs.",
            ),
            AgentCliArgumentSpec(
                field_name="query_option",
                flags=("--query",),
                action="append",
                help="Case-insensitive text searched across allowlisted knowledge docs.",
            ),
        )

    @classmethod
    def from_cli_fields(
        cls,
        *,
        query: Sequence[str] = (),
        query_option: Sequence[str] | None = None,
        limit: int = 10,
    ) -> Self:
        query_parts = (*query, *(query_option or ()))
        if not query_parts:
            raise ValueError("knowledge-search requires a query.")
        return cls.from_fields(
            query=" ".join(query_parts),
            limit=limit,
        )

    @classmethod
    def from_fields(
        cls,
        *,
        query: str,
        limit: int = 10,
    ) -> Self:
        return cls(
            query=query,
            limit=limit,
        )

    def as_tool_arguments(self) -> JsonObject:
        return {f.name: getattr(self, f.name) for f in dataclasses.fields(self)}


@dataclass(frozen=True, slots=True, kw_only=True)
class KnowledgeBaseCatalog(AgentResultEnvelope):
    documents: tuple[KnowledgeBaseDocumentSummary, ...] = ()


@dataclass(frozen=True, slots=True, kw_only=True)
class KnowledgeBaseDocument(AgentResultEnvelope):
    document: KnowledgeBaseDocumentSummary | None = None
    sections: tuple[KnowledgeBaseSectionSummary, ...] = ()
    content: str = ""
    selected_section_id: str | None = None
    truncated: bool = False
    max_chars: int = 12_000

    def for_payload_render_payload(self, lines, owner) -> None:
        """Handle payload presence for KnowledgeDocumentRenderer.render_payload."""
        if self.selected_section_id is not None:
            lines.append(f'Selected section: {self.selected_section_id}')
        elif self.sections:
            lines.extend(owner._section_hint_lines(self.sections))

    def resolved_presentation_header(
        self,
        *,
        default_title: str,
        resolve_source_path: Callable[[KnowledgeBaseDocumentSummary], Any],
    ) -> tuple[str, str, Any]:
        """Return ``(title, leading_heading, source_path)`` for display."""
        title = default_title
        source_path = None
        if self.document is not None:
            title = self.document.title
            source_path = resolve_source_path(self.document)
        leading_heading = title
        if self.selected_section_id is not None:
            section = next(
                (
                    candidate
                    for candidate in self.sections
                    if candidate.section_id == self.selected_section_id
                ),
                None,
            )
            if section is not None:
                title = f"{title} / {section.title}"
                leading_heading = section.title
        return (title, leading_heading, source_path)


@dataclass(frozen=True, slots=True)
class KnowledgeBaseSearchHit:
    document: KnowledgeBaseDocumentSummary
    section: KnowledgeBaseSectionSummary | None
    line_number: int | None
    snippet: str
    score: int = 0
    matched_terms: tuple[str, ...] = ()

    def for_hit_from_search_hit(self):
        """Handle hit presence for KnowledgeDocumentSelection.from_search_hit."""
        return None if self.section is None else self.section.section_id

    def section_sort_rank(self) -> int:
        """Order document-level hits ahead of section-scoped hits."""
        return 1 if self.section is not None else 0


@dataclass(frozen=True, slots=True, kw_only=True)
class KnowledgeBaseSearchResult(AgentResultEnvelope):
    query: str
    hits: tuple[KnowledgeBaseSearchHit, ...] = ()
