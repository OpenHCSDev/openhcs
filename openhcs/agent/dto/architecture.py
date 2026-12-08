"""Architecture projection DTOs for OpenHCS agent integrations."""

from __future__ import annotations

from dataclasses import dataclass

from openhcs.agent.dto.functions import ImportPathRef


@dataclass(frozen=True)
class InternalApiSymbolIdentity:
    """Shared nominal identity for an internal OpenHCS API symbol."""

    symbol_id: str
    title: str
    role: str


@dataclass(frozen=True, slots=True)
class InternalApiSymbol(ImportPathRef, InternalApiSymbolIdentity):
    symbol_kind: str
    signature: str | None
    doc_summary: str | None
    source_path: str | None
    line_number: int | None

    def for_payload_render_payload_2(self, lines) -> None:
        """Handle payload presence for InternalSymbolRenderer.render_payload."""
        if self.doc_summary is not None:
            lines.append(f'Doc: {self.doc_summary}')

    def for_symbol_source_text(self, source) -> str:
        """Handle symbol presence for InternalSymbolPresentation.source_text."""
        if self.line_number is None:
            return source
        return f'{source}:{self.line_number}'


@dataclass(frozen=True, slots=True)
class ArchitectureTopicSummary:
    topic_id: str
    title: str
    summary: str


@dataclass(frozen=True, slots=True)
class ArchitectureTopicPage:
    schema_version: str
    topics: tuple[ArchitectureTopicSummary, ...]


@dataclass(frozen=True, slots=True, kw_only=True)
class ArchitectureTopic(ArchitectureTopicSummary):
    schema_version: str
    concepts: tuple[str, ...]
    cellprofiler_translation_notes: tuple[str, ...]
    internal_symbols: tuple[InternalApiSymbol, ...]
