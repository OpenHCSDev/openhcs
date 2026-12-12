"""Knowledge, architecture, and function renderers for the MCP dev client."""

from __future__ import annotations

from typing import ClassVar

from arraypipe.agent.dto.knowledge import (
    KnowledgeBaseCatalog,
    KnowledgeBaseDocument,
    KnowledgeBaseDocumentSummary,
    KnowledgeBaseSearchHit,
    KnowledgeBaseSearchResult,
    KnowledgeBaseSectionSummary,
)

from arraypipe.agent.dto.architecture import (
    ArchitectureTopic,
    ArchitectureTopicPage,
    ArchitectureTopicSummary,
    InternalApiSymbol,
)
from openhcs.mcp.dev_client_render_options import (
    CatalogRenderOptions,
    McpDevOutputRenderOptions,
)
from openhcs.mcp.dev_client_rendering import McpDevOutputRenderer


class KnowledgeCatalogRenderer(McpDevOutputRenderer):
    """Compact renderer for knowledge-base document catalogs."""

    output_contract = KnowledgeBaseCatalog
    render_options_type = CatalogRenderOptions
    unavailable_summary = "Knowledge documents: unavailable"

    @classmethod
    def render_payload(
        cls, payload: KnowledgeBaseCatalog, options: CatalogRenderOptions
    ) -> str:
        documents, visible_documents = options.select(
            payload.documents,
            lambda document: " ".join(
                (document.document_id, document.title, document.summary, *document.tags)
            ),
        )
        lines = [
            "Knowledge documents: "
            f"matched={len(documents)} shown={len(visible_documents)}",
            *options.filter_lines(),
        ]
        if visible_documents:
            lines.append("Documents:")
            lines.extend(cls._document_line(document) for document in visible_documents)
        if len(visible_documents) < len(documents):
            lines.append(
                f"...<truncated {len(documents) - len(visible_documents)} documents>"
            )
        return "\n".join(lines)

    @classmethod
    def _document_line(cls, document: KnowledgeBaseDocumentSummary) -> str:
        tag_text = ",".join(document.tags[:6])
        if len(document.tags) > 6:
            tag_text += f",+{len(document.tags) - 6}"
        return (
            f"- {document.document_id}: title={cls.quoted(document.title)} "
            f"sections={document.section_count} path={document.source_path} "
            f"tags={tag_text}"
        )


class KnowledgeSearchRenderer(McpDevOutputRenderer):
    """Compact renderer for knowledge search hits."""

    output_contract = KnowledgeBaseSearchResult
    unavailable_summary = "Knowledge search: unavailable"

    @classmethod
    def render_payload(
        cls, payload: KnowledgeBaseSearchResult, options: McpDevOutputRenderOptions
    ) -> str:
        lines = [
            f"Knowledge search: query={cls.quoted(payload.query)} "
            f"hits={len(payload.hits)}"
        ]
        if payload.hits:
            lines.append("Hits:")
            for hit in payload.hits:
                lines.extend(cls._hit_lines(hit))
        return "\n".join(lines)

    @classmethod
    def _hit_lines(cls, hit: KnowledgeBaseSearchHit) -> list[str]:
        section = hit.section
        lines = [
            f"- {hit.document.document_id}"
            f"#{cls.text(None if section is None else section.section_id)}: "
            f"score={hit.score} line={cls.text(hit.line_number)} "
            f"title={cls.quoted(None if section is None else section.title)} "
            f"terms={cls.sequence_text(hit.matched_terms)}"
        ]
        if hit.snippet:
            lines.append(f"  {hit.snippet}")
        return lines


class KnowledgeDocumentRenderer(McpDevOutputRenderer):
    """Compact renderer for one knowledge-base document or section."""

    output_contract = KnowledgeBaseDocument
    unavailable_summary = "Knowledge document: unavailable"

    MAX_SECTION_HINTS: ClassVar[int] = 12

    @classmethod
    def render_payload(
        cls, payload: KnowledgeBaseDocument, options: McpDevOutputRenderOptions
    ) -> str:
        document = payload.document
        lines = [
            "Knowledge document: "
            f"id={cls.text(None if document is None else document.document_id)} "
            f"title={cls.quoted(None if document is None else document.title)} "
            f"path={cls.text(None if document is None else document.source_path)} "
            f"sections={len(payload.sections)} max_chars={payload.max_chars}"
        ]
        payload.for_payload_render_payload(lines, cls)
        lines.append("Content:")
        lines.append(payload.content)
        if payload.truncated:
            lines.append(
                "Content truncated; rerun with a larger --max-chars or a narrower "
                "--section-id."
            )
        return "\n".join(lines)

    @classmethod
    def _section_hint_lines(
        cls,
        sections: tuple[KnowledgeBaseSectionSummary, ...],
    ) -> list[str]:
        lines = ["Sections:"]
        visible_sections = sections[: cls.MAX_SECTION_HINTS]
        for section in visible_sections:
            if section.title and section.title != section.section_id:
                lines.append(f"- {section.section_id}: {section.title}")
            else:
                lines.append(f"- {section.section_id}")
        omitted_count = len(sections) - len(visible_sections)
        if omitted_count > 0:
            lines.append(f"- ... {omitted_count} more sections")
        return lines


class ArchitectureCatalogRenderer(McpDevOutputRenderer):
    """Compact renderer for architecture topic catalogs."""

    output_contract = ArchitectureTopicPage
    render_options_type = CatalogRenderOptions
    unavailable_summary = "Architecture topics: unavailable"

    @classmethod
    def render_payload(
        cls, payload: ArchitectureTopicPage, options: CatalogRenderOptions
    ) -> str:
        topics, visible_topics = options.select(
            payload.topics,
            lambda topic: " ".join((topic.topic_id, topic.title, topic.summary)),
        )
        lines = [
            f"Architecture topics: matched={len(topics)} shown={len(visible_topics)}",
            *options.filter_lines(),
        ]
        if visible_topics:
            lines.append("Topics:")
            lines.extend(cls._topic_line(topic) for topic in visible_topics)
        if len(visible_topics) < len(topics):
            lines.append(f"...<truncated {len(topics) - len(visible_topics)} topics>")
        return "\n".join(lines)

    @classmethod
    def _topic_line(cls, topic: ArchitectureTopicSummary) -> str:
        return (
            f"- {topic.topic_id}: title={cls.quoted(topic.title)} "
            f"summary={cls.quoted(topic.summary)}"
        )


class InternalSymbolPresentation(McpDevOutputRenderer):
    """Source location text shared by symbol presentations."""

    @classmethod
    def source_text(cls, symbol: InternalApiSymbol) -> str:
        source = cls.text(symbol.source_path)
        return symbol.for_symbol_source_text(source)


class ArchitectureTopicRenderer(InternalSymbolPresentation):
    """Compact renderer for one source-backed architecture topic."""

    output_contract = ArchitectureTopic
    unavailable_summary = "Architecture topic: unavailable"

    @classmethod
    def render_payload(
        cls, payload: ArchitectureTopic, options: McpDevOutputRenderOptions
    ) -> str:
        lines = [
            "Architecture topic: "
            f"id={payload.topic_id} title={cls.quoted(payload.title)} "
            f"concepts={len(payload.concepts)} "
            f"symbols={len(payload.internal_symbols)}"
        ]
        if payload.summary:
            lines.append(f"Summary: {payload.summary}")
        if payload.concepts:
            lines.append("Concepts:")
            lines.extend(f"- {concept}" for concept in payload.concepts)
        if payload.application_translation_notes:
            lines.append("Application translation notes:")
            lines.extend(f"- {note}" for note in payload.application_translation_notes)
        if payload.internal_symbols:
            lines.append("Internal symbols:")
            for symbol in payload.internal_symbols:
                lines.append(
                    f"- {symbol.symbol_id}: {symbol.title} "
                    f"kind={symbol.symbol_kind} import={symbol.import_path} "
                    f"source={cls.source_text(symbol)}"
                )
                if symbol.role:
                    lines.append(f"  role={symbol.role}")
        return "\n".join(lines)


class InternalSymbolRenderer(InternalSymbolPresentation):
    """Compact renderer for one internal architecture symbol."""

    output_contract = InternalApiSymbol
    unavailable_summary = "Internal symbol: unavailable"

    @classmethod
    def render_payload(
        cls, payload: InternalApiSymbol, options: McpDevOutputRenderOptions
    ) -> str:
        lines = [
            "Internal symbol: "
            f"id={payload.symbol_id} title={cls.quoted(payload.title)} "
            f"kind={payload.symbol_kind}",
            f"Import: {payload.import_path}",
            f"Source: {cls.source_text(payload)}",
        ]
        if payload.signature:
            lines.append(f"Signature: {payload.signature}")
        if payload.role:
            lines.append(f"Role: {payload.role}")
        payload.append_doc_summary_line(lines)
        return "\n".join(lines)
