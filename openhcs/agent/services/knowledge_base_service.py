"""Source-backed documentation knowledge base for OpenHCS agents."""

from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path

from arraypipe.agent.dto.common import SCHEMA_VERSION
from arraypipe.agent.dto.knowledge import (
    KnowledgeBaseCatalog,
    KnowledgeBaseContentBounds,
    KnowledgeBaseDocument,
    KnowledgeBaseDocumentRequest,
    KnowledgeBaseDocumentSourceProjection,
    KnowledgeBaseDocumentSummary,
    KnowledgeBaseSearchHit,
    KnowledgeBaseSearchRequest,
    KnowledgeBaseSearchResult,
    KnowledgeBaseSectionSummary,
)
from formbridge.contracts import AgentError, AgentWarning

from arraypipe.application import Application
from openhcs.agent.services.knowledge_base_documents import (
    MAX_DOCUMENT_CHARS,
    MAX_SEARCH_HITS,
    KnowledgeBaseDocumentSpec,
    KnowledgeBaseIssueCode,
    _parse_sections,
    default_document_specs,
)
from openhcs.agent.services.knowledge_base_search import KnowledgeBaseSearchQuery
from openhcs.agent.services.knowledge_document_projection import ProjectedDocument


@dataclass(frozen=True, slots=True)
class _ParsedDocument:
    spec: KnowledgeBaseDocumentSpec
    source_path: Path
    text: str
    lines: tuple[str, ...]
    sections: tuple[KnowledgeBaseSectionSummary, ...]
    projected: ProjectedDocument

    def source_projection(
        self, repo_root: Path
    ) -> KnowledgeBaseDocumentSourceProjection:
        return KnowledgeBaseDocumentSourceProjection(
            source_path=self.source_path.relative_to(repo_root).as_posix(),
            section_count=len(self.sections),
        )

    def search_lines_for_section(self, section_index: int) -> tuple[str, ...]:
        section = self.sections[section_index]
        next_heading_line = (
            self.sections[section_index + 1].span.start_line
            if section_index + 1 < len(self.sections)
            else section.span.end_line + 1
        )
        return self.lines[
            section.span.start_line - 1 : max(section.span.start_line, next_heading_line - 1)
        ]



class KnowledgeBaseService:
    """Read-only OpenHCS documentation surface for agents."""

    def __init__(
        self,
        *,
        repo_root: Path | None = None,
        document_specs: tuple[KnowledgeBaseDocumentSpec, ...] | None = None,
    ) -> None:
        self._repo_root = (
            repo_root or Application.active().knowledge_layout.repo_root()
        ).resolve()
        document_specs = document_specs or default_document_specs()
        self._document_specs = document_specs
        self._specs_by_id = {spec.document.document_id: spec for spec in document_specs}
        if len(self._specs_by_id) != len(document_specs):
            raise ValueError("Duplicate knowledge-base document id")
        source_paths = {spec.document.source_path for spec in document_specs}
        if len(source_paths) != len(document_specs):
            raise ValueError("Duplicate knowledge-base document source path")

    @classmethod
    def default_source_paths(cls) -> tuple[Path, ...]:
        repo_root = Application.active().knowledge_layout.repo_root()
        return tuple(
            path
            for path in (
                cls.resolve_source_path(repo_root, spec.document)
                for spec in default_document_specs()
            )
        )

    def list_documents(self) -> KnowledgeBaseCatalog:
        parsed_documents = self._existing_parsed_documents()
        return KnowledgeBaseCatalog(
            schema_version=SCHEMA_VERSION,
            documents=tuple(
                self._document_summary(parsed) for parsed in parsed_documents
            ),
            warnings=self._missing_document_warnings(),
        )

    def document_source_path(
        self,
        document: KnowledgeBaseDocumentSummary,
    ) -> Path:
        """Return the validated source path owned by one catalog document."""
        spec = self._specs_by_id.get(document.document_id)
        if spec is None:
            raise ValueError(
                f"Unknown knowledge-base document {document.document_id!r}."
            )
        return self._source_path(spec)

    def get_document(
        self,
        request: KnowledgeBaseDocumentRequest,
    ) -> KnowledgeBaseDocument:
        target = request.target
        bounds = request.bounds
        document_id = target.document_id
        spec = self._specs_by_id.get(document_id)
        if spec is None:
            return self._document_error(
                KnowledgeBaseIssueCode.DOCUMENT_UNKNOWN,
                f"Unknown knowledge-base document {document_id!r}.",
                hint=f"Known documents: {', '.join(self._specs_by_id)}",
                bounds=bounds,
            )

        source_path = self._source_path(spec)
        if not source_path.is_file():
            return self._document_error(
                KnowledgeBaseIssueCode.DOCUMENT_MISSING,
                f"Knowledge-base document {document_id!r} is not present on disk.",
                path=spec.document.source_path,
                bounds=bounds,
            )

        parsed = self._parse_document(spec)
        selected_lines = self._document_content_lines(parsed)
        section_id = target.section_id
        if section_id is not None:
            section = target.find_section(parsed.sections)
            if section is None:
                return KnowledgeBaseDocument(
                    schema_version=SCHEMA_VERSION,
                    document=self._document_summary(parsed),
                    sections=parsed.sections,
                    content="",
                    selected_section_id=section_id,
                    truncated=False,
                    max_chars=bounds.effective_max_chars(MAX_DOCUMENT_CHARS),
                    errors=(
                        AgentError(
                            code=KnowledgeBaseIssueCode.SECTION_UNKNOWN.value,
                            message=(
                                f"Unknown section {section_id!r} in knowledge-base "
                                f"document {document_id!r}."
                            ),
                            hint=(
                                "Use openhcs_get_knowledge_document without "
                                "section_id to inspect available sections."
                            ),
                        ),
                    ),
                )
            selected_lines, selection_error = self._selected_section_content_lines(
                parsed,
                section,
            )
            if selection_error is not None:
                return KnowledgeBaseDocument(
                    schema_version=SCHEMA_VERSION,
                    document=self._document_summary(parsed),
                    sections=parsed.sections,
                    content="",
                    selected_section_id=section_id,
                    truncated=False,
                    max_chars=bounds.effective_max_chars(MAX_DOCUMENT_CHARS),
                    errors=(selection_error,),
                )

        content, truncated, effective_max_chars = bounds.apply(
            "\n".join(selected_lines),
            MAX_DOCUMENT_CHARS,
        )
        return KnowledgeBaseDocument(
            schema_version=SCHEMA_VERSION,
            document=self._document_summary(parsed),
            sections=parsed.sections,
            content=content,
            selected_section_id=section_id,
            truncated=truncated,
            max_chars=effective_max_chars,
        )

    def _document_content_lines(self, parsed: _ParsedDocument) -> tuple[str, ...]:
        return parsed.lines

    def _selected_section_content_lines(
        self,
        parsed: _ParsedDocument,
        section: KnowledgeBaseSectionSummary,
    ) -> tuple[tuple[str, ...], AgentError | None]:
        return parsed.projected.section_content_lines(section)

    def search(self, request: KnowledgeBaseSearchRequest) -> KnowledgeBaseSearchResult:
        query = KnowledgeBaseSearchQuery.from_text(request.query)
        if query.is_empty:
            return KnowledgeBaseSearchResult(
                schema_version=SCHEMA_VERSION,
                query=request.query,
                hits=(),
                errors=(
                    AgentError(
                        code=KnowledgeBaseIssueCode.QUERY_EMPTY.value,
                        message="Knowledge-base search query must not be empty.",
                    ),
                ),
            )

        hit_limit = max(1, min(request.limit, MAX_SEARCH_HITS))
        ranked_hits: list[tuple[int, int, KnowledgeBaseSearchHit]] = []
        parsed_documents = self._existing_parsed_documents()
        for document_index, parsed in enumerate(parsed_documents):
            spec = parsed.spec
            summary = self._document_summary(parsed)

            document_text = " ".join(
                (
                    spec.document.document_id,
                    spec.document.title,
                    spec.document.summary,
                    " ".join(spec.document.tags),
                )
            )
            score, matched_terms = query.score_text(document_text)
            if score:
                ranked_hits.append(
                    (
                        score,
                        document_index * 1_000,
                        KnowledgeBaseSearchHit(
                            document=summary,
                            section=None,
                            line_number=None,
                            snippet=spec.document.summary,
                            score=score,
                            matched_terms=matched_terms,
                        ),
                    )
                )

        for document_index, parsed in enumerate(parsed_documents):
            spec = parsed.spec
            summary = self._document_summary(parsed)
            for section_index, section in enumerate(parsed.sections):
                if section.level == 1:
                    continue
                section_lines = parsed.search_lines_for_section(section_index)
                section_text = "\n".join(section_lines)
                title_score, title_terms = query.score_text(section.title)
                text_score, text_terms = query.score_text(section_text)
                score = title_score + text_score
                score = parsed.projected.search_score(query, section, section_text, score)
                if not score:
                    continue
                matched_terms = tuple(dict.fromkeys((*title_terms, *text_terms)))
                ranked_hits.append(
                    (
                        score,
                        document_index * 1_000 + section_index + 1,
                        KnowledgeBaseSearchHit(
                            document=summary,
                            section=section,
                            line_number=query.first_matching_line(
                                section_lines,
                                section.span.start_line,
                            ),
                            snippet=query.snippet(section_lines),
                            score=score,
                            matched_terms=matched_terms,
                        ),
                    )
                )

        hits = tuple(
            hit
            for _, _, hit in sorted(
                ranked_hits,
                key=lambda item: (
                    -item[0],
                    item[2].section_sort_rank(),
                    item[1],
                ),
            )[:hit_limit]
        )

        return KnowledgeBaseSearchResult(
            schema_version=SCHEMA_VERSION,
            query=request.query,
            hits=hits,
            warnings=self._missing_document_warnings(),
        )

    def _source_path(self, spec: KnowledgeBaseDocumentSpec) -> Path:
        return self.resolve_source_path(self._repo_root, spec.document)

    @staticmethod
    def resolve_source_path(
        repo_root: Path,
        document: KnowledgeBaseDocumentSummary,
    ) -> Path:
        relative_path = Path(document.source_path)
        if relative_path.is_absolute():
            raise ValueError(
                f"Knowledge-base document path must be relative: {document.source_path}"
            )
        resolved_path = (repo_root / relative_path).resolve()
        if not resolved_path.is_relative_to(repo_root):
            raise ValueError(
                f"Knowledge-base document path escapes repository root: {document.source_path}"
            )
        return resolved_path

    def _parse_document(self, spec: KnowledgeBaseDocumentSpec) -> _ParsedDocument:
        source_path = self._source_path(spec)
        text = source_path.read_text(encoding="utf-8")
        projected = spec.projection.project(
            spec.document, text, source_path=source_path, repo_root=self._repo_root
        )
        sections = _parse_sections(projected.lines)
        projected = projected.with_sections(sections)
        return _ParsedDocument(
            spec=spec,
            source_path=source_path,
            text=text,
            lines=projected.lines,
            sections=sections,
            projected=projected,
        )

    def _existing_parsed_documents(self) -> tuple[_ParsedDocument, ...]:
        parsed_documents: list[_ParsedDocument] = []
        for spec in self._document_specs:
            if self._source_path(spec).is_file():
                parsed_documents.append(self._parse_document(spec))
        return tuple(parsed_documents)

    def _missing_document_warnings(self) -> tuple[AgentWarning, ...]:
        warnings: list[AgentWarning] = []
        for spec in self._document_specs:
            if self._source_path(spec).is_file():
                continue
            warnings.append(
                AgentWarning(
                    code=KnowledgeBaseIssueCode.DOCUMENT_MISSING.value,
                    message=(
                        "Allowlisted knowledge-base document "
                        f"{spec.document.document_id!r} is not present on disk."
                    ),
                    hint=spec.document.source_path,
                )
            )
        return tuple(warnings)

    def _document_summary(
        self,
        parsed: _ParsedDocument,
    ) -> KnowledgeBaseDocumentSummary:
        return parsed.spec.document.with_source_projection(
            parsed.source_projection(self._repo_root)
        )

    def _document_error(
        self,
        code: KnowledgeBaseIssueCode,
        message: str,
        *,
        hint: str | None = None,
        path: str | None = None,
        bounds: KnowledgeBaseContentBounds,
    ) -> KnowledgeBaseDocument:
        return KnowledgeBaseDocument(
            schema_version=SCHEMA_VERSION,
            document=None,
            sections=(),
            content="",
            selected_section_id=None,
            truncated=False,
            max_chars=bounds.effective_max_chars(MAX_DOCUMENT_CHARS),
            errors=(
                AgentError(
                    code=code.value,
                    message=message,
                    hint=hint,
                    path=path,
                ),
            ),
        )
