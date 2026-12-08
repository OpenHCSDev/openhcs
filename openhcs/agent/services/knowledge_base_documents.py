from __future__ import annotations

import json
import re
from collections.abc import Mapping
from dataclasses import dataclass, field
from enum import Enum
from functools import lru_cache
from pathlib import Path
from typing import ClassVar

from python_introspect import JsonObject, JsonValue

from openhcs.agent.dto.knowledge import (
    KnowledgeBaseDocumentSummary,
    KnowledgeBaseSectionSummary,
    KnowledgeBaseSourceSpan,
)
from openhcs.agent.knowledge_manifest import (
    DEFAULT_KNOWLEDGE_BASE_MANIFEST_PATH,
    KnowledgeBaseManifestField,
    default_repo_root,
)
from openhcs.core.io.pipeline_document import PipelineDocumentCodec
from openhcs.core.io.pipeline_import import PipelineDocumentImporter
from openhcs.interop.cellprofiler.parser import CPPipeParser
from openhcs.interop.cellprofiler.pipeline_import import import_cellprofiler_pipeline

DEFAULT_MAX_DOCUMENT_CHARS = 12_000


MAX_DOCUMENT_CHARS = 50_000


MAX_SEARCH_HITS = 25


class KnowledgeBaseIssueCode(str, Enum):
    DOCUMENT_MISSING = "knowledge_document_missing"
    DOCUMENT_UNKNOWN = "knowledge_document_unknown"
    OFFICIAL30_CONVERSION_FAILED = "official30_conversion_failed"
    OFFICIAL30_SOURCE_MISSING = "official30_source_missing"
    QUERY_EMPTY = "knowledge_query_empty"
    SECTION_UNKNOWN = "knowledge_section_unknown"


@dataclass(frozen=True, slots=True)
class KnowledgeBaseDocumentSpec:
    document: KnowledgeBaseDocumentSummary


@dataclass(frozen=True, slots=True)
class _Official30CaseModuleInventory:
    case_name: str
    cppipe_path: Path | None
    modules: tuple[str, ...]

    @classmethod
    @lru_cache(maxsize=64)
    def from_source(
        cls, case_name: str, cppipe_path: Path, source_mtime_ns: int
    ) -> _Official30CaseModuleInventory:
        """Parse the declared source; cache identity includes its file revision."""
        del source_mtime_ns

        try:
            modules = tuple(
                module.name
                for module in CPPipeParser(cppipe_path).parse()
                if module.enabled
            )
        except (OSError, ValueError, UnicodeDecodeError):
            modules = ()
        return cls(case_name=case_name, cppipe_path=cppipe_path, modules=modules)

    @property
    def unique_modules(self) -> tuple[str, ...]:
        return tuple(dict.fromkeys(self.modules))

    def case_projection_lines(self) -> tuple[str, ...]:
        """Render the inventory's case-projection lines for the official30 catalog."""
        lines: list[str] = []
        if self.modules:
            lines.append("modules: " + ", ".join(self.unique_modules))
        if self.cppipe_path is not None:
            lines.append(f"resolved_cppipe_path: {self.cppipe_path}")
        return tuple(lines)


@dataclass(frozen=True, slots=True)
class _Official30CaseProjection:
    case: Mapping[str, JsonValue]
    lines: tuple[str, ...]
    source_heading_offset: int


@dataclass(frozen=True, slots=True)
class _Official30RecipeProjection:
    lines: tuple[str, ...]
    source_cases_by_heading_line: tuple[tuple[int, Mapping[str, JsonValue]], ...]


@dataclass(frozen=True, slots=True)
class _ExampleSourceFile:
    relative_path: Path
    source_text: str

    @property
    def line_count(self) -> int:
        return len(self.source_text.splitlines())


def load_document_specs_from_manifest(
    manifest_path: Path,
) -> tuple[KnowledgeBaseDocumentSpec, ...]:
    """Load knowledge-base document specs from the source manifest."""
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    if not isinstance(manifest, Mapping):
        raise ValueError("Knowledge-base manifest root must be a JSON object")
    documents = _manifest_sequence(manifest, KnowledgeBaseManifestField.DOCUMENTS)
    specs = tuple(_manifest_document_spec(document) for document in documents)
    if not specs:
        raise ValueError("Knowledge-base manifest must declare at least one document")
    return specs


@lru_cache(maxsize=1)
def default_document_specs() -> tuple[KnowledgeBaseDocumentSpec, ...]:
    """Return the source-backed default knowledge-base document specs."""
    return load_document_specs_from_manifest(
        default_repo_root() / DEFAULT_KNOWLEDGE_BASE_MANIFEST_PATH
    )


def _manifest_document_spec(document: JsonObject) -> KnowledgeBaseDocumentSpec:
    return KnowledgeBaseDocumentSpec(
        KnowledgeBaseDocumentSummary(
            document_id=_manifest_string(
                document,
                KnowledgeBaseManifestField.DOCUMENT_ID,
            ),
            title=_manifest_string(document, KnowledgeBaseManifestField.TITLE),
            summary=_manifest_string(document, KnowledgeBaseManifestField.SUMMARY),
            source_path=_manifest_string(
                document,
                KnowledgeBaseManifestField.SOURCE_PATH,
            ),
            tags=_manifest_string_tuple(document, KnowledgeBaseManifestField.TAGS),
            section_count=_manifest_int(
                document,
                KnowledgeBaseManifestField.SECTION_COUNT,
            ),
        )
    )


def _manifest_value(
    document: JsonObject, field: KnowledgeBaseManifestField
) -> JsonValue:
    if field.value not in document:
        raise ValueError(f"Knowledge-base manifest document missing {field.value!r}")
    return document[field.value]


def _manifest_string(document: JsonObject, field: KnowledgeBaseManifestField) -> str:
    value = _manifest_value(document, field)
    if not isinstance(value, str):
        raise ValueError(
            f"Knowledge-base manifest field {field.value!r} must be a string"
        )
    return value


def _manifest_int(document: JsonObject, field: KnowledgeBaseManifestField) -> int:
    value = _manifest_value(document, field)
    if isinstance(value, bool) or not isinstance(value, int):
        raise ValueError(
            f"Knowledge-base manifest field {field.value!r} must be an integer"
        )
    return value


def _manifest_sequence(
    document: JsonObject,
    field: KnowledgeBaseManifestField,
) -> tuple[JsonObject, ...]:
    value = _manifest_value(document, field)
    if not isinstance(value, list):
        raise ValueError(
            f"Knowledge-base manifest field {field.value!r} must be a list"
        )
    for item in value:
        if not isinstance(item, Mapping):
            raise ValueError(
                f"Knowledge-base manifest field {field.value!r} must contain objects"
            )
    return tuple(value)


def _manifest_string_tuple(
    document: JsonObject,
    field: KnowledgeBaseManifestField,
) -> tuple[str, ...]:
    value = _manifest_value(document, field)
    if not isinstance(value, list):
        raise ValueError(
            f"Knowledge-base manifest field {field.value!r} must be a list"
        )
    for item in value:
        if not isinstance(item, str):
            raise ValueError(
                f"Knowledge-base manifest field {field.value!r} must contain strings"
            )
    return tuple(value)


@dataclass(frozen=True, slots=True)
class KnowledgeBaseSearchQuery:
    raw: str
    normalized: str
    terms: tuple[str, ...]

    STOP_WORDS: ClassVar[tuple[str, ...]] = (
        "a",
        "an",
        "and",
        "are",
        "can",
        "could",
        "do",
        "does",
        "for",
        "have",
        "how",
        "i",
        "in",
        "is",
        "maybe",
        "my",
        "of",
        "or",
        "please",
        "the",
        "to",
        "use",
        "using",
        "want",
        "what",
        "with",
    )

    @classmethod
    def from_text(cls, raw: str) -> KnowledgeBaseSearchQuery:
        normalized = raw.strip().casefold()
        terms = cls._terms_from_normalized_text(normalized)
        return cls(
            raw=raw,
            normalized=normalized,
            terms=terms,
        )

    @classmethod
    def _terms_from_normalized_text(cls, normalized: str) -> tuple[str, ...]:
        terms: list[str] = []
        seen: set[str] = set()
        for term in re.findall(r"[a-z0-9_]+", normalized):
            if term in cls.STOP_WORDS or term in seen:
                continue
            terms.append(term)
            seen.add(term)
        return tuple(terms)

    @property
    def is_empty(self) -> bool:
        return not self.normalized

    def matches_document(self, document: KnowledgeBaseDocumentSummary) -> bool:
        if document.matches_query(self.normalized):
            return True
        return self.matches_text(
            " ".join(
                (
                    document.document_id,
                    document.title,
                    document.summary,
                    " ".join(document.tags),
                )
            )
        )

    def matches_text(self, text: str) -> bool:
        return self.score_text(text)[0] > 0

    def score_text(self, text: str) -> tuple[int, tuple[str, ...]]:
        normalized_text = text.casefold()
        exact_match = bool(self.normalized and self.normalized in normalized_text)
        matched_terms = self.matched_terms(text)
        if exact_match:
            return 1_000 + len(matched_terms), matched_terms
        if not matched_terms:
            return 0, ()
        score = len(matched_terms) * 10
        if len(matched_terms) == len(self.terms):
            score += 250
        return score, matched_terms

    def matched_terms(self, text: str) -> tuple[str, ...]:
        normalized_text = text.casefold()
        if self.normalized in normalized_text:
            return self.terms
        if not self.terms:
            return ()
        return tuple(
            term
            for term in self.terms
            if any(variant in normalized_text for variant in self._term_variants(term))
        )

    @staticmethod
    def _term_variants(term: str) -> tuple[str, ...]:
        variants = [term]
        if len(term) > 4 and term.endswith("ies"):
            variants.append(f"{term[:-3]}y")
        if len(term) > 3 and term.endswith("s"):
            variants.append(term[:-1])
        return tuple(dict.fromkeys(variants))

    def first_matching_line(
        self,
        lines: tuple[str, ...],
        start_line: int,
    ) -> int | None:
        best_index: int | None = None
        best_score = 0
        for index, line in enumerate(lines):
            score, _ = self.score_text(line)
            if score > best_score:
                best_score = score
                best_index = index
        if best_index is None:
            return None
        return start_line + best_index

    def snippet(self, lines: tuple[str, ...]) -> str:
        scored_lines = tuple(
            (self.score_text(line)[0], line.strip()) for line in lines if line.strip()
        )
        for _, line in sorted(scored_lines, key=lambda item: item[0], reverse=True):
            if line:
                return line[:240]
        for line in lines:
            stripped = line.strip()
            if stripped:
                return stripped[:240]
        return ""


@dataclass(frozen=True)
class _Official30ManifestHeader:
    manifest_version: JsonValue = "<unknown>"
    default_pipeline_params: JsonValue = None
    path_roots: JsonValue = None

    @classmethod
    def from_mapping(cls, payload: Mapping[str, JsonValue]) -> _Official30ManifestHeader:
        return cls(
            manifest_version=payload.get("manifest_version", "<unknown>"),
            default_pipeline_params=payload.get("default_pipeline_params"),
            path_roots=payload.get("path_roots"),
        )


_MARKDOWN_HEADING_RE = re.compile(r"^(#{1,6})\s+(.+?)\s*#*\s*$")


_RST_UNDERLINE_LEVELS = {
    "=": 1,
    "-": 2,
    "~": 3,
    "^": 4,
    '"': 5,
    "'": 6,
}


def _official30_public_source(
    cppipe_path: str,
    source_root: str,
) -> str:
    """Convert and render one manifest-resolved official30 case on demand."""

    pipeline_steps, pipeline_config = import_cellprofiler_pipeline(
        Path(cppipe_path),
        source_root=Path(source_root),
    )

    return PipelineDocumentCodec.render(
        PipelineDocumentCodec.from_values(
            pipeline_config=pipeline_config,
            pipeline_steps=pipeline_steps,
        )
    )


def _native_example_source_files(
    lines: tuple[str, ...],
    repo_root: Path,
) -> tuple[_ExampleSourceFile, ...]:
    source_paths = tuple(
        dict.fromkeys(
            _native_example_python_paths(
                _native_example_source_references(lines),
                repo_root,
            )
        )
    )
    source_files: list[_ExampleSourceFile] = []
    for source_path in source_paths:
        try:
            source_text = source_path.read_text(encoding="utf-8")
        except (OSError, UnicodeDecodeError):
            continue
        source_files.append(
            _ExampleSourceFile(
                relative_path=source_path.relative_to(repo_root),
                source_text=source_text,
            )
        )
    return tuple(source_files)


def _native_example_source_section(section: KnowledgeBaseSectionSummary) -> bool:
    return section.title.endswith(".py")


def _native_example_query_is_specific_to_source(
    query: KnowledgeBaseSearchQuery,
) -> bool:
    source_terms = {
        "benchmark",
        "code",
        "example",
        "examples",
        "functionstep",
        "pipeline_steps",
        "preset",
        "presets",
        "py",
        "python",
        "source",
    }
    return any(term in source_terms or "_" in term for term in query.terms)


def _native_example_source_references(lines: tuple[str, ...]) -> tuple[str, ...]:
    section_lines = _rst_section_body_lines(lines, "Native OpenHCS Examples")
    references: list[str] = []
    for line in section_lines:
        for match in re.finditer(r"``([^`]+)``", line):
            value = match.group(1)
            if value.endswith("/") or value.endswith(".py"):
                references.append(value)
    return tuple(references)


def _native_example_python_paths(
    references: tuple[str, ...],
    repo_root: Path,
) -> tuple[Path, ...]:
    paths: list[Path] = []
    for reference in references:
        source_path = _repo_relative_path(repo_root, reference)
        if source_path is None:
            continue
        if source_path.is_dir():
            paths.extend(
                candidate
                for candidate in sorted(source_path.glob("*.py"))
                if candidate.name != "__init__.py"
            )
        elif source_path.is_file() and source_path.suffix == PipelineDocumentImporter.suffix:
            paths.append(source_path)
    return tuple(paths)


def _repo_relative_path(repo_root: Path, raw_path: str) -> Path | None:
    path = Path(raw_path)
    if path.is_absolute():
        return None
    resolved_path = (repo_root / path).resolve()
    if not resolved_path.is_relative_to(repo_root):
        return None
    return resolved_path


def _rst_section_body_lines(
    lines: tuple[str, ...],
    title: str,
) -> tuple[str, ...]:
    for index in range(len(lines) - 1):
        if lines[index].strip() != title:
            continue
        underline = lines[index + 1].strip()
        if not _is_rst_underline(underline, title):
            continue
        section_level = _RST_UNDERLINE_LEVELS[next(iter(set(underline)))]
        body_start = index + 2
        body_end = len(lines)
        for candidate_index in range(body_start, len(lines) - 1):
            candidate_title = lines[candidate_index].strip()
            candidate_underline = lines[candidate_index + 1].strip()
            if not candidate_title:
                continue
            if not _is_rst_underline(candidate_underline, candidate_title):
                continue
            candidate_level = _RST_UNDERLINE_LEVELS[
                next(iter(set(candidate_underline)))
            ]
            if candidate_level <= section_level:
                body_end = candidate_index
                break
        return lines[body_start:body_end]
    return ()


def _is_rst_underline(underline: str, title: str) -> bool:
    underline_chars = set(underline)
    if len(underline_chars) != 1:
        return False
    marker = next(iter(underline_chars))
    return marker in _RST_UNDERLINE_LEVELS and len(underline) >= len(title)


def _parse_sections(lines: tuple[str, ...]) -> tuple[KnowledgeBaseSectionSummary, ...]:
    sections = _parse_markdown_sections(lines)
    if not sections:
        sections = _parse_rst_sections(lines)
    return KnowledgeBaseSectionHierarchy(
        sections=sections,
        line_count=len(lines),
    ).with_end_lines()


def _parse_markdown_sections(
    lines: tuple[str, ...],
) -> tuple[KnowledgeBaseSectionSummary, ...]:
    sections: list[KnowledgeBaseSectionSummary] = []
    id_authority = UniqueSectionIdAuthority()
    for line_number, line in enumerate(lines, start=1):
        match = _MARKDOWN_HEADING_RE.match(line)
        if match is None:
            continue
        title = match.group(2).strip()
        sections.append(
            KnowledgeBaseSectionSummary(
                section_id=id_authority.next(title, line_number),
                title=title,
                level=len(match.group(1)),
                span=KnowledgeBaseSourceSpan(
                    start_line=line_number,
                    end_line=line_number,
                ),
            )
        )
    return tuple(sections)


def _parse_rst_sections(
    lines: tuple[str, ...],
) -> tuple[KnowledgeBaseSectionSummary, ...]:
    sections: list[KnowledgeBaseSectionSummary] = []
    id_authority = UniqueSectionIdAuthority()
    for index in range(len(lines) - 1):
        title = lines[index].strip()
        underline = lines[index + 1].strip()
        if not title:
            continue
        if not _is_rst_underline(underline, title):
            continue
        marker = next(iter(set(underline)))
        line_number = index + 1
        sections.append(
            KnowledgeBaseSectionSummary(
                section_id=id_authority.next(title, line_number),
                title=title,
                level=_RST_UNDERLINE_LEVELS[marker],
                span=KnowledgeBaseSourceSpan(
                    start_line=line_number,
                    end_line=line_number,
                ),
            )
        )
    return tuple(sections)


@dataclass(frozen=True, slots=True)
class KnowledgeBaseSectionHierarchy:
    sections: tuple[KnowledgeBaseSectionSummary, ...]
    line_count: int

    def with_end_lines(self) -> tuple[KnowledgeBaseSectionSummary, ...]:
        completed: list[KnowledgeBaseSectionSummary] = []
        for index, section in enumerate(self.sections):
            next_start_line = self.line_count + 1
            for candidate in self.sections[index + 1 :]:
                if candidate.level <= section.level:
                    next_start_line = candidate.span.start_line
                    break
            completed.append(
                section.with_span(section.span.close_before(next_start_line))
            )
        return tuple(completed)


@dataclass(slots=True)
class UniqueSectionIdAuthority:
    used_ids: set[str] = field(default_factory=set)

    def next(self, title: str, line_number: int) -> str:
        section_id = re.sub(r"[^a-z0-9]+", "-", title.casefold()).strip("-")
        if not section_id:
            section_id = f"section-{line_number}"
        if section_id in self.used_ids:
            section_id = f"{section_id}-{line_number}"
        self.used_ids.add(section_id)
        return section_id
