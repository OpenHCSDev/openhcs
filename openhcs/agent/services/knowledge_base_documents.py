from __future__ import annotations

import json
import re
from collections.abc import Mapping
from dataclasses import dataclass, field
from enum import Enum
from functools import lru_cache
from pathlib import Path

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
from openhcs.agent.services.knowledge_base_search import (
    _RST_UNDERLINE_LEVELS,
    _is_rst_underline,
)
from openhcs.core.io.pipeline_document import PipelineDocumentCodec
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


def _native_example_source_section(section: KnowledgeBaseSectionSummary) -> bool:
    return section.title.endswith(".py")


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
