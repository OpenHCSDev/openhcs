"""Source-backed documentation knowledge base for OpenHCS agents."""

from __future__ import annotations

import re
import json
from collections.abc import Mapping
from dataclasses import dataclass
from pathlib import Path
from typing import cast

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

from openhcs.agent.knowledge_manifest import (
    comparison_manifest_type_for_root,
    default_repo_root,
    python_source_root,
)
from openhcs.agent.knowledge_manifest_schema import ComparisonManifestSnapshot
from formbridge.contracts import AgentError, AgentWarning
from openhcs.agent.services.knowledge_base_documents import (
    MAX_DOCUMENT_CHARS,
    MAX_SEARCH_HITS,
    KnowledgeBaseDocumentSpec,
    KnowledgeBaseIssueCode,
    _native_example_source_section,
    _official30_public_source,
    _Official30CaseModuleInventory,
    _Official30CaseProjection,
    _Official30ManifestHeader,
    _Official30RecipeProjection,
    _parse_sections,
    default_document_specs,
)
from python_introspect import JsonValue
from openhcs.agent.services.config_reference_service import (
    expand_config_reference_directives,
)
from openhcs.agent.services.knowledge_base_search import (
    KnowledgeBaseSearchQuery,
    _native_example_query_is_specific_to_source,
    _native_example_source_files,
)


@dataclass(frozen=True, slots=True)
class _ParsedDocument:
    spec: KnowledgeBaseDocumentSpec
    source_path: Path
    text: str
    lines: tuple[str, ...]
    sections: tuple[KnowledgeBaseSectionSummary, ...]
    official30_source_cases: tuple[tuple[str, Mapping[str, JsonValue]], ...] = ()
    official30_manifest: ComparisonManifestSnapshot | None = None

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

    def official30_source_case(
        self,
        section_id: str,
    ) -> Mapping[str, JsonValue] | None:
        for source_section_id, case in self.official30_source_cases:
            if source_section_id == section_id:
                return case
        return None

    def for_parsed_search(self, query, section, section_text, score, owner: KnowledgeBaseService):
        """Handle parsed presence for KnowledgeBaseService.search."""
        if self.official30_manifest is not None and (not owner._official30_query_is_specific_to_case(query, section, section_text)):
            return max(0, score - 50)
        return score

    def for_parsed_selected_section_content_lines(self, owner: KnowledgeBaseService, source_case) -> tuple[tuple[str, ...], AgentError | None]:
        """Handle parsed presence for KnowledgeBaseService._selected_section_content_lines."""
        if self.official30_manifest is None:
            raise ValueError('Official30 source case has no owning manifest.')
        return owner._official30_source_section_lines(manifest=self.official30_manifest, case=source_case)


class KnowledgeBaseService:
    """Read-only OpenHCS documentation surface for agents."""

    def __init__(
        self,
        *,
        repo_root: Path | None = None,
        document_specs: tuple[KnowledgeBaseDocumentSpec, ...] | None = None,
    ) -> None:
        self._repo_root = (repo_root or default_repo_root()).resolve()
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
        repo_root = default_repo_root()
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
        source_case = parsed.official30_source_case(section.section_id)
        if source_case is None:
            return section.span.line_slice(parsed.lines), None
        return parsed.for_parsed_selected_section_content_lines(self, source_case)

    @staticmethod
    def _display_lines(
        spec: KnowledgeBaseDocumentSpec,
        lines: tuple[str, ...],
        *,
        repo_root: Path,
    ) -> tuple[str, ...]:
        lines = expand_config_reference_directives(lines)
        if spec.document.document_id == "openhcs_example_corpus_map":
            return (
                *lines,
                *KnowledgeBaseService._native_example_source_projection_lines(
                    lines,
                    repo_root,
                ),
            )
        return lines

    @staticmethod
    def _native_example_source_projection_lines(
        lines: tuple[str, ...],
        repo_root: Path,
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
            "Generated from the Python paths declared in the Native OpenHCS "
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

    @staticmethod
    def _official30_case_name(case: Mapping[str, JsonValue]) -> str:
        # Names are validated once by the source manifest boundary.
        return cast(str, case["name"])

    @staticmethod
    def _official30_recipe_projection(
        spec: KnowledgeBaseDocumentSpec,
        manifest: ComparisonManifestSnapshot,
    ) -> _Official30RecipeProjection:
        cases = cast(tuple[Mapping[str, JsonValue], ...], manifest.cases)
        payload = cast(Mapping[str, JsonValue], manifest.payload)

        _decoded_payload = _Official30ManifestHeader.from_mapping(payload)
        recipe_lines = [
            "Official30 Benchmark Pipeline Recipes",
            "=" * len("Official30 Benchmark Pipeline Recipes"),
            "",
            f"Source manifest: {spec.document.source_path}",
            f"Manifest version: {_decoded_payload.manifest_version}",
            f"Recipe count: {len(cases)}",
            KnowledgeBaseService._official30_mapping_line(
                "Default pipeline params",
                _decoded_payload.default_pipeline_params,
            ),
            KnowledgeBaseService._official30_mapping_line(
                "Path roots",
                _decoded_payload.path_roots,
            ),
            "",
            "Use the case section id with ``knowledge-document "
            f"{spec.document.document_id} --section-id <case>`` "
            "to inspect one recipe without loading the full manifest.",
            "",
            "Case Index",
            "----------",
            "",
        ]
        inventories = KnowledgeBaseService._official30_module_inventories(
            manifest=manifest,
            cases=cases,
        )
        for index, case in enumerate(cases, 1):
            recipe_lines.append(
                KnowledgeBaseService._official30_recipe_line(index, case)
            )

        recipe_lines.extend(
            KnowledgeBaseService._official30_module_usage_lines(inventories)
        )

        inventories_by_case = {
            inventory.case_name: inventory for inventory in inventories
        }
        source_cases_by_heading_line: list[tuple[int, Mapping[str, JsonValue]]] = []
        for case in cases:
            case_name = KnowledgeBaseService._official30_case_name(case)
            inventory = inventories_by_case.get(case_name)
            case_projection = KnowledgeBaseService._official30_case_projection(
                case,
                () if inventory is None else inventory.case_projection_lines(),
            )
            source_cases_by_heading_line.append(
                (
                    len(recipe_lines) + case_projection.source_heading_offset + 1,
                    case_projection.case,
                )
            )
            recipe_lines.extend(case_projection.lines)
        return _Official30RecipeProjection(
            lines=tuple(recipe_lines),
            source_cases_by_heading_line=tuple(source_cases_by_heading_line),
        )

    @staticmethod
    def _official30_case_projection(
        case: Mapping[str, JsonValue],
        inventory_lines: tuple[str, ...],
    ) -> _Official30CaseProjection:
        name = KnowledgeBaseService._official30_case_name(case)
        lines = [
            "",
            name,
            "~" * len(name),
            "",
        ]
        for key in (
            "dataset_id",
            "dataset_path",
            "dataset_path_root",
            "cppipe_path",
            "cppipe_path_root",
            "microscope_type",
            "assay_category",
            "module_category",
            "cellprofiler_timeout_seconds",
            "value_only",
        ):
            if key not in case:
                continue
            lines.append(f"{key}: {KnowledgeBaseService._official30_scalar(case[key])}")
        lines.extend(inventory_lines)
        if "pipeline_params" in case:
            lines.append(
                KnowledgeBaseService._official30_mapping_line(
                    "pipeline_params",
                    case.get("pipeline_params"),
                )
            )
        source_title = KnowledgeBaseService._official30_source_title(name)
        source_heading_offset = len(lines) + 1
        lines.extend(
            (
                "",
                source_title,
                "^" * len(source_title),
                "",
                "Generated only when this exact section is requested. The source "
                "contains the public ``pipeline_config`` and ``pipeline_steps`` "
                "declarations produced from this manifest case.",
            )
        )
        return _Official30CaseProjection(
            case=case,
            lines=tuple(lines),
            source_heading_offset=source_heading_offset,
        )

    @staticmethod
    def _official30_source_title(case_name: str) -> str:
        return f"{case_name} OpenHCS Python"

    @staticmethod
    def _official30_source_section_lines(
        *,
        manifest: ComparisonManifestSnapshot,
        case: Mapping[str, JsonValue],
    ) -> tuple[tuple[str, ...], AgentError | None]:
        case_name = KnowledgeBaseService._official30_case_name(case)
        title = KnowledgeBaseService._official30_source_title(case_name)
        try:
            cppipe_path = manifest.native_source_path(case)
            dataset_path = manifest.path_resolver.resolve(case, "dataset_path")
        except (KeyError, OSError, TypeError, ValueError) as exc:
            return (), AgentError(
                code=KnowledgeBaseIssueCode.OFFICIAL30_SOURCE_MISSING.value,
                message=(
                    f"Official30 case {case_name!r} has no resolvable source path: "
                    f"{exc}"
                ),
                hint=(
                    "Inspect the manifest path roots and configure the declared "
                    "CellProfiler example or benchmark dataset cache."
                ),
            )

        if not cppipe_path.is_file():
            return (), AgentError(
                code=KnowledgeBaseIssueCode.OFFICIAL30_SOURCE_MISSING.value,
                message=(
                    f"Official30 case {case_name!r} cannot be converted because "
                    "its manifest-resolved .cppipe source is absent."
                ),
                hint=(
                    "Materialize the benchmark manifest roots, then request this "
                    "section again. Raw .cppipe text is not returned as a fallback."
                ),
                path=str(cppipe_path),
            )

        try:
            source = _official30_public_source(
                str(cppipe_path),
                str(dataset_path),
            )
        except (OSError, LookupError, RuntimeError, TypeError, ValueError) as exc:
            return (), AgentError(
                code=KnowledgeBaseIssueCode.OFFICIAL30_CONVERSION_FAILED.value,
                message=(
                    f"Official30 case {case_name!r} failed public OpenHCS "
                    f"conversion: {type(exc).__name__}: {exc}"
                ),
                hint=(
                    "The canonical CellProfiler importer must return public "
                    "PipelineConfig and FunctionStep declarations for this case."
                ),
                path=str(cppipe_path),
            )

        return (
            (
                title,
                "^" * len(title),
                "",
                "Generated lazily from the manifest-resolved CellProfiler source "
                "through the canonical public importer. No generated copy is stored "
                "in the repository.",
                "",
                ".. code-block:: python",
                "",
                *(f"   {line}" if line else "" for line in source.splitlines()),
            ),
            None,
        )

    @staticmethod
    def _official30_mapping_line(label: str, value: JsonValue) -> str:
        if not isinstance(value, dict) or not value:
            return f"{label}: <none>"
        return f"{label}: " + ", ".join(
            f"{key}={KnowledgeBaseService._official30_scalar(item)}"
            for key, item in sorted(value.items())
        )

    @staticmethod
    def _official30_scalar(value: JsonValue) -> str:
        if isinstance(value, bool):
            return "true" if value else "false"
        if value is None:
            return "<none>"
        if isinstance(value, (int, float, str)):
            return str(value)
        if isinstance(value, dict):
            items = tuple(sorted(value.items()))
            visible_items = items[:4]
            body = ", ".join(
                f"{key}={KnowledgeBaseService._official30_scalar(item)}"
                for key, item in visible_items
            )
            if len(items) > len(visible_items):
                body += f", +{len(items) - len(visible_items)}"
            return f"{{{body}}}"
        if isinstance(value, (list, tuple)):
            visible_items = value[:4]
            body = ", ".join(
                KnowledgeBaseService._official30_scalar(item) for item in visible_items
            )
            if len(value) > len(visible_items):
                body += f", +{len(value) - len(visible_items)}"
            return f"[{body}]"
        return json.dumps(value, sort_keys=True)

    @staticmethod
    def _official30_recipe_line(
        index: int,
        case: Mapping[str, JsonValue],
    ) -> str:
        name = KnowledgeBaseService._official30_case_name(case)
        dataset_id = str(case.get("dataset_id") or "<unknown>")
        cppipe_path = str(case.get("cppipe_path") or "<none>")
        return f"{index}. {name}: dataset={dataset_id} cppipe={cppipe_path}"

    @staticmethod
    def _official30_module_usage_lines(
        inventories: tuple[_Official30CaseModuleInventory, ...],
    ) -> tuple[str, ...]:
        lines = [
            "",
            "Module Usage Index",
            "------------------",
            "",
            "Derived from the official30 manifest's resolved .cppipe paths. "
            "The benchmark manifest acquisition layer can materialize missing "
            "CellProfiler examples and tutorial datasets into the configured "
            "cache roots.",
            "",
        ]
        cases_by_module: dict[str, list[str]] = {}
        for inventory in inventories:
            if inventory.modules:
                for module_name in inventory.unique_modules:
                    cases_by_module.setdefault(module_name, []).append(
                        inventory.case_name
                    )
                lines.append(
                    f"{inventory.case_name}: module_count={len(inventory.modules)} "
                    f"modules={', '.join(inventory.unique_modules)}"
                )
            else:
                lines.append(
                    f"{inventory.case_name}: module inventory unavailable; "
                    "materialize the benchmark manifest roots and retry."
                )

        lines.extend(("", "Module To Case Lookup", "^^^^^^^^^^^^^^^^^^^^", ""))
        for module_name, case_names in sorted(cases_by_module.items()):
            lines.append(f"{module_name}: cases={', '.join(case_names)}")
        return tuple(lines)

    @staticmethod
    def _official30_module_inventories(
        *,
        manifest: ComparisonManifestSnapshot,
        cases: tuple[Mapping[str, JsonValue], ...],
    ) -> tuple[_Official30CaseModuleInventory, ...]:
        inventories = []
        for case in cases:
            case_name = KnowledgeBaseService._official30_case_name(case)
            try:
                path = manifest.native_source_path(case)
                inventory = _Official30CaseModuleInventory.from_source(
                    case_name, path, path.stat().st_mtime_ns
                )
            except (
                ImportError,
                KeyError,
                OSError,
                TypeError,
                ValueError,
                UnicodeDecodeError,
            ):
                inventory = _Official30CaseModuleInventory(
                    case_name=case_name, cppipe_path=None, modules=()
                )
            inventories.append(inventory)
        return tuple(inventories)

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
                score = parsed.for_parsed_search(query, section, section_text, score, self)
                if (
                    spec.document.document_id == "openhcs_example_corpus_map"
                    and _native_example_source_section(section)
                    and not _native_example_query_is_specific_to_source(query)
                ):
                    score = max(0, score - 80)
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

    @staticmethod
    def _official30_query_is_specific_to_case(
        query: KnowledgeBaseSearchQuery,
        section: KnowledgeBaseSectionSummary,
        section_text: str,
    ) -> bool:
        recipe_terms = {
            "cellprofiler",
            "example",
            "examples",
            "official30",
            "module",
            "modules",
            "recipe",
            "recipes",
            "benchmark",
            "cppipe",
            "manifest",
        }
        if any(term in recipe_terms for term in query.terms):
            return True
        if section.section_id == "module-usage-index":
            case_names = frozenset(
                match.group(1)
                for match in re.finditer(
                    r"^([A-Za-z0-9_]+): module_count=",
                    section_text,
                    flags=re.MULTILINE,
                )
            )
            module_terms: set[str] = set()
            for match in re.finditer(
                r"^([A-Za-z][A-Za-z0-9]+): cases=(.+)$",
                section_text,
                flags=re.MULTILINE,
            ):
                module_case_names = frozenset(
                    item.strip() for item in match.group(2).split(",") if item.strip()
                )
                if case_names and module_case_names == case_names:
                    continue
                module_terms.add(match.group(1).casefold())
            return any(term in module_terms for term in query.terms)
        return any(term == section.section_id for term in query.terms)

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
        source_lines = tuple(text.splitlines())
        official30_projection: _Official30RecipeProjection | None = None
        official30_manifest = comparison_manifest_type_for_root(
            self._repo_root
        ).from_text(text, path=source_path, source_root=self._repo_root)
        if official30_manifest is None:
            lines = self._display_lines(
                spec,
                source_lines,
                repo_root=self._repo_root,
            )
        else:
            official30_projection = self._official30_recipe_projection(
                spec,
                official30_manifest,
            )
            lines = official30_projection.lines
        sections = _parse_sections(lines)
        official30_source_cases = (
            self._official30_source_cases_for_sections(
                official30_projection,
                sections,
            )
            if official30_projection is not None
            else ()
        )
        return _ParsedDocument(
            spec=spec,
            source_path=source_path,
            text=text,
            lines=lines,
            sections=sections,
            official30_source_cases=official30_source_cases,
            official30_manifest=official30_manifest,
        )

    @staticmethod
    def _official30_source_cases_for_sections(
        projection: _Official30RecipeProjection,
        sections: tuple[KnowledgeBaseSectionSummary, ...],
    ) -> tuple[tuple[str, Mapping[str, JsonValue]], ...]:
        sections_by_start_line = {section.span.start_line: section for section in sections}
        source_cases: list[tuple[str, Mapping[str, JsonValue]]] = []
        for heading_line, case in projection.source_cases_by_heading_line:
            section = sections_by_start_line.get(heading_line)
            case_name = KnowledgeBaseService._official30_case_name(case)
            expected_title = KnowledgeBaseService._official30_source_title(case_name)
            if section is None or section.title != expected_title:
                raise ValueError(
                    f"Official30 source section for case {case_name!r} was not "
                    "preserved by the parsed-section authority."
                )
            source_cases.append((section.section_id, case))
        return tuple(source_cases)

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
