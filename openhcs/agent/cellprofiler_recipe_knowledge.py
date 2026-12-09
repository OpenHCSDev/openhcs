"""OpenHCS's CellProfiler recipe manifest as a knowledge document.

The official30 benchmark manifest lists CellProfiler pipelines. Projected for
agents, it indexes every case and its modules, and renders a case's public
OpenHCS pipeline on request through the CellProfiler importer.
"""

from __future__ import annotations

import json
import re
from collections.abc import Mapping
from dataclasses import dataclass, replace
from enum import Enum
from functools import lru_cache
from pathlib import Path
from typing import cast

from arraypipe.agent.dto.knowledge import (
    KnowledgeBaseDocumentSummary,
    KnowledgeBaseSectionSummary,
)
from arraypipe.agent.services.knowledge_base_search import KnowledgeBaseSearchQuery
from arraypipe.agent.services.knowledge_document_projection import (
    KnowledgeDocumentProjection,
    ProjectedDocument,
)
from arraypipe.io.pipeline_document import PipelineDocumentCodec
from formbridge.contracts import AgentError
from python_introspect import JsonValue

from openhcs.application.knowledge_layout import OPENHCS_KNOWLEDGE_LAYOUT
from openhcs.agent.cellprofiler_recipe_manifest import (
    CELLPROFILER_RECIPE_PROJECTION,
    ComparisonManifestSnapshot,
)
from openhcs.interop.cellprofiler.parser import CPPipeParser
from openhcs.interop.cellprofiler.pipeline_import import import_cellprofiler_pipeline


class CellProfilerRecipeIssueCode(str, Enum):
    CONVERSION_FAILED = "official30_conversion_failed"
    SOURCE_MISSING = "official30_source_missing"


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



@dataclass(frozen=True)
class CellProfilerRecipeDocument(ProjectedDocument):
    """The recipe index, with each case's source section bound to its case."""

    manifest: ComparisonManifestSnapshot
    projection: _Official30RecipeProjection
    source_cases: tuple[tuple[str, Mapping[str, JsonValue]], ...] = ()

    def with_sections(self, sections) -> CellProfilerRecipeDocument:
        return replace(
            self,
            source_cases=CellProfilerRecipeProjection._source_cases_for_sections(
                self.projection, sections
            ),
        )

    def section_content_lines(self, section):
        for source_section_id, case in self.source_cases:
            if source_section_id == section.section_id:
                return CellProfilerRecipeProjection._source_section_lines(
                    manifest=self.manifest, case=case
                )
        return super().section_content_lines(section)

    def search_score(self, query, section, section_text, score) -> int:
        if CellProfilerRecipeProjection._query_is_specific_to_case(
            query, section, section_text
        ):
            return score
        return max(0, score - 50)


class CellProfilerRecipeProjection(KnowledgeDocumentProjection):
    """Project a CellProfiler recipe manifest into an index of its cases."""

    projection_name = CELLPROFILER_RECIPE_PROJECTION

    @classmethod
    def project(
        cls,
        document: KnowledgeBaseDocumentSummary,
        text: str,
        *,
        source_path: Path,
        repo_root: Path,
    ) -> CellProfilerRecipeDocument:
        manifest = OPENHCS_KNOWLEDGE_LAYOUT.recipe_snapshot_type(repo_root).from_text(
            text, path=source_path, source_root=repo_root
        )
        if manifest is None:
            raise ValueError(
                f"Knowledge document {document.document_id!r} declares the "
                f"{cls.projection_name!r} projection but {source_path} is not a "
                "comparison manifest."
            )
        projection = cls._recipe_projection(document, manifest)
        return CellProfilerRecipeDocument(
            lines=projection.lines, manifest=manifest, projection=projection
        )

    @staticmethod
    def _case_name(case: Mapping[str, JsonValue]) -> str:
        # Names are validated once by the source manifest boundary.
        return cast(str, case["name"])

    @staticmethod
    def _recipe_projection(
        document: KnowledgeBaseDocumentSummary,
        manifest: ComparisonManifestSnapshot,
    ) -> _Official30RecipeProjection:
        cases = cast(tuple[Mapping[str, JsonValue], ...], manifest.cases)
        payload = cast(Mapping[str, JsonValue], manifest.payload)

        _decoded_payload = _Official30ManifestHeader.from_mapping(payload)
        recipe_lines = [
            "Official30 Benchmark Pipeline Recipes",
            "=" * len("Official30 Benchmark Pipeline Recipes"),
            "",
            f"Source manifest: {document.source_path}",
            f"Manifest version: {_decoded_payload.manifest_version}",
            f"Recipe count: {len(cases)}",
            CellProfilerRecipeProjection._mapping_line(
                "Default pipeline params",
                _decoded_payload.default_pipeline_params,
            ),
            CellProfilerRecipeProjection._mapping_line(
                "Path roots",
                _decoded_payload.path_roots,
            ),
            "",
            "Use the case section id with ``knowledge-document "
            f"{document.document_id} --section-id <case>`` "
            "to inspect one recipe without loading the full manifest.",
            "",
            "Case Index",
            "----------",
            "",
        ]
        inventories = CellProfilerRecipeProjection._module_inventories(
            manifest=manifest,
            cases=cases,
        )
        for index, case in enumerate(cases, 1):
            recipe_lines.append(
                CellProfilerRecipeProjection._recipe_line(index, case)
            )

        recipe_lines.extend(
            CellProfilerRecipeProjection._module_usage_lines(inventories)
        )

        inventories_by_case = {
            inventory.case_name: inventory for inventory in inventories
        }
        source_cases_by_heading_line: list[tuple[int, Mapping[str, JsonValue]]] = []
        for case in cases:
            case_name = CellProfilerRecipeProjection._case_name(case)
            inventory = inventories_by_case.get(case_name)
            case_projection = CellProfilerRecipeProjection._case_projection(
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
    def _case_projection(
        case: Mapping[str, JsonValue],
        inventory_lines: tuple[str, ...],
    ) -> _Official30CaseProjection:
        name = CellProfilerRecipeProjection._case_name(case)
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
            lines.append(f"{key}: {CellProfilerRecipeProjection._scalar(case[key])}")
        lines.extend(inventory_lines)
        if "pipeline_params" in case:
            lines.append(
                CellProfilerRecipeProjection._mapping_line(
                    "pipeline_params",
                    case.get("pipeline_params"),
                )
            )
        source_title = CellProfilerRecipeProjection._source_title(name)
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
    def _source_title(case_name: str) -> str:
        return f"{case_name} OpenHCS Python"

    @staticmethod
    def _source_section_lines(
        *,
        manifest: ComparisonManifestSnapshot,
        case: Mapping[str, JsonValue],
    ) -> tuple[tuple[str, ...], AgentError | None]:
        case_name = CellProfilerRecipeProjection._case_name(case)
        title = CellProfilerRecipeProjection._source_title(case_name)
        try:
            cppipe_path = manifest.native_source_path(case)
            dataset_path = manifest.path_resolver.resolve(case, "dataset_path")
        except (KeyError, OSError, TypeError, ValueError) as exc:
            return (), AgentError(
                code=CellProfilerRecipeIssueCode.SOURCE_MISSING.value,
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
                code=CellProfilerRecipeIssueCode.SOURCE_MISSING.value,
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
                code=CellProfilerRecipeIssueCode.CONVERSION_FAILED.value,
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
    def _mapping_line(label: str, value: JsonValue) -> str:
        if not isinstance(value, dict) or not value:
            return f"{label}: <none>"
        return f"{label}: " + ", ".join(
            f"{key}={CellProfilerRecipeProjection._scalar(item)}"
            for key, item in sorted(value.items())
        )

    @staticmethod
    def _scalar(value: JsonValue) -> str:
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
                f"{key}={CellProfilerRecipeProjection._scalar(item)}"
                for key, item in visible_items
            )
            if len(items) > len(visible_items):
                body += f", +{len(items) - len(visible_items)}"
            return f"{{{body}}}"
        if isinstance(value, (list, tuple)):
            visible_values = value[:4]
            body = ", ".join(
                CellProfilerRecipeProjection._scalar(item) for item in visible_values
            )
            if len(value) > len(visible_values):
                body += f", +{len(value) - len(visible_values)}"
            return f"[{body}]"
        return json.dumps(value, sort_keys=True)

    @staticmethod
    def _recipe_line(
        index: int,
        case: Mapping[str, JsonValue],
    ) -> str:
        name = CellProfilerRecipeProjection._case_name(case)
        dataset_id = str(case.get("dataset_id") or "<unknown>")
        cppipe_path = str(case.get("cppipe_path") or "<none>")
        return f"{index}. {name}: dataset={dataset_id} cppipe={cppipe_path}"

    @staticmethod
    def _module_usage_lines(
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
    def _module_inventories(
        *,
        manifest: ComparisonManifestSnapshot,
        cases: tuple[Mapping[str, JsonValue], ...],
    ) -> tuple[_Official30CaseModuleInventory, ...]:
        inventories = []
        for case in cases:
            case_name = CellProfilerRecipeProjection._case_name(case)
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

    @staticmethod
    def _query_is_specific_to_case(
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

    @staticmethod
    def _source_cases_for_sections(
        projection: _Official30RecipeProjection,
        sections: tuple[KnowledgeBaseSectionSummary, ...],
    ) -> tuple[tuple[str, Mapping[str, JsonValue]], ...]:
        sections_by_start_line = {section.span.start_line: section for section in sections}
        source_cases: list[tuple[str, Mapping[str, JsonValue]]] = []
        for heading_line, case in projection.source_cases_by_heading_line:
            section = sections_by_start_line.get(heading_line)
            case_name = CellProfilerRecipeProjection._case_name(case)
            expected_title = CellProfilerRecipeProjection._source_title(case_name)
            if section is None or section.title != expected_title:
                raise ValueError(
                    f"Official30 source section for case {case_name!r} was not "
                    "preserved by the parsed-section authority."
                )
            source_cases.append((section.section_id, case))
        return tuple(source_cases)
