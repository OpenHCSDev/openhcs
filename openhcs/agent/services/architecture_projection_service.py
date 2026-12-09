"""Read-only architecture projection backed by real OpenHCS symbols."""

from __future__ import annotations

import inspect
from abc import ABC, abstractmethod
from collections.abc import Callable
from dataclasses import dataclass
from difflib import get_close_matches
from pathlib import Path
from typing import ClassVar, TypeAlias

from arraypipe.agent.dto.common import SCHEMA_VERSION
from arraypipe.agent.exceptions import AgentErrorHintAgentFacingErrorMixin
from metaclass_registry import AutoRegisterMeta

from openhcs.agent.dto.architecture import (
    ArchitectureTopic,
    ArchitectureTopicPage,
    ArchitectureTopicSummary,
    InternalApiSymbol,
    InternalApiSymbolIdentity,
)

InspectableSymbol: TypeAlias = Callable | type


@dataclass(frozen=True)
class InternalApiSymbolSpec(InternalApiSymbolIdentity):
    symbol: InspectableSymbol
    source_symbol: InspectableSymbol | None = None

    def project(self) -> InternalApiSymbol:
        source_location = _source_location(self.symbol_source_authority())
        return InternalApiSymbol(
            symbol_id=self.symbol_id,
            title=self.title,
            role=self.role,
            import_path=_import_path(self.symbol),
            symbol_kind=_symbol_kind(self.symbol),
            signature=_signature(self.symbol),
            doc_summary=_doc_summary(self.symbol),
            source_path=source_location.source_path,
            line_number=source_location.line_number,
        )

    def symbol_source_authority(self) -> InspectableSymbol:
        return self.source_symbol or self.symbol


class ArchitectureTopicProjection(ABC, metaclass=AutoRegisterMeta):
    """Nominal owner for one source-backed architecture topic."""

    __registry_key__ = "topic_id"
    __skip_if_no_key__ = True

    topic_id: ClassVar[str | None] = None
    title: ClassVar[str]
    summary: ClassVar[str]
    concepts_text: ClassVar[tuple[str, ...]] = ()
    cellprofiler_translation_notes_text: ClassVar[tuple[str, ...]] = ()

    @classmethod
    def projection_types(cls) -> tuple[type[ArchitectureTopicProjection], ...]:
        return tuple(cls.__registry__.values())

    @classmethod
    def projection_instances(cls) -> tuple[ArchitectureTopicProjection, ...]:
        return tuple(projection_type() for projection_type in cls.projection_types())

    @classmethod
    def for_topic_id(cls, topic_id: str) -> ArchitectureTopicProjection:
        normalized = topic_id.casefold()
        for projection in cls.projection_instances():
            if normalized == projection.required_topic_id().casefold():
                return projection
        known = ", ".join(
            projection.required_topic_id() for projection in cls.projection_instances()
        )
        raise ValueError(
            f"Unknown architecture topic {topic_id!r}. Known topics: {known}"
        )

    def summary_dto(self) -> ArchitectureTopicSummary:
        return ArchitectureTopicSummary(
            topic_id=self.required_topic_id(),
            title=self.title,
            summary=self.summary,
        )

    def topic(self) -> ArchitectureTopic:
        return ArchitectureTopic(
            schema_version=SCHEMA_VERSION,
            topic_id=self.required_topic_id(),
            title=self.title,
            summary=self.summary,
            concepts=self.concepts_text,
            cellprofiler_translation_notes=self.cellprofiler_translation_notes_text,
            internal_symbols=tuple(spec.project() for spec in self.symbol_specs()),
        )

    def required_topic_id(self) -> str:
        if self.topic_id is None:
            raise ValueError(f"{type(self).__name__} is missing topic_id")
        return self.topic_id

    @abstractmethod
    def symbol_specs(self) -> tuple[InternalApiSymbolSpec, ...]:
        raise NotImplementedError


class ArchitectureProjectionService:
    """Expose architecture facts without exposing live internal method calls."""

    def list_topics(self) -> ArchitectureTopicPage:
        return ArchitectureTopicPage(
            schema_version=SCHEMA_VERSION,
            topics=tuple(
                projection.summary_dto()
                for projection in ArchitectureTopicProjection.projection_instances()
            ),
        )

    def explain_topic(self, topic_id: str) -> ArchitectureTopic:
        projection = ArchitectureTopicProjection.for_topic_id(topic_id)
        return projection.topic()

    def describe_internal_symbol(self, symbol_id: str) -> InternalApiSymbol:
        curated_specs: list[tuple[str, InternalApiSymbolSpec]] = []
        for projection in ArchitectureTopicProjection.projection_instances():
            for spec in projection.symbol_specs():
                curated_specs.append((projection.required_topic_id(), spec))
                if spec.symbol_id == symbol_id:
                    return spec.project()
        raise ArchitectureSymbolNotCuratedError(
            symbol_id,
            tuple(curated_specs),
        )


class ArchitectureSymbolNotCuratedError(
    AgentErrorHintAgentFacingErrorMixin,
    ValueError,
):
    """A requested identifier is absent from the curated architecture surface."""

    agent_error_code = "architecture_symbol_not_curated"

    def __init__(
        self,
        symbol_id: str,
        curated_specs: tuple[tuple[str, InternalApiSymbolSpec], ...],
    ) -> None:
        topic_by_symbol_id = {
            spec.symbol_id: topic_id for topic_id, spec in curated_specs
        }
        closest_ids = get_close_matches(
            symbol_id,
            tuple(topic_by_symbol_id),
            n=3,
            cutoff=0.55,
        )
        suggestion = ""
        if closest_ids:
            formatted = ", ".join(
                f"{candidate!r} (topic_id={topic_by_symbol_id[candidate]!r})"
                for candidate in closest_ids
            )
            suggestion = f" Closest curated symbol_id(s): {formatted}."
        self._agent_error_hint = (
            "Call openhcs_list_architecture_topics to discover the curated topics, "
            "then call openhcs_explain_architecture with a returned topic_id to "
            f"inspect its symbol_ids.{suggestion}"
        )
        super().__init__(
            f"{symbol_id!r} is not a symbol_id in OpenHCS's curated architecture "
            "namespace. Arbitrary Python import paths are not accepted."
        )


@dataclass(frozen=True)
class SourceLocation:
    source_path: str
    line_number: int


def _source_location(symbol: InspectableSymbol) -> SourceLocation:
    path = inspect.getsourcefile(symbol)
    if path is None:
        raise ValueError(
            f"Architecture symbol has no source file: {_import_path(symbol)}"
        )
    _lines, line_number = inspect.getsourcelines(symbol)
    return SourceLocation(
        source_path=_repo_relative_path(Path(path)),
        line_number=line_number,
    )


def _repo_relative_path(path: Path) -> str:
    repo_root = Path(__file__).resolve().parents[3]
    return str(path.resolve().relative_to(repo_root))


def _import_path(symbol: InspectableSymbol) -> str:
    return f"{symbol.__module__}.{symbol.__qualname__}"


def _symbol_kind(symbol: InspectableSymbol) -> str:
    if inspect.isclass(symbol):
        return "class"
    if inspect.isfunction(symbol):
        return "function"
    return "callable"


def _signature(symbol: InspectableSymbol) -> str:
    return str(inspect.signature(symbol))


def _doc_summary(symbol: InspectableSymbol) -> str | None:
    doc = inspect.getdoc(symbol)
    if doc is None:
        return None
    for line in doc.splitlines():
        stripped = line.strip()
        if stripped:
            return stripped
    return None
