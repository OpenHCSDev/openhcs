"""Lightweight debug view model payloads.

Renderer-independent wire payloads (table, section, model) and the section
and table declaration families, with no imports from the runtime, artifact or
debug-snapshot modules. The concrete declarations, which need those modules,
live in ``openhcs.core.debug.debug_views`` and register into these families, so wire
consumers (agent DTOs, MCP clients) do not pay the runtime import cost. On the
wire a section and a table name their declaration by its registry key.
"""
from __future__ import annotations


import json
from abc import ABC, abstractmethod
from dataclasses import dataclass, fields
from typing import ClassVar, Generic, TypeVar

_SectionRenderT = TypeVar("_SectionRenderT")

from metaclass_registry import AutoRegisterMeta
from python_introspect import JsonValue, to_jsonable


@dataclass(frozen=True, slots=True)
class DebugViewTable:
    """Small table-like payload for debug inspectors."""

    columns: tuple[str, ...]
    rows: tuple[tuple[str, ...], ...]
    projection: str | None = None
    empty_message: str | None = None

    def supports_artifact_actions(self) -> bool:
        """Whether this table's registered projection exposes artifact actions."""
        if self.projection is None:
            return False
        table_declaration = DebugViewTableProjectionDeclarationBase.__registry__[
            self.projection
        ]
        return table_declaration.supports_artifact_actions


class DebugViewSectionRenderer(Generic[_SectionRenderT]):
    """Polymorphic visitor surface implemented by GUI and CLI section renderers."""

    def render_table_section(
        self, section: TableDebugViewSection
    ) -> _SectionRenderT:
        raise NotImplementedError

    def render_text_section(
        self, section: TextDebugViewSection
    ) -> _SectionRenderT:
        raise NotImplementedError


@dataclass(frozen=True)
class DebugViewSection(ABC):
    """One named debug view section (polymorphic wire MemberFamily)."""

    kind: str
    title: str

    @abstractmethod
    def is_empty(self) -> bool:
        """Whether this section carries no rows or text."""

    @abstractmethod
    def item_count(self) -> int:
        """Count of displayable items in this section."""

    @abstractmethod
    def accept_renderer(
        self, renderer: DebugViewSectionRenderer[_SectionRenderT]
    ) -> _SectionRenderT:
        """Dispatch to ``renderer`` according to this section's concrete subtype."""

    def for_snapshot_declaration(
        self, declaration: type[DebugViewSectionDeclarationBase]
    ) -> DebugViewSection | None:
        if self.is_empty():
            return declaration.answer_show_empty_snapshot_section(self)
        return self

    def supports_artifact_actions(self) -> bool:
        return False


@dataclass(frozen=True)
class TableDebugViewSection(DebugViewSection):
    """Debug view section carrying a typed table payload."""

    table: DebugViewTable

    def is_empty(self) -> bool:
        return not self.table.rows

    def item_count(self) -> int:
        return len(self.table.rows)

    def supports_artifact_actions(self) -> bool:
        return self.table.supports_artifact_actions()

    def accept_renderer(
        self, renderer: DebugViewSectionRenderer[_SectionRenderT]
    ) -> _SectionRenderT:
        return renderer.render_table_section(self)


@dataclass(frozen=True)
class TextDebugViewSection(DebugViewSection):
    """Debug view section carrying a plain-text payload."""

    text: str

    def is_empty(self) -> bool:
        return not self.text

    def item_count(self) -> int:
        return int(bool(self.text))

    def accept_renderer(
        self, renderer: DebugViewSectionRenderer[_SectionRenderT]
    ) -> _SectionRenderT:
        return renderer.render_text_section(self)


class DebugViewSectionDeclarationBase(ABC, metaclass=AutoRegisterMeta):
    """One debug inspector section kind; ``name`` is its wire spelling.

    Sections render in registration order.
    """

    __registry_key__ = "name"
    __skip_if_no_key__ = True
    __registry__: ClassVar[dict[str, type[DebugViewSectionDeclarationBase]]] = {}

    name: ClassVar[str | None] = None
    title_words: ClassVar[tuple[str, ...]]
    section_type: ClassVar[type[DebugViewSection]]

    @classmethod
    def default_title(cls) -> str:
        return " ".join(cls.title_words)

    @classmethod
    @abstractmethod
    def payload_for_snapshot(cls, snapshot: object) -> object | None:
        """Build raw payload for ``snapshot`` when this declaration applies."""

    @classmethod
    def section(cls, payload: object) -> DebugViewSection:
        """Wrap a non-empty payload in this declaration's concrete section."""
        assert cls.name is not None
        return cls.section_type(cls.name, cls.default_title(), payload)

    @classmethod
    def section_for_snapshot(cls, snapshot: object) -> DebugViewSection | None:
        """Build a section for ``snapshot`` when this declaration applies."""
        payload = cls.payload_for_snapshot(snapshot)
        if payload is None:
            return None
        return cls.section(payload).for_snapshot_declaration(cls)

    @classmethod
    @abstractmethod
    def empty_message(cls) -> str:
        """Return section-level empty text."""

    @classmethod
    def answer_show_empty_snapshot_section(cls, section: DebugViewSection) -> DebugViewSection | None:
        """Return ``section`` if empty snapshot sections are kept, else ``None``."""
        del section
        return None


class TableDebugViewSectionDeclaration(DebugViewSectionDeclarationBase):
    """Debug section declaration whose payload is a table."""

    section_type = TableDebugViewSection

    @classmethod
    def table_for_snapshot(cls, snapshot: object) -> DebugViewTable | None:
        del snapshot
        return None

    @classmethod
    def payload_for_snapshot(cls, snapshot: object) -> DebugViewTable | None:
        return cls.table_for_snapshot(snapshot)


class TextDebugViewSectionDeclaration(DebugViewSectionDeclarationBase):
    """Debug section declaration whose payload is plain text."""

    section_type = TextDebugViewSection

    @classmethod
    @abstractmethod
    def text_for_snapshot(cls, snapshot: object) -> str | None:
        """Build plain-text section content for ``snapshot``, or ``None``."""

    @classmethod
    def payload_for_snapshot(cls, snapshot: object) -> str | None:
        return cls.text_for_snapshot(snapshot)


class AvailableEmptySection:
    """Section empty-message strategy for absent available values."""

    empty_subject: ClassVar[str]
    empty_verb: ClassVar[str] = "are"

    @classmethod
    def empty_message(cls) -> str:
        return f"No {cls.empty_subject} {cls.empty_verb} available."


class ReportedEmptySection:
    """Section empty-message strategy for absent reported values."""

    empty_subject: ClassVar[str]

    @classmethod
    def empty_message(cls) -> str:
        return f"No {cls.empty_subject} was reported."


class DebugViewTableProjectionDeclarationBase(ABC, metaclass=AutoRegisterMeta):
    """One debug table over a record type; ``name`` is its wire spelling."""

    __registry_key__ = "name"
    __skip_if_no_key__ = True
    __registry__: ClassVar[
        dict[str, type[DebugViewTableProjectionDeclarationBase]]
    ] = {}

    name: ClassVar[str | None] = None
    value_type: ClassVar[type]
    record_type: ClassVar[type | None] = None
    supports_artifact_actions: ClassVar[bool] = False

    @classmethod
    def table_for(cls, values: tuple[object, ...]) -> DebugViewTable:
        record_type = cls.value_type if cls.record_type is None else cls.record_type
        columns = tuple(declared.name for declared in fields(record_type))
        return DebugViewTable(
            columns=columns,
            rows=tuple(
                tuple(
                    debug_view_cell_text(getattr(cls.table_record(value), column))
                    for column in columns
                )
                for value in values
            ),
            projection=cls.name,
            empty_message=cls.empty_message(),
        )

    @classmethod
    def table_record(cls, value: object) -> object:
        return cls.require_value(value)

    @classmethod
    def require_value(cls, value: object) -> object:
        if not isinstance(value, cls.value_type):
            raise TypeError(
                f"{cls.__name__} requires {cls.value_type.__name__}, "
                f"got {type(value).__name__}."
            )
        return value

    @classmethod
    def empty_message(cls) -> str:
        return "No rows are available."


class AvailableEmptyTable:
    """Table empty-message strategy for absent available rows."""

    empty_subject: ClassVar[str]

    @classmethod
    def empty_message(cls) -> str:
        return f"No {cls.empty_subject} are available."


@dataclass(frozen=True, kw_only=True)
class DebugCursorFields:
    """Shared invocation-aware debug cursor coordinates."""

    step_index: int
    step_scope_id: str | None
    group_key: str | None
    invocation_key: str | None
    pattern_group_identity: str | None = None


@dataclass(frozen=True, slots=True)
class DebugViewModel:
    """Renderer-independent debug inspector model."""

    title: str
    sections: tuple[DebugViewSection, ...]


def debug_view_cell_text(value: object) -> str:
    """One table cell: the value's JSON form, rendered as text."""

    return _json_cell_text(to_jsonable(value))


def _json_cell_text(value: JsonValue) -> str:
    if value is None:
        return ""
    if isinstance(value, list):
        return ", ".join(_json_cell_text(item) for item in value)
    if isinstance(value, dict):
        return json.dumps(value, sort_keys=True)
    return str(value)


__all__ = tuple(
    name
    for name, value in tuple(globals().items())
    if isinstance(value, type) and value.__module__ == __name__
)
