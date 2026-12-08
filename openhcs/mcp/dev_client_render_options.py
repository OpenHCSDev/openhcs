from __future__ import annotations

import argparse
from abc import ABC
from collections.abc import Callable, Sequence
from dataclasses import dataclass
from typing import ClassVar, TypeVar

from metaclass_registry import AutoRegisterMeta

from formbridge.bridge.dto import UiActionCatalog, UiActionSummary
from formbridge.contracts import AgentWarning
from openhcs.agent.dto.authoring import AuthoringContextRequest

DEFAULT_CODE_DOCUMENT_MAX_CHARS = 2_000


PresentationValue = TypeVar("PresentationValue")


class WidgetTreeOutputFormat(ABC, metaclass=AutoRegisterMeta):
    """CLI presentation format for widget-tree command output.

    Each format is a subclass; ``name`` is its ``--output`` spelling.
    """

    __registry_key__ = "name"
    __skip_if_no_key__ = True

    name: ClassVar[str | None] = None
    is_json: ClassVar[bool]
    """The command prints the JSON payload instead of rendering it."""
    default_max_nodes: ClassVar[int]
    shows_whole_tree: ClassVar[bool]
    """The request includes the nested tree and non-actionable branches."""

    @staticmethod
    def named(name: str) -> type[WidgetTreeOutputFormat]:
        return WidgetTreeOutputFormat.__registry__[name]

    @classmethod
    def answer_shows_whole_tree(cls, args: argparse.Namespace):
        """Answer shows_whole_tree branch on openhcs.mcp.dev_client_rendering.WidgetTreeOutputFormat."""
        return False


class JsonWidgetTree(WidgetTreeOutputFormat):
    name = "json"
    is_json = True
    default_max_nodes = 40
    shows_whole_tree = False

    @classmethod
    def answer_shows_whole_tree(cls, args: argparse.Namespace):
        return not args.include_non_actionable


class OutlineWidgetTree(WidgetTreeOutputFormat):
    name = "outline"
    is_json = False
    default_max_nodes = 800
    shows_whole_tree = True


@dataclass(frozen=True, slots=True)
class McpDevOutputRenderOptions:
    """Typed presentation options for an output-contract renderer.

    Each options type declares its own CLI flags and reads them back; the
    dataclass defaults are the options used when a generic ``call`` renders.
    """

    @classmethod
    def configure_cli_parser(cls, parser: argparse.ArgumentParser) -> None:
        """Declare renderer-owned CLI presentation options."""
        del parser

    @classmethod
    def from_cli_args(cls, args: argparse.Namespace) -> McpDevOutputRenderOptions:
        """Construct renderer options from its declared CLI arguments."""
        del args
        return cls()


@dataclass(frozen=True, slots=True)
class AuthoringContextRenderOptions(McpDevOutputRenderOptions):
    max_chars: int = AuthoringContextRequest().max_chars

    @classmethod
    def configure_cli_parser(cls, parser: argparse.ArgumentParser) -> None:
        parser.add_argument("--max-chars", type=int, default=cls().max_chars)

    @classmethod
    def from_cli_args(cls, args: argparse.Namespace) -> AuthoringContextRenderOptions:
        return cls(max_chars=args.max_chars)


@dataclass(frozen=True, slots=True)
class CodeDocumentRenderOptions(McpDevOutputRenderOptions):
    include_source: bool = True
    max_source_chars: int = DEFAULT_CODE_DOCUMENT_MAX_CHARS

    @classmethod
    def configure_cli_parser(cls, parser: argparse.ArgumentParser) -> None:
        parser.add_argument(
            "--no-source",
            action="store_true",
            help="Only render document metadata, revision, and snapshot information.",
        )
        parser.add_argument(
            "--max-source-chars",
            type=int,
            default=cls().max_source_chars,
        )

    @classmethod
    def from_cli_args(cls, args: argparse.Namespace) -> CodeDocumentRenderOptions:
        return cls(
            include_source=not args.no_source,
            max_source_chars=args.max_source_chars,
        )

    def source_text(self, source: str) -> str:
        """One bounded source-text policy shared by all source presentations."""
        if self.max_source_chars < 0:
            raise ValueError("max_source_chars must be nonnegative.")
        if len(source) <= self.max_source_chars:
            return source
        return (
            source[: self.max_source_chars]
            + f"\n...<truncated {len(source) - self.max_source_chars} chars>"
        )


@dataclass(frozen=True, slots=True)
class UiActionCatalogRenderOptions(McpDevOutputRenderOptions):
    widget_id: str | None = None

    @classmethod
    def configure_cli_parser(cls, parser: argparse.ArgumentParser) -> None:
        parser.add_argument(
            "widget_id",
            nargs="?",
            help="Optional widget id filter, for example plate_manager.",
        )

    @classmethod
    def from_cli_args(cls, args: argparse.Namespace) -> UiActionCatalogRenderOptions:
        return cls(widget_id=args.widget_id)

    def for_options_presented_warnings(self, warnings, payload: UiActionCatalog, owner) -> tuple[AgentWarning, ...]:
        """Handle options presence for UiActionCatalogRenderer.presented_warnings."""
        if self.widget_id is None:
            return warnings
        terms = {self.widget_id.lower()}
        for action in owner._selected_actions(payload, self):
            terms.update((action.identity.widget_id.lower(), action.identity.action_id.lower()))
        terms.discard('')
        return tuple((warning for warning in warnings if any((term in f"{warning.code} {warning.message} {warning.hint or ''}".lower() for term in terms))))

    def header_line(self, action_count: int) -> str:
        """Render the action-catalog header including any widget filter."""
        header = f"UI actions: count={action_count}"
        return header if self.widget_id is None else f"{header} widget={self.widget_id}"

    def append_empty_action_notice(self, lines: list[str]) -> None:
        """Append guidance when no semantic actions match the active widget filter."""
        if self.widget_id is not None:
            lines.append(
                "No semantic actions matched this widget. "
                f"Use widget-tree {self.widget_id} for generic widget action paths."
            )

    def for_options_selected_actions(self, payload: UiActionCatalog) -> tuple[UiActionSummary, ...]:
        """Handle options presence for UiActionCatalogRenderer._selected_actions."""
        if self.widget_id is None:
            return payload.actions
        return tuple((action for action in payload.actions if action.identity.widget_id == self.widget_id))


@dataclass(frozen=True, slots=True)
class ViewerImageSampleRenderOptions(McpDevOutputRenderOptions):
    include_array_values_requested: bool | None = None

    @classmethod
    def from_cli_args(
        cls, args: argparse.Namespace
    ) -> ViewerImageSampleRenderOptions:
        return cls(include_array_values_requested=args.include_array_values)


@dataclass(frozen=True, slots=True)
class CatalogRenderOptions(McpDevOutputRenderOptions):
    contains: str | None = None
    limit: int = 20

    @classmethod
    def configure_cli_parser(cls, parser: argparse.ArgumentParser) -> None:
        parser.add_argument(
            "--contains",
            help="Show only catalog entries containing this text.",
        )
        parser.add_argument(
            "--limit",
            type=int,
            default=cls().limit,
            help="Maximum catalog entries shown in compact output.",
        )

    @classmethod
    def from_cli_args(cls, args: argparse.Namespace) -> CatalogRenderOptions:
        return cls(contains=args.contains, limit=args.limit)

    def select(
        self,
        entries: Sequence[PresentationValue],
        entry_text: Callable[[PresentationValue], str],
    ) -> tuple[tuple[PresentationValue, ...], tuple[PresentationValue, ...]]:
        """Return (matched, shown) entries for the ``--contains``/``--limit`` filter."""
        matched = tuple(entries)
        if self.contains:
            needle = self.contains.casefold()
            matched = tuple(
                entry for entry in matched if needle in entry_text(entry).casefold()
            )
        return matched, matched[: max(self.limit, 0)]

    def filter_lines(self) -> tuple[str, ...]:
        return (f"Filter: contains={self.contains}",) if self.contains else ()


@dataclass(frozen=True, slots=True)
class WidgetTreeRenderOptions(McpDevOutputRenderOptions):
    outline_root_class: str | None = None
    include_technical_widgets: bool = False

    @classmethod
    def configure_cli_parser(cls, parser: argparse.ArgumentParser) -> None:
        parser.add_argument(
            "--outline-root-class",
            help="When rendering outline output, start at the first node with this Qt class.",
        )
        parser.add_argument(
            "--include-technical-widgets",
            action="store_true",
            help="Include Qt infrastructure nodes such as scrollbars in outline output.",
        )

    @classmethod
    def from_cli_args(cls, args: argparse.Namespace) -> WidgetTreeRenderOptions:
        return cls(
            outline_root_class=args.outline_root_class,
            include_technical_widgets=args.include_technical_widgets,
        )

    def resolve_outline_root(
        self,
        root: object,
        renderer: object,
    ) -> tuple[object | None, str | None]:
        """Select the requested outline root node, or return a missing-class notice."""
        if self.outline_root_class is None:
            return root, None
        matched = renderer._first_node_with_class(root, self.outline_root_class)
        if matched is None:
            return None, f'Tree: <no node with class "{self.outline_root_class}">'
        return matched, None
