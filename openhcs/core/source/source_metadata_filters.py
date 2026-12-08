from __future__ import annotations

import re
from abc import ABC, abstractmethod
from dataclasses import dataclass
from typing import Annotated, ClassVar, TypeVar

from metaclass_registry import AutoRegisterMeta
from python_introspect import RegisteredClassChoices

SourceBindingValue = TypeVar("SourceBindingValue")


class MetadataSource(ABC, metaclass=AutoRegisterMeta):
    """Which text of a source path metadata extraction rules search."""

    __registry_key__ = "name"
    __skip_if_no_key__ = True
    __registry__: ClassVar[dict[str, type[MetadataSource]]] = {}

    name: ClassVar[str | None] = None
    """Spelling in forms and on the wire."""

    @staticmethod
    @abstractmethod
    def texts(file_path: str) -> tuple[str, ...]:
        """The texts a rule's pattern is searched in, in order."""


class SourceFilterSubject(ABC, metaclass=AutoRegisterMeta):
    """Which part of a source path one filter clause inspects."""

    __registry_key__ = "name"
    __skip_if_no_key__ = True
    __registry__: ClassVar[dict[str, type[SourceFilterSubject]]] = {}

    name: ClassVar[str | None] = None
    """Spelling in forms and on the wire."""

    @staticmethod
    @abstractmethod
    def text_of(file_path: str) -> str:
        """The text of ``file_path`` this subject names."""

    @classmethod
    def cellprofiler_shorthand_clause(
        cls,
        normalized_operator: str,
        *,
        negated: bool,
    ) -> object | None:
        """Return a shorthand filter clause when this subject declares one."""
        del normalized_operator, negated
        return None


class SourceFilterMatchType(ABC, metaclass=AutoRegisterMeta):
    """How one source filter clause matches a source path."""

    __registry_key__ = "name"
    __skip_if_no_key__ = True
    __registry__: ClassVar[dict[str, type[SourceFilterMatchType]]] = {}

    name: ClassVar[str | None] = None
    """Spelling in forms and on the wire."""

    @classmethod
    def normalize_clause_value(cls, clause: SourceFilterClause) -> None:
        object.__setattr__(clause, "value", None)
    """The clause carries a comparison operand."""

    @classmethod
    @abstractmethod
    def matches(cls, file_path: str, text: str, clause: SourceFilterClause) -> bool:
        """Whether ``file_path``, whose subject text is ``text``, matches."""

    @classmethod
    def handle_images_filters(cls) -> bool:
        """Dispatch behavior for _images_filters."""
        return False


@dataclass(frozen=True)
class SourceFilterClause:
    """Typed filter clause applied before metadata extraction."""

    subject: Annotated[
        type[SourceFilterSubject], RegisteredClassChoices(SourceFilterSubject)
    ]
    """Part of the source path inspected by this clause."""

    match_type: Annotated[
        type[SourceFilterMatchType], RegisteredClassChoices(SourceFilterMatchType)
    ]
    """Comparison applied to the selected path text."""

    value: str | None = None
    """Comparison operand; omitted for path predicates such as ``PathIsImage``."""

    any_group: int | None = None
    """Optional OR-group identifier.

    Clauses without a group must all match. Clauses sharing a non-negative group
    are alternatives, and at least one clause in every declared group must match.
    """

    def __post_init__(self) -> None:
        if self.any_group is not None:
            if not isinstance(self.any_group, int) or self.any_group < 0:
                raise ValueError(
                    "SourceFilterClause.any_group must be a nonnegative integer."
                )
        self.match_type.normalize_clause_value(self)

    def require_value(self, match_type_name: str) -> str:
        """Return the comparison operand required by a text-matching clause."""
        if self.value is None:
            raise ValueError(f"{match_type_name} source filters require a value.")
        return self.value

    def require_no_value(self, match_type_name: str) -> None:
        """Validate that a path-predicate clause carries no comparison operand."""
        if self.value is not None:
            raise ValueError(f"{match_type_name} source filters do not accept a value.")

    def matches(self, file_path: str) -> bool:
        """Whether one source path satisfies this clause."""

        return self.match_type.matches(
            file_path, self.subject.text_of(file_path), self
        )

    def evaluate_into(
        self, file_path: str, any_group_matches: dict[int, bool]
    ) -> bool:
        """Evaluate this clause into ``any_group_matches``; return False if an ungrouped clause fails."""
        matches = self.matches(file_path)
        if self.any_group is None:
            return matches
        any_group_matches[self.any_group] = (
            any_group_matches.get(self.any_group, False) or matches
        )
        return True

    def for_clause_normalize_clause_value(self, owner) -> None:
        """Handle clause presence for TextMatchType.normalize_clause_value."""
        if self.value is None:
            raise ValueError(f'SourceFilterClause.value is required for {owner.name}.')
        object.__setattr__(self, 'value', str(self.value))


def normalize_source_binding_values(
    field_name: str,
    values: tuple[SourceBindingValue, ...],
    value_type: type[SourceBindingValue],
) -> tuple[SourceBindingValue, ...]:
    """Return a typed tuple for one source-binding field."""

    normalized_values = tuple(values)
    for value in normalized_values:
        if not isinstance(value, value_type):
            raise TypeError(
                f"{field_name} must contain {value_type.__name__} "
                f"values, got {type(value).__name__}."
            )
    return normalized_values


@dataclass(frozen=True)
class MetadataExtractionRule:
    """Regex-backed metadata extraction rule for source binding resolution."""

    source: Annotated[type[MetadataSource], RegisteredClassChoices(MetadataSource)]
    """Source-path text searched by the regular expression."""

    pattern: str
    """Regular expression containing one or more named metadata capture groups."""

    filters: tuple[SourceFilterClause, ...] = ()
    """Optional path clauses limiting which sources this extraction rule processes."""

    def __post_init__(self) -> None:
        if not self.pattern:
            raise ValueError("MetadataExtractionRule.pattern cannot be empty.")
        compiled_pattern = re.compile(str(self.pattern))
        if not compiled_pattern.groupindex:
            raise ValueError(
                "MetadataExtractionRule.pattern must define at least one named "
                "capture group."
            )
        object.__setattr__(self, "pattern", str(self.pattern))
        object.__setattr__(
            self,
            "filters",
            normalize_source_binding_values(
                "MetadataExtractionRule.filters",
                self.filters,
                SourceFilterClause,
            ),
        )

    @property
    def capture_fields(self) -> tuple[str, ...]:
        """Return named metadata fields in their regex declaration order."""

        return tuple(re.compile(self.pattern).groupindex)
