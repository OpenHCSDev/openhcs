from __future__ import annotations

import os
import re
from abc import abstractmethod
from pathlib import Path
from typing import ClassVar

from polystore.formats import get_format_from_extension

from openhcs.core.source.source_metadata_filters import (
    MetadataSource,
    SourceFilterClause,
    SourceFilterMatchType,
    SourceFilterSubject,
)
from openhcs.core.source.source_path_identity import source_path_posix


class FromFileName(MetadataSource):
    name = "file_name"

    @staticmethod
    def texts(file_path: str) -> tuple[str, ...]:
        return (Path(file_path).name,)


class FromFolderName(MetadataSource):
    name = "folder_name"

    @staticmethod
    def texts(file_path: str) -> tuple[str, ...]:
        parent = Path(file_path).parent
        parent_path = source_path_posix(parent)
        if parent_path == parent.name:
            return (parent.name,)
        return (parent.name, parent_path)


class SourceFileName(SourceFilterSubject):
    name = "file"

    @staticmethod
    def text_of(file_path: str) -> str:
        return os.path.basename(file_path)


class SourceDirectory(SourceFilterSubject):
    name = "directory"

    @staticmethod
    def text_of(file_path: str) -> str:
        return os.path.dirname(file_path)


class SourceExtension(SourceFilterSubject):
    name = "extension"

    @staticmethod
    def text_of(file_path: str) -> str:
        return os.path.splitext(file_path)[1].lower()

    @classmethod
    def cellprofiler_shorthand_clause(
        cls,
        normalized_operator: str,
        *,
        negated: bool,
    ) -> SourceFilterClause | None:
        if (
            not negated
            and normalized_operator.startswith("is")
            and normalized_operator not in {"isimage", "istif"}
        ):
            return SourceFilterClause(
                subject=cls,
                match_type=TextEquals,
                value=f".{normalized_operator.removeprefix('is')}",
            )
        return None


class TextMatchType(SourceFilterMatchType):
    """Compares the subject text with the clause's value."""

    @classmethod
    def normalize_clause_value(cls, clause: SourceFilterClause) -> None:
        clause.for_clause_normalize_clause_value(cls)

    @staticmethod
    @abstractmethod
    def compare(text: str, value: str) -> bool:
        """Whether ``text`` satisfies this comparison with ``value``."""

    @classmethod
    def matches(cls, file_path: str, text: str, clause: SourceFilterClause) -> bool:
        del file_path
        return cls.compare(text, clause.require_value(cls.name))

    @classmethod
    def negation(cls) -> type[TextMatchType]:
        """The comparison that holds exactly when this one does not."""

        (negation,) = (
            member
            for member in SourceFilterMatchType.__registry__.values()
            if issubclass(member, NegatedTextMatch) and member.negates is cls
        )
        return negation


class NegatedTextMatch(TextMatchType):
    """Holds exactly when the comparison it negates does not."""

    negates: ClassVar[type[TextMatchType]]

    @classmethod
    def compare(cls, text: str, value: str) -> bool:
        return not cls.negates.compare(text, value)


class TextContains(TextMatchType):
    name = "contains"

    @staticmethod
    def compare(text: str, value: str) -> bool:
        return value in text


class TextContainsRegex(TextMatchType):
    name = "contains_regex"

    @staticmethod
    def compare(text: str, value: str) -> bool:
        return re.search(value, text) is not None


class TextDoesNotContain(NegatedTextMatch):
    name = "does_not_contain"
    negates = TextContains


class TextDoesNotContainRegex(NegatedTextMatch):
    name = "does_not_contain_regex"
    negates = TextContainsRegex


class TextEquals(TextMatchType):
    name = "equals"

    @staticmethod
    def compare(text: str, value: str) -> bool:
        return text == value


class TextDoesNotEqual(NegatedTextMatch):
    name = "does_not_equal"
    negates = TextEquals


class TextStartsWith(TextMatchType):
    name = "starts_with"

    @staticmethod
    def compare(text: str, value: str) -> bool:
        return text.startswith(value)


class TextDoesNotStartWith(NegatedTextMatch):
    name = "does_not_start_with"
    negates = TextStartsWith


class TextEndsWith(TextMatchType):
    name = "ends_with"

    @staticmethod
    def compare(text: str, value: str) -> bool:
        return text.endswith(value)


class TextDoesNotEndWith(NegatedTextMatch):
    name = "does_not_end_with"
    negates = TextEndsWith


class PathMatchType(SourceFilterMatchType):
    """A predicate of the whole path; the clause carries no value."""

    @staticmethod
    @abstractmethod
    def holds_for(file_path: str) -> bool:
        """Whether ``file_path`` satisfies this predicate."""

    @classmethod
    def matches(cls, file_path: str, text: str, clause: SourceFilterClause) -> bool:
        del text
        clause.require_no_value(cls.name)
        return cls.holds_for(file_path)


class PathIsImage(PathMatchType):
    """The path's extension names a loadable pixel format."""

    name = "is_image"

    @staticmethod
    def holds_for(file_path: str) -> bool:
        suffix = os.path.splitext(file_path)[1].lower()
        try:
            file_format = get_format_from_extension(suffix)
        except ValueError:
            return False
        return file_format.is_pixel_payload

    @classmethod
    def handle_images_filters(cls) -> bool:
        return True


class PathIsTif(PathMatchType):
    name = "is_tif"

    @staticmethod
    def holds_for(file_path: str) -> bool:
        return os.path.splitext(file_path)[1].lower() in {".tif", ".tiff"}
