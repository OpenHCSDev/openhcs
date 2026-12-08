from __future__ import annotations

import inspect
import re
from abc import ABC, abstractmethod
from dataclasses import dataclass
from typing import ClassVar


from openhcs.agent.dto.function_parameter_dto import FunctionParameterSpec
from openhcs.agent.dto.functions import FunctionCatalogEntry
from openhcs.agent.services.parameter_documentation_policy import (
    PARAMETER_DOCUMENTATION_POLICY,
    SummaryView,
)
from openhcs.processing.backends.lib_registry.unified_registry import FunctionMetadata


class CatalogSearchRank(ABC):
    """Which catalog text a search matched; lower ``order`` ranks first."""

    order: ClassVar[int]
    matched: ClassVar[bool] = True


class AllPass(CatalogSearchRank):
    order = 0


class ExactName(CatalogSearchRank):
    order = 10


class PrefixName(CatalogSearchRank):
    order = 20


class NameContains(CatalogSearchRank):
    order = 30


class IdContains(CatalogSearchRank):
    order = 40


class ImportContains(CatalogSearchRank):
    order = 50


class TagContains(CatalogSearchRank):
    order = 60


class ParameterContains(CatalogSearchRank):
    order = 70


class SummaryContains(CatalogSearchRank):
    order = 80


class DocContains(CatalogSearchRank):
    order = 90


class NoMatch(CatalogSearchRank):
    order = 1000
    matched = False


class SignatureView(ABC):
    """How much of a callable signature a catalog entry shows."""

    @classmethod
    @abstractmethod
    def render(cls, signature: inspect.Signature, display_name: str) -> str:
        """Render ``signature`` under ``display_name``."""


class FullSignature(SignatureView):
    @classmethod
    def render(cls, signature: inspect.Signature, display_name: str) -> str:
        return f"{display_name}{signature}"


class CompactSignature(SignatureView):
    parameter_limit: ClassVar[int] = 4

    @classmethod
    def render(cls, signature: inspect.Signature, display_name: str) -> str:
        visible_parameters = tuple(signature.parameters.values())
        if len(visible_parameters) <= cls.parameter_limit:
            return f"{display_name}{signature}"
        parameter_names = ", ".join(
            parameter.name for parameter in visible_parameters[: cls.parameter_limit]
        )
        return f"{display_name}({parameter_names}, ...)"


class AgentFunctionSearchPolicy:
    """Search-only text policy for agent function catalog ranking."""

    stop_words = frozenset(
        {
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
        }
    )

    @classmethod
    def accepts_token(cls, token: str) -> bool:
        return token not in cls.stop_words

    @classmethod
    def token_variants(cls, token: str) -> tuple[str, ...]:
        variants = [token]
        if len(token) > 4 and token.endswith("ies"):
            variants.append(f"{token[:-3]}y")
        if len(token) > 3 and token.endswith("s"):
            variants.append(token[:-1])
        return tuple(dict.fromkeys(variants))


@dataclass(frozen=True, slots=True)
class CatalogFilterText:
    text: str = ""
    tokens: tuple[str, ...] = ()

    @classmethod
    def from_request(cls, value: str | None) -> CatalogFilterText:
        return cls.all_pass() if value is None else cls.from_text(value)

    @classmethod
    def all_pass(cls) -> CatalogFilterText:
        return cls()

    @classmethod
    def from_text(cls, value: str) -> CatalogFilterText:
        text = _normalized_search_text(value)
        tokens = []
        seen = set()
        for token in text.split():
            if not AgentFunctionSearchPolicy.accepts_token(token) or token in seen:
                continue
            tokens.append(token)
            seen.add(token)
        return cls(text, tuple(tokens))

    def accepts_library_or_tag(
        self,
        library: str,
        backend_tags: tuple[str, ...],
    ) -> bool:
        """Match the registry library or one declaration-owned backend tag."""

        if not self.text:
            return True
        return self.text in {
            _normalized_search_text(value) for value in (library, *backend_tags)
        }

    def search_match(
        self,
        entry: FunctionCatalogEntry,
        metadata: FunctionMetadata,
        parameters: tuple[FunctionParameterSpec, ...] = (),
    ) -> CatalogTextMatch:
        if not self.text:
            return CatalogTextMatch(AllPass, 0)
        name_text = _normalized_search_text(entry.name)
        function_id_text = _normalized_search_text(entry.function_id)
        import_path_text = _normalized_search_text(entry.import_path)
        tag_text = _normalized_search_text(" ".join(entry.backend_tags))
        if name_text == self.text:
            return CatalogTextMatch(ExactName, 10000)
        if name_text.startswith(self.text):
            return CatalogTextMatch(PrefixName, 9000)
        matches = []
        for rank, value in (
            (NameContains, name_text),
            (IdContains, function_id_text),
            (ImportContains, import_path_text),
            (TagContains, tag_text),
            (
                ParameterContains,
                _parameter_search_text(parameters),
            ),
            (SummaryContains, entry.summary or ""),
            (
                DocContains,
                PARAMETER_DOCUMENTATION_POLICY.detail_doc(
                    metadata.func, metadata.doc or ""
                )
                or "",
            ),
        ):
            score = self._text_score(value)
            if score:
                matches.append(CatalogTextMatch(rank, score))
        if not matches:
            return CatalogTextMatch(NoMatch, 0)
        return min(matches, key=lambda match: (-match.score, match.rank.order))

    def _text_score(self, value: str) -> int:
        text = _normalized_search_text(value)
        if self.text in text:
            # An exact phrase in a concise declaration is stronger evidence than
            # the same phrase buried in a long imported docstring. This remains
            # backend-neutral and lets callable owners improve discovery by
            # documenting their purpose precisely.
            density_bonus = round(100 * len(self.tokens) / max(1, len(text.split())))
            return 1000 + len(self.tokens) + density_bonus
        matched_count = sum(
            (1 for token in self.tokens if self._token_matches_text(token, text))
        )
        if not matched_count:
            return 0
        score = matched_count * 10
        if matched_count == len(self.tokens):
            score += 250
        return score

    @classmethod
    def _token_matches_text(cls, token: str, text: str) -> bool:
        text_tokens = tuple(text.split())
        for variant in cls._token_variants(token):
            if variant in text_tokens:
                return True
            if len(variant) >= 5 and any(
                (variant in text_token for text_token in text_tokens)
            ):
                return True
        return False

    @staticmethod
    def _token_variants(token: str) -> tuple[str, ...]:
        return AgentFunctionSearchPolicy.token_variants(token)


@dataclass(frozen=True, slots=True)
class CatalogTextMatch:
    rank: type[CatalogSearchRank]
    score: int

    @property
    def matched(self) -> bool:
        return self.rank.matched


class FullSummary(SummaryView):
    @classmethod
    def bounded(cls, text: str) -> str:
        return text


class CompactSummary(SummaryView):
    character_limit: ClassVar[int] = 180

    @classmethod
    def bounded(cls, text: str) -> str:
        if len(text) <= cls.character_limit:
            return text
        return f"{text[: cls.character_limit - 3].rstrip()}..."


@dataclass(frozen=True, slots=True)
class CatalogSearchCandidate:
    rank: type[CatalogSearchRank]
    score: int
    entry: FunctionCatalogEntry

    @property
    def sort_key(self) -> tuple[int, int, str, str]:
        return (
            -self.score,
            self.rank.order,
            self.entry.name.casefold(),
            self.entry.function_id,
        )


@dataclass(frozen=True, slots=True)
class CatalogSearchProjection:
    """Reusable search projection derived from one registry metadata mapping."""

    metadata: FunctionMetadata
    entry: FunctionCatalogEntry
    parameters: tuple[FunctionParameterSpec, ...]
    compact_entry: FunctionCatalogEntry


def _normalized_search_text(value: str) -> str:
    text = re.sub(r"(?<=[a-z0-9])(?=[A-Z])", " ", value.strip())
    text = re.sub(r"(?<=[A-Z])(?=[A-Z][a-z])", " ", text).casefold()
    for separator in ("_", "-", ".", ":"):
        text = text.replace(separator, " ")
    return " ".join(text.split())


def _parameter_search_text(
    parameters: tuple[FunctionParameterSpec, ...],
) -> str:
    """Project declaration-owned parameter vocabulary into catalog search."""

    values: list[str] = []
    for parameter in parameters:
        values.extend(
            value
            for value in (
                parameter.name,
                parameter.annotation,
                parameter.default_repr,
                parameter.description,
                parameter.enum_import_path,
                *parameter.enum_members,
                *parameter.enum_values,
            )
            if value
        )
    return " ".join(values)
