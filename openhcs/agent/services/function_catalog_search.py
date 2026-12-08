from __future__ import annotations

import inspect
import re
from abc import ABC, abstractmethod
from collections.abc import Callable
from dataclasses import dataclass
from enum import Enum
from typing import ClassVar

from python_introspect import (
    UnifiedParameterAnalyzer,
    enum_import_path,
    enum_input_values,
    enum_member_names,
    parameter_exclusions,
)

from formbridge.services.help_document import HelpDocument
from formbridge.services.parameter_help_service import (
    dataclass_type_from_annotation,
    docstring_info_for_target,
)
from openhcs.agent.dto.function_parameter_dto import (
    FunctionParameterSource,
    FunctionParameterSpec,
    SuppliedAsRuntimeAdapter,
    SuppliedByAgent,
    SuppliedByRuntime,
    SuppliedFromArtifactInput,
    SuppliedFromPrimaryInput,
)
from openhcs.agent.dto.functions import FunctionCatalogEntry
from openhcs.core.callable.callable_contract import CallableContract
from openhcs.core.callable.invocation_contract_providers import PipelineInvocationContractProviderAuthority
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

    def _matches_text(self, value: str) -> bool:
        return self._text_score(value) > 0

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


class SummaryView(ABC):
    """How much of a callable summary a catalog entry shows."""

    @classmethod
    @abstractmethod
    def bounded(cls, text: str) -> str:
        """Return ``text`` as this view shows it."""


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


class ParameterDocumentationPolicy:
    """Nominal policy for exposing callable parameters to agents."""

    variadic_kinds = frozenset(
        {inspect.Parameter.VAR_POSITIONAL, inspect.Parameter.VAR_KEYWORD}
    )

    def detail_doc(
        self,
        func: Callable,
        metadata_doc: str,
        contract: CallableContract | None = None,
    ) -> str | None:
        """Project authored prose from the original semantic callable owner.

        Runtime decorators can document controls that a host declaration removes.
        Their copied prose is not the public contract. Added parameter help stays
        on the final signature's typed parameter projection; request bindings
        remain semantic boundaries rather than being unwrapped to implementations.
        """
        callable_contract = contract or CallableContract.from_callable(func)
        doc = inspect.getdoc(callable_contract.resolve_raw_runtime_callable())
        if doc is not None:
            return doc
        if metadata_doc.strip():
            return metadata_doc
        return None

    def summary(
        self,
        func: Callable,
        metadata_doc: str,
        view: type[SummaryView],
        contract: CallableContract | None = None,
    ) -> str | None:
        doc = self.detail_doc(func, metadata_doc, contract)
        if doc is None:
            return None
        for line in doc.splitlines():
            stripped = line.strip()
            if stripped:
                return view.bounded(stripped)
        return None

    def should_document(
        self,
        name: str,
        parameter: inspect.Parameter,
        *,
        skip_keyword_bag: bool = False,
        hidden_names: frozenset[str] = frozenset(),
    ) -> bool:
        if name in hidden_names:
            return False
        if skip_keyword_bag and name == "kwargs":
            return False
        return parameter.kind not in self.variadic_kinds

    def visible_signature(
        self, func: Callable, contract: CallableContract | None = None
    ) -> inspect.Signature:
        sig = inspect.signature(func)
        supplied_by = self.supplied_by(func, contract)
        hidden_names = parameter_exclusions(func)
        visible_parameters = tuple(
            (
                parameter.replace(annotation=inspect.Parameter.empty)
                for name, parameter in sig.parameters.items()
                if self.should_document(
                    name, parameter, skip_keyword_bag=True, hidden_names=hidden_names
                )
                and issubclass(supplied_by[name], SuppliedByAgent)
            )
        )
        return sig.replace(parameters=visible_parameters)

    def parameter_specs(
        self, func: Callable, contract: CallableContract | None = None
    ) -> tuple[FunctionParameterSpec, ...]:
        sig = inspect.signature(func)
        supplied_by = self.supplied_by(func, contract)
        authored_descriptions = docstring_info_for_target(func).parameters or {}
        analyzed_parameters = UnifiedParameterAnalyzer.analyze(func)
        specs = []
        for name, parameter in sig.parameters.items():
            if not self.should_document(name, parameter):
                continue
            supplier = supplied_by[name]
            specs.append(
                FunctionParameterSpec(
                    name=name,
                    annotation=_format_annotation(parameter.annotation),
                    default_repr=_format_default(parameter.default),
                    required=supplier.is_required_parameter(
                        has_default=parameter.default is not inspect.Parameter.empty
                    ),
                    supplied_by=supplier,
                    description=self.parameter_description(
                        authored_descriptions.get(name),
                        supplier,
                        annotation=(
                            analyzed_parameters[name].param_type
                            if name in analyzed_parameters
                            else parameter.annotation
                        ),
                    ),
                    enum_import_path=enum_import_path(parameter.annotation),
                    enum_members=enum_member_names(parameter.annotation),
                    enum_values=enum_input_values(parameter.annotation),
                )
            )
        return tuple(specs)

    def agent_parameter_names(
        self, func: Callable, contract: CallableContract | None = None
    ) -> tuple[str, ...]:

        contract = contract or CallableContract.from_callable(func)
        sig = inspect.signature(func)
        supplied_by = self.supplied_by(func, contract)
        hidden_names = parameter_exclusions(func)
        ordinary = tuple(
            (
                name
                for name, parameter in sig.parameters.items()
                if self.should_document(name, parameter, hidden_names=hidden_names)
                and issubclass(supplied_by[name], SuppliedByAgent)
            )
        )
        runtime_names = (
            contract.runtime_owned_parameter_names
            | hidden_names
            | {contract.primary_input_parameter_name}
        )
        compile_only = tuple(
            name
            for name in PipelineInvocationContractProviderAuthority.compile_time_parameter_names(contract)
            if name not in runtime_names
        )
        return tuple(dict.fromkeys((*ordinary, *compile_only)))

    def supplied_by(
        self, func: Callable, contract: CallableContract | None = None
    ) -> dict[str, FunctionParameterSource]:
        sig = inspect.signature(func)
        callable_contract = contract or CallableContract.from_callable(func)
        hidden_names = parameter_exclusions(func)
        supplied_by = {
            name: SuppliedByAgent
            for name, parameter in sig.parameters.items()
            if self.should_document(name, parameter)
        }
        for name in hidden_names:
            if name in supplied_by:
                supplied_by[name] = SuppliedByRuntime
        primary_input_name = callable_contract.primary_input_parameter_name
        if primary_input_name in supplied_by:
            supplied_by[primary_input_name] = SuppliedFromPrimaryInput
        for name in callable_contract.artifact_input_parameter_names:
            if name in supplied_by:
                supplied_by[name] = SuppliedFromArtifactInput
        for name in callable_contract.runtime_bound_parameter_names:
            if name in supplied_by:
                supplied_by[name] = SuppliedByRuntime
        runtime_context_parameter = callable_contract.runtime_context_parameter
        if runtime_context_parameter in supplied_by:
            supplied_by[runtime_context_parameter] = (
                SuppliedByRuntime
            )
        runtime_adapter = callable_contract.runtime_adapter
        if (
            runtime_adapter is not None
            and runtime_adapter.parameter_name in supplied_by
        ):
            supplied_by[runtime_adapter.parameter_name] = (
                SuppliedAsRuntimeAdapter
            )
        return supplied_by

    def parameter_description(
        self,
        authored_description: str | None,
        supplier: FunctionParameterSource,
        *,
        annotation: object = inspect.Parameter.empty,
    ) -> str | None:
        """Compose declaration-owned field help with callable/runtime prose."""
        declaration = dataclass_type_from_annotation(annotation)
        if declaration is not None:
            document = HelpDocument.from_docstring_info(
                docstring_info_for_target(declaration)
            ).bounded()
            authored_description = "\n\n".join(
                part for part in (authored_description, document.content) if part
            )
        runtime_description = supplier.runtime_description
        if authored_description and runtime_description:
            return f"{authored_description.rstrip()} {runtime_description}"
        return authored_description or runtime_description or None


PARAMETER_DOCUMENTATION_POLICY = ParameterDocumentationPolicy()


def _format_annotation(annotation) -> str | None:
    if annotation is inspect.Parameter.empty:
        return None
    if isinstance(annotation, type):
        return annotation.__name__
    return str(annotation)


def _format_default(default) -> str | None:
    if default is inspect.Parameter.empty:
        return None
    if isinstance(default, Enum):
        return f"{type(default).__name__}.{default.name}"
    return repr(default)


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
