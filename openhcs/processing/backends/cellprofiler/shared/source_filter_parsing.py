from __future__ import annotations

import re
from collections.abc import Mapping
from dataclasses import replace

from arraypipe.dataset_sources.source_matchers import (
    PathIsImage,
    TextContains,
    TextContainsRegex,
    TextEndsWith,
    TextEquals,
    TextMatchType,
    TextStartsWith,
)
from arraypipe.dataset_sources.source_metadata_filters import (
    SourceFilterClause,
    SourceFilterMatchType,
    SourceFilterSubject,
)
from python_introspect import registered_class_from_key

from openhcs.domains.microscopy.source_matchers import PathIsTif
from openhcs.interop.cellprofiler.cellprofiler_literals import decode_cellprofiler_setting_literal

_METADATA_PREDICATE_PATTERN = re.compile(
    r"\(metadata does(?:not)? [^)]*\)",
    re.IGNORECASE,
)


_FILTER_CLAUSE_PATTERN = re.compile(
    "\\((?P<subject>file|directory|extension) does\\s*"
    "(?P<negation>not)?\\s*"
    "(?P<operator>containregexp|contain|startwith|endwith|is[a-z0-9]+|eq)"
    '(?: \\"(?P<value>[^\\"]*)\\")?\\)'
)


_SOURCE_FILTER_SUBJECT_PATTERN = re.compile(
    "\\((file|directory|extension) does",
    re.IGNORECASE,
)


_SOURCE_FILTER_TOKEN_PATTERN = re.compile(r'\s*(\(|\)|"(?:\\.|[^"\\])*"|[^\s()]+)')


_CELLPROFILER_FILTER_OPERATORS: Mapping[str, type[SourceFilterMatchType]] = {
    "contain": TextContains,
    "containregexp": TextContainsRegex,
    "eq": TextEquals,
    "startwith": TextStartsWith,
    "endwith": TextEndsWith,
    "isimage": PathIsImage,
    "istif": PathIsTif,
}
"""CellProfiler's filter-operator literals and the match each spells."""


def _cellprofiler_filter_match(
    operator_literal: str, *, negated: bool
) -> type[SourceFilterMatchType]:
    match_type = _CELLPROFILER_FILTER_OPERATORS.get(operator_literal)
    if match_type is None:
        raise ValueError(f"Unsupported source filter operator: {operator_literal!r}.")
    if not negated:
        return match_type
    if not issubclass(match_type, TextMatchType):
        raise ValueError(
            "Unsupported source filter operator/negation pair: "
            f"{operator_literal!r}, negated=True."
        )
    return match_type.negation()


def _source_filter_clauses(criteria: str) -> tuple[SourceFilterClause, ...]:
    decoded = decode_cellprofiler_setting_literal(criteria)
    stripped = decoded.strip()
    if not stripped:
        return ()
    if not _SOURCE_FILTER_SUBJECT_PATTERN.search(decoded):
        return ()
    if _METADATA_PREDICATE_PATTERN.search(decoded):
        normalized = stripped.casefold()
        if normalized.startswith("or ") or "(or " in normalized:
            raise ValueError(
                "CellProfiler selectors cannot disjoin source-path and metadata "
                "predicates in one OpenHCS source selector."
            )
        return tuple(
            _source_filter_clause_from_parts(
                subject_literal=match.group("subject"),
                operator_literal=match.group("operator"),
                negated=bool(match.group("negation")),
                value=match.group("value"),
            )
            for match in _FILTER_CLAUSE_PATTERN.finditer(decoded)
            if match.group("value") != ""
        )

    tokens = tuple(
        match.group(1) for match in _SOURCE_FILTER_TOKEN_PATTERN.finditer(decoded)
    )
    boolean_operators = frozenset({"and", "or"})
    position = 0

    def parse_expression(
        *,
        closes_group: bool,
    ) -> tuple[tuple[SourceFilterClause, ...], ...]:
        nonlocal position
        operator = "and"
        if position < len(tokens) and tokens[position].casefold() in boolean_operators:
            operator = tokens[position].casefold()
            position += 1
        terms: list[tuple[tuple[SourceFilterClause, ...], ...]] = []
        while position < len(tokens) and tokens[position] != ")":
            if tokens[position] != "(":
                raise ValueError(
                    f"Unsupported CellProfiler source filter criteria: {criteria!r}."
                )
            position += 1
            if position < len(tokens) and tokens[position].casefold() in boolean_operators:
                terms.append(parse_expression(closes_group=True))
                continue
            leaf_tokens: list[str] = []
            while position < len(tokens) and tokens[position] != ")":
                if tokens[position] == "(":
                    raise ValueError(
                        f"Unsupported CellProfiler source filter criteria: {criteria!r}."
                    )
                leaf_tokens.append(tokens[position])
                position += 1
            if position >= len(tokens):
                raise ValueError(
                    f"Unclosed CellProfiler source filter group: {criteria!r}."
                )
            position += 1
            clause = _source_filter_clause_from_tokens(tuple(leaf_tokens))
            terms.append(() if clause is None else ((clause,),))
        if closes_group:
            if position >= len(tokens) or tokens[position] != ")":
                raise ValueError(
                    f"Unclosed CellProfiler source filter group: {criteria!r}."
                )
            position += 1
        if not terms:
            return ()
        if operator == "and":
            return tuple(group for term in terms for group in term)
        if any(not term for term in terms):
            return ()
        combined = terms[0]
        for term in terms[1:]:
            combined = tuple(
                tuple(dict.fromkeys((*left, *right)))
                for left in combined
                for right in term
            )
        return combined

    normal_form = parse_expression(closes_group=False)
    if position != len(tokens):
        raise ValueError(
            f"Unexpected CellProfiler source filter tokens: {tokens[position:]!r}."
        )
    clauses: list[SourceFilterClause] = []
    any_group = 0
    for alternatives in normal_form:
        unique_alternatives = tuple(dict.fromkeys(alternatives))
        if len(unique_alternatives) == 1:
            clauses.append(unique_alternatives[0])
            continue
        clauses.extend(
            replace(clause, any_group=any_group) for clause in unique_alternatives
        )
        any_group += 1
    return tuple(clauses)


def _source_filter_clause_from_tokens(
    tokens: tuple[str, ...],
) -> SourceFilterClause | None:
    if len(tokens) < 3 or tokens[1].casefold() not in {"does", "doesnot"}:
        raise ValueError(f"Unsupported CellProfiler source filter clause: {tokens!r}.")
    position = 2
    negated = tokens[1].casefold() == "doesnot"
    negated = negated or (
        position < len(tokens) and tokens[position].casefold() == "not"
    )
    if position < len(tokens) and tokens[position].casefold() == "not":
        position += 1
    if position >= len(tokens):
        raise ValueError(f"Missing CellProfiler source filter operator: {tokens!r}.")
    operator_literal = tokens[position]
    position += 1
    value_tokens = tokens[position:]
    if len(value_tokens) > 1:
        raise ValueError(f"Unsupported CellProfiler source filter value: {tokens!r}.")
    value = None
    if value_tokens:
        token = value_tokens[0]
        value = token[1:-1] if token.startswith('"') else token
        if value == "":
            return None
    return _source_filter_clause_from_parts(
        subject_literal=tokens[0],
        operator_literal=operator_literal,
        negated=negated,
        value=value,
    )


def _source_filter_clause_from_parts(
    *,
    subject_literal: str,
    operator_literal: str,
    negated: bool,
    value: str | None,
) -> SourceFilterClause:
    subject = registered_class_from_key(
        SourceFilterSubject, subject_literal.strip().casefold()
    )
    normalized_operator = operator_literal.casefold()
    shorthand = subject.shorthand_clause(
        normalized_operator,
        negated=negated,
    )
    if shorthand is not None:
        return shorthand
    return SourceFilterClause(
        subject=subject,
        match_type=_cellprofiler_filter_match(
            normalized_operator.strip(), negated=negated
        ),
        value=value,
    )
