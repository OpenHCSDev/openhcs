"""Shared strategy mixin for processing backends keyed by a ``method`` enum."""

from __future__ import annotations

from typing import Any, ClassVar


class MethodKeyedStrategy:
    """Strategy families keyed by a ``method`` enum member.

    Restates ``__enum_member_attr__`` once; each strategy base inherits
    it instead of redeclaring it (P39 Missing Mixin, Proposition 4.2).
    """

    __enum_member_attr__: ClassVar[str] = "method"
    method: ClassVar[Any] = None
    method_label: ClassVar[str | None] = None


__all__ = ["MethodKeyedStrategy"]
