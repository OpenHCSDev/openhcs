"""The one boundary read of each optional ast field."""

from __future__ import annotations

import ast

from openhcs._presence import AbsentPresence, HeldPresence, OptionalPresence


def import_modules(node: ast.ImportFrom) -> OptionalPresence[str]:
    """The module name a `from ... import` spells: none for bare relative `from . import`."""

    match node:
        case ast.ImportFrom(module=str() as module):
            return HeldPresence(module)
    return AbsentPresence()
