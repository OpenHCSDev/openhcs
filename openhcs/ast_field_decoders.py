"""The one boundary read of each optional ast field."""

from __future__ import annotations

import ast
from collections.abc import Iterator


def import_modules(node: ast.ImportFrom) -> Iterator[str]:
    """The module name a `from ... import` spells: none for bare relative `from . import`."""

    match node:
        case ast.ImportFrom(module=str() as module):
            yield module
