"""Load the canonical public callable-artifact example blocks for integration tests."""

from __future__ import annotations

import re
import sys
from pathlib import Path
from types import ModuleType

import pytest

ROOT = Path(__file__).resolve().parents[2]
DOCUMENT_PATH = "docs/source/development/callable_artifact_authoring.rst"
REFERENCE_BLOCKS = (
    "callable-artifact-reference",
    "callable-artifact-points-reference",
    "callable-artifact-diagnostic-reference",
    "callable-artifact-input-reference",
    "callable-artifact-plate-reference",
)


def _reference_block(name: str) -> str:
    text = (ROOT / DOCUMENT_PATH).read_text(encoding="utf-8")
    match = re.search(
        rf"\.\. code-block:: python\n   :name: {re.escape(name)}\n\n"
        r"((?:   [^\n]*\n|\n)+)",
        text,
    )
    assert match is not None, f"Missing canonical example block: {name}"
    return "\n".join(
        line[3:] if line.startswith("   ") else line
        for line in match.group(1).splitlines()
    )


@pytest.fixture
def reference_namespace():
    module = ModuleType("_openhcs_public_artifact_reference")
    sys.modules[module.__name__] = module
    try:
        for block in REFERENCE_BLOCKS:
            exec(
                compile(_reference_block(block), DOCUMENT_PATH, "exec"),
                module.__dict__,
            )
        yield module.__dict__
    finally:
        sys.modules.pop(module.__name__, None)
