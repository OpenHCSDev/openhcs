#!/usr/bin/env python3
"""Zero-tolerance AST gate banning typing.Any across the entire OpenHCS repository."""

from __future__ import annotations

import argparse
import ast
from collections.abc import Sequence
from dataclasses import dataclass
from pathlib import Path

REPOSITORY_ROOT = Path(__file__).resolve().parents[1]
SCANNED_TREES = ("openhcs", "scripts", "benchmark", "tests", ".github")
BANNED_SYMBOL = "A" + "ny"
TYPING_MODULES = frozenset({"typing", "typing_extensions"})


@dataclass(frozen=True, slots=True)
class TypingAnyViolation:
    """One prohibited typing.Any occurrence anchored to an exact file and line."""

    path: Path
    line: int
    detail: str

    def format(self) -> str:
        return f"{self.path.as_posix()}:{self.line}: [BAN-TYPING-ANY] {self.detail}"


class _BannedSymbolFinder(ast.NodeVisitor):
    def __init__(self) -> None:
        self.matched = False

    def visit_Name(self, node: ast.Name) -> None:
        if node.id == BANNED_SYMBOL:
            self.matched = True

    def visit_Attribute(self, node: ast.Attribute) -> None:
        if node.attr == BANNED_SYMBOL:
            self.matched = True
        self.generic_visit(node)


class _AnnotationStringVisitor(ast.NodeVisitor):
    def __init__(self, relative_path: Path, found: dict[tuple[int, str], TypingAnyViolation]) -> None:
        self._path = relative_path
        self._found = found

    def visit_Constant(self, node: ast.Constant) -> None:
        val = node.value
        if not isinstance(val, str):
            return
        try:
            parsed = ast.parse(val, mode="eval")
        except SyntaxError:
            return
        finder = _BannedSymbolFinder()
        finder.visit(parsed)
        if finder.matched:
            msg = f"Stringized {BANNED_SYMBOL} annotation is banned; use nominal, generic, or Protocol types."
            self._found[(node.lineno, msg)] = TypingAnyViolation(self._path, node.lineno, msg)


class _ModuleTypingAnyScanner(ast.NodeVisitor):
    def __init__(self, relative_path: Path) -> None:
        self._path = relative_path
        self.found: dict[tuple[int, str], TypingAnyViolation] = {}
        self._ann_visitor = _AnnotationStringVisitor(relative_path, self.found)

    def _check_annotation(self, expr: ast.expr | None) -> None:
        if expr:
            self._ann_visitor.visit(expr)

    def visit_ImportFrom(self, node: ast.ImportFrom) -> None:
        if node.module in TYPING_MODULES:
            for alias in node.names:
                if alias.name == BANNED_SYMBOL:
                    msg = f"Importing {BANNED_SYMBOL} from {node.module} is banned; use nominal, generic, or Protocol types."
                    self.found[(node.lineno, msg)] = TypingAnyViolation(self._path, node.lineno, msg)

    def visit_Name(self, node: ast.Name) -> None:
        if node.id == BANNED_SYMBOL:
            msg = f"Using {BANNED_SYMBOL} is banned; use nominal, generic, or Protocol types."
            self.found[(node.lineno, msg)] = TypingAnyViolation(self._path, node.lineno, msg)

    def visit_Attribute(self, node: ast.Attribute) -> None:
        if node.attr == BANNED_SYMBOL:
            msg = f"Using .{BANNED_SYMBOL} is banned; use nominal, generic, or Protocol types."
            self.found[(node.lineno, msg)] = TypingAnyViolation(self._path, node.lineno, msg)
        self.generic_visit(node)

    def visit_arg(self, node: ast.arg) -> None:
        self._check_annotation(node.annotation)
        self.generic_visit(node)

    def visit_FunctionDef(self, node: ast.FunctionDef) -> None:
        self._check_annotation(node.returns)
        self.generic_visit(node)

    def visit_AsyncFunctionDef(self, node: ast.AsyncFunctionDef) -> None:
        self._check_annotation(node.returns)
        self.generic_visit(node)

    def visit_AnnAssign(self, node: ast.AnnAssign) -> None:
        self._check_annotation(node.annotation)
        self.generic_visit(node)


def scan_source(source: str, relative_path: Path) -> tuple[TypingAnyViolation, ...]:
    """Return all prohibited typing.Any AST usages in ``source``."""
    tree = ast.parse(source, filename=relative_path.as_posix())
    scanner = _ModuleTypingAnyScanner(relative_path)
    scanner.visit(tree)
    return tuple(sorted(scanner.found.values(), key=lambda item: (item.path.as_posix(), item.line, item.detail)))


def iter_python_files(root: Path, targets: Sequence[Path]) -> tuple[Path, ...]:
    search_roots = tuple(targets) if targets else tuple(root / name for name in SCANNED_TREES)
    collected: list[Path] = []
    for item in search_roots:
        resolved = item if item.is_absolute() else (root / item)
        if not resolved.exists():
            continue
        if resolved.is_file() and resolved.suffix == ".py":
            collected.append(resolved)
        elif resolved.is_dir():
            collected.extend(sorted(resolved.rglob("*.py")))
    return tuple(collected)


def scan_repository(
    root: Path = REPOSITORY_ROOT,
    targets: Sequence[Path] = (),
) -> tuple[TypingAnyViolation, ...]:
    violations: list[TypingAnyViolation] = []
    root_resolved = root.resolve()
    for file_path in iter_python_files(root, targets):
        file_resolved = file_path.resolve()
        rel = file_resolved.relative_to(root_resolved) if file_resolved.is_relative_to(root_resolved) else file_path
        violations.extend(scan_source(file_path.read_text(encoding="utf-8"), rel))
    return tuple(sorted(violations, key=lambda item: (item.path.as_posix(), item.line, item.detail)))


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "paths",
        nargs="*",
        type=Path,
        help="Optional files or directories to scan (defaults to all first-party trees).",
    )
    args = parser.parse_args(argv)
    violations = scan_repository(REPOSITORY_ROOT, args.paths)
    for violation in violations:
        print(violation.format())
    if violations:
        print(f"typing-any ban failed: {len(violations)} violation(s)")
        return 1
    print("typing-any ban passed: 0 violations across openhcs, scripts, benchmark, tests, .github")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
