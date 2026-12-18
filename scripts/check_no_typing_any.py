#!/usr/bin/env python3
"""Zero-tolerance AST gate banning typing.Any and typing.cast across the OpenHCS repository."""

from __future__ import annotations

import argparse
import ast
from collections.abc import Sequence
from functools import singledispatch
from pathlib import Path

REPOSITORY_ROOT = Path(__file__).resolve().parents[1]
SCANNED_TREES = ("openhcs", "scripts", "benchmark", "tests", ".github")
BANNED_SYMBOL = "A" + "ny"
BANNED_CAST_SYMBOL = "ca" + "st"
BANNED_TYPING_SYMBOLS = frozenset({BANNED_SYMBOL, BANNED_CAST_SYMBOL})
TYPING_MODULES = frozenset({"typing", "typing_extensions"})


@singledispatch
def _string_constant(value: object) -> str | None:
    return None


@_string_constant.register(str)
def _string_constant_str(value: str) -> str | None:
    return value


class _TypingEscapeAstScanner(ast.NodeVisitor):
    """Single-pass AST visitor recording prohibited typing.Any and typing.cast usages."""

    def __init__(self, relative_path: Path) -> None:
        self._path = relative_path.as_posix()
        self._annotation_depth = 0
        self._string_probe = False
        self.matched_in_probe = False
        self._typing_module_aliases: set[str] = set()
        self._banned_local_aliases: dict[str, str] = {}
        self.violations: set[tuple[int, str]] = set()

    def _record(self, line: int, tag: str, detail: str) -> None:
        if self._string_probe:
            self.matched_in_probe = True
            return
        self.violations.add((line, f"{self._path}:{line}: [{tag}] {detail}"))

    def _visit_annotation(self, expr: ast.AST) -> None:
        self._annotation_depth += 1
        try:
            self.visit(expr)
        finally:
            self._annotation_depth -= 1

    def visit_Import(self, node: ast.Import) -> None:
        for alias in node.names:
            if alias.name in TYPING_MODULES:
                self._typing_module_aliases.add(alias.asname or alias.name)

    def visit_ImportFrom(self, node: ast.ImportFrom) -> None:
        if node.module not in TYPING_MODULES:
            return
        for alias in node.names:
            if alias.name in BANNED_TYPING_SYMBOLS:
                local_name = alias.asname or alias.name
                self._banned_local_aliases[local_name] = alias.name
                tag = "BAN-TYPING-ANY" if alias.name == BANNED_SYMBOL else "BAN-TYPING-CAST"
                self._record(
                    node.lineno,
                    tag,
                    f"Import of {node.module}.{alias.name} is banned; use nominal types or boundary decoders.",
                )

    def visit_Name(self, node: ast.Name) -> None:
        target = self._banned_local_aliases.get(node.id)
        if target is not None:
            tag = "BAN-TYPING-ANY" if target == BANNED_SYMBOL else "BAN-TYPING-CAST"
            self._record(
                node.lineno,
                tag,
                f"Reference to {node.id} ({target}) is banned; use nominal types or boundary decoders.",
            )
        elif self._string_probe and node.id == BANNED_SYMBOL:
            self.matched_in_probe = True

    def visit_Attribute(self, node: ast.Attribute) -> None:
        if (
            isinstance(node.value, ast.Name)
            and node.value.id in self._typing_module_aliases
            and node.attr in BANNED_TYPING_SYMBOLS
        ):
            tag = "BAN-TYPING-ANY" if node.attr == BANNED_SYMBOL else "BAN-TYPING-CAST"
            self._record(
                node.lineno,
                tag,
                f"Reference to {node.value.id}.{node.attr} is banned; use nominal types or boundary decoders.",
            )
        self.generic_visit(node)

    def visit_FunctionDef(self, node: ast.FunctionDef) -> None:
        self._visit_callable(node)

    def visit_AsyncFunctionDef(self, node: ast.AsyncFunctionDef) -> None:
        self._visit_callable(node)

    def _visit_callable(self, node: ast.FunctionDef | ast.AsyncFunctionDef) -> None:
        all_args = (
            *node.args.posonlyargs,
            *node.args.args,
            *node.args.kwonlyargs,
        )
        for arg in all_args:
            if arg.annotation is not None:
                self._visit_annotation(arg.annotation)
        if node.args.vararg and node.args.vararg.annotation is not None:
            self._visit_annotation(node.args.vararg.annotation)
        if node.args.kwarg and node.args.kwarg.annotation is not None:
            self._visit_annotation(node.args.kwarg.annotation)
        if node.returns is not None:
            self._visit_annotation(node.returns)
        for stmt in node.body:
            self.visit(stmt)
        for dec in node.decorator_list:
            self.visit(dec)
        for d in node.args.defaults:
            self.visit(d)
        for kd in node.args.kw_defaults:
            if kd is not None:
                self.visit(kd)

    def visit_AnnAssign(self, node: ast.AnnAssign) -> None:
        self._visit_annotation(node.annotation)
        if node.value is not None:
            self.visit(node.value)

    def visit_Constant(self, node: ast.Constant) -> None:
        if self._annotation_depth <= 0 or self._string_probe:
            return
        text_val = _string_constant(node.value)
        if text_val is None:
            return
        try:
            parsed = ast.parse(text_val, mode="eval")
        except SyntaxError:
            return
        probe = _TypingEscapeAstScanner(Path(self._path))
        probe._string_probe = True
        probe._typing_module_aliases = set(self._typing_module_aliases)
        probe._banned_local_aliases = dict(self._banned_local_aliases)
        probe.visit(parsed)
        if probe.matched_in_probe:
            self._record(
                node.lineno,
                "BAN-TYPING-ANY",
                f"Stringized {BANNED_SYMBOL} annotation is banned; use nominal or generic types.",
            )


def scan_source(source: str, relative_path: Path) -> tuple[str, ...]:
    """Return all prohibited typing.Any and typing.cast AST usages in ``source``."""
    tree = ast.parse(source, filename=relative_path.as_posix())
    scanner = _TypingEscapeAstScanner(relative_path)
    scanner.visit(tree)
    return tuple(msg for _line, msg in sorted(scanner.violations))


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
) -> tuple[str, ...]:
    violations: list[str] = []
    root_resolved = root.resolve()
    for file_path in iter_python_files(root, targets):
        file_resolved = file_path.resolve()
        rel = (
            file_resolved.relative_to(root_resolved)
            if file_resolved.is_relative_to(root_resolved)
            else file_path
        )
        violations.extend(scan_source(file_path.read_text(encoding="utf-8"), rel))
    return tuple(violations)


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("targets", nargs="*", type=Path)
    args = parser.parse_args(argv)
    violations = scan_repository(REPOSITORY_ROOT, tuple(args.targets))
    if violations:
        for violation in violations:
            print(violation)
        return 1
    print(
        "typing-any/cast ban passed: 0 violations across "
        + ", ".join(SCANNED_TREES)
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
