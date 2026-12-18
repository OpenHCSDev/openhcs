#!/usr/bin/env python3
"""Zero-tolerance AST gate banning typing.Any and typing.cast across the entire OpenHCS repository."""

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
TYPING_MODULES = frozenset({"typing", "typing_extensions"})
QUOTE_PREFIXES = (chr(39), chr(34))


@singledispatch
def _ast_name_id(node: object) -> str | None:
    return None


@_ast_name_id.register(ast.Name)
def _(node: ast.Name) -> str | None:
    return node.id


class _TypingAnyAstScanner(ast.NodeVisitor):
    """Single-pass AST visitor recording prohibited typing.Any and typing.cast usages."""

    def __init__(self, relative_path: Path) -> None:
        self._path = relative_path.as_posix()
        self._annotation_depth = 0
        self._string_probe = False
        self.matched_in_probe = False
        self._typing_module_aliases: set[str] = set()
        self.violations: set[tuple[int, str]] = set()

    def _record(self, line: int, tag: str, detail: str) -> None:
        if self._string_probe:
            self.matched_in_probe = True
            return
        self.violations.add((line, f"{self._path}:{line}: [{tag}] {detail}"))

    def _visit_annotation(self, expr: ast.expr) -> None:
        self._annotation_depth += 1
        self.visit(expr)
        self._annotation_depth -= 1

    def visit_Import(self, node: ast.Import) -> None:
        for alias in node.names:
            mod_name = alias.name
            if mod_name in TYPING_MODULES:
                asname = alias.asname
                self._typing_module_aliases.add(mod_name if asname is None else asname)

    def visit_ImportFrom(self, node: ast.ImportFrom) -> None:
        mod_name = node.module
        if mod_name in TYPING_MODULES:
            for alias in node.names:
                sym = alias.name
                if sym == BANNED_SYMBOL:
                    self._record(
                        node.lineno,
                        "BAN-TYPING-ANY",
                        f"Importing {BANNED_SYMBOL} from {mod_name} is banned; use nominal or generic types.",
                    )
                elif sym in (BANNED_CAST_SYMBOL, "*"):
                    self._record(
                        node.lineno,
                        "BAN-TYPING-CAST",
                        f"Importing {sym} from {mod_name} is banned; use nominal types or boundary decoders.",
                    )

    def visit_Name(self, node: ast.Name) -> None:
        if node.id == BANNED_SYMBOL:
            self._record(node.lineno, "BAN-TYPING-ANY", f"Using {BANNED_SYMBOL} is banned; use nominal or generic types.")

    def visit_Attribute(self, node: ast.Attribute) -> None:
        if node.attr == BANNED_SYMBOL:
            self._record(node.lineno, "BAN-TYPING-ANY", f"Using .{BANNED_SYMBOL} is banned; use nominal or generic types.")
        elif node.attr == BANNED_CAST_SYMBOL and _ast_name_id(node.value) in self._typing_module_aliases:
            self._record(node.lineno, "BAN-TYPING-CAST", f"Using .{BANNED_CAST_SYMBOL} is banned; use nominal types or boundary decoders.")
        self.generic_visit(node)

    def visit_arg(self, node: ast.arg) -> None:
        ann = node.annotation
        if ann is not None:
            self._visit_annotation(ann)

    def visit_FunctionDef(self, node: ast.FunctionDef) -> None:
        ret = node.returns
        if ret is not None:
            self._visit_annotation(ret)
        self.generic_visit(node)

    def visit_AsyncFunctionDef(self, node: ast.AsyncFunctionDef) -> None:
        ret = node.returns
        if ret is not None:
            self._visit_annotation(ret)
        self.generic_visit(node)

    def visit_AnnAssign(self, node: ast.AnnAssign) -> None:
        self._visit_annotation(node.annotation)
        val = node.value
        if val is not None:
            self.visit(val)

    def visit_Constant(self, node: ast.Constant) -> None:
        if self._annotation_depth <= 0 or self._string_probe:
            return
        val = node.value
        if val is None or not repr(val).startswith(QUOTE_PREFIXES):
            return
        try:
            parsed = ast.parse(str(val), mode="eval")
        except SyntaxError:
            return
        probe = _TypingAnyAstScanner(Path(self._path))
        probe._string_probe = True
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
    scanner = _TypingAnyAstScanner(relative_path)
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
    parser.add_argument(
        "paths",
        nargs="*",
        type=Path,
        help="Optional files or directories to scan (defaults to all first-party trees).",
    )
    args = parser.parse_args(argv)
    violations = scan_repository(REPOSITORY_ROOT, args.paths)
    for violation in violations:
        print(violation)
    if violations:
        print(f"typing-any/cast ban failed: {len(violations)} violation(s)")
        return 1
    print("typing-any/cast ban passed: 0 violations across openhcs, scripts, benchmark, tests, .github")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
