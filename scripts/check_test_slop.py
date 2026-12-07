#!/usr/bin/env python3
"""AST gate preventing unit-test, mock, fake, and pinning slop under tests/."""

from __future__ import annotations

import argparse
import ast
from abc import ABC, abstractmethod
from collections.abc import Iterable, Sequence
from dataclasses import dataclass
from pathlib import Path
from typing import ClassVar

REPOSITORY_ROOT = Path(__file__).resolve().parents[1]
TESTS_ROOT = REPOSITORY_ROOT / "tests"

MOCK_MODULES = frozenset({"unittest.mock", "mock"})
MOCK_SYMBOLS = frozenset(
    {"MagicMock", "Mock", "AsyncMock", "PropertyMock", "patch"}
)
FAKE_AFFIXES = ("Fake", "Dummy", "Stub", "Mock")
MONKEYPATCH_MUTATIONS = frozenset({"setattr", "delattr", "setitem", "delitem"})
PROHIBITED_TEST_SUBDIRS = frozenset(
    {"unit", "core", "installer", "shell", "source_contracts"}
)
PINNED_PREFIXES = ("docs/", ".github/workflows/", "packaging/", "website/")
PINNED_SUFFIXES = (".md", ".rst", ".yml", ".yaml", ".ps1", ".sh", ".html", ".css")
ALLOWED_PINNING_ROOTS = frozenset({"invariants", "fixtures"})


@dataclass(frozen=True, slots=True)
class TestSlopViolation:
    """One prohibited test-slop finding anchored to an exact file and line."""

    path: Path
    line: int
    rule_id: str
    message: str

    def format(self) -> str:
        return f"{self.path.as_posix()}:{self.line}: [{self.rule_id}] {self.message}"


class TestSlopRule(ABC):
    """One structural AST invariant enforced across tests/."""

    rule_id: ClassVar[str]
    enforced_on_full_tree: ClassVar[bool] = True

    @abstractmethod
    def check_module(
        self,
        relative_path: Path,
        tree: ast.Module,
    ) -> tuple[TestSlopViolation, ...]:
        """Return all violations of this rule in ``tree``."""

    @classmethod
    def rules_for(cls, *, full_tree: bool) -> tuple[TestSlopRule, ...]:
        return tuple(
            rule_cls()
            for rule_cls in cls.__subclasses__()
            if not full_tree or rule_cls.enforced_on_full_tree
        )


def _tests_subdir(relative_path: Path) -> str:
    parts = relative_path.parts
    return parts[1] if len(parts) >= 2 and parts[0] == "tests" else ""


class NoUnitTestDirectoryRule(TestSlopRule):
    """Forbid unit/pinning subdirs; tests live only in integration/, parity/, invariants/, or pyqt_gui/."""

    rule_id = "TEST-SLOP-1"

    def check_module(
        self,
        relative_path: Path,
        tree: ast.Module,
    ) -> tuple[TestSlopViolation, ...]:
        del tree
        subdir = _tests_subdir(relative_path)
        if subdir not in PROHIBITED_TEST_SUBDIRS:
            return ()
        return (
            TestSlopViolation(
                path=relative_path,
                line=1,
                rule_id=self.rule_id,
                message=(
                    f"tests/{subdir}/ is forbidden; write real scenarios in "
                    "tests/integration/, tests/parity/, tests/invariants/, or tests/pyqt_gui/."
                ),
            ),
        )


class NoMockFrameworkRule(TestSlopRule):
    """Forbid unittest.mock / MagicMock / Mock / AsyncMock / patch in tests/."""

    rule_id = "TEST-SLOP-2"

    def check_module(
        self,
        relative_path: Path,
        tree: ast.Module,
    ) -> tuple[TestSlopViolation, ...]:
        violations: list[TestSlopViolation] = []
        for node in ast.walk(tree):
            match node:
                case ast.Import(names=aliases, lineno=lineno):
                    for alias in aliases:
                        if (
                            alias.name in MOCK_MODULES
                            or alias.name.startswith("unittest.mock")
                        ):
                            violations.append(
                                TestSlopViolation(
                                    path=relative_path,
                                    line=lineno,
                                    rule_id=self.rule_id,
                                    message=f"Mock framework import {alias.name!r} is forbidden.",
                                )
                            )
                case ast.ImportFrom(module=module, names=aliases, lineno=lineno):
                    module_name = module or ""
                    if module_name in MOCK_MODULES or module_name.startswith(
                        "unittest.mock"
                    ):
                        violations.append(
                            TestSlopViolation(
                                path=relative_path,
                                line=lineno,
                                rule_id=self.rule_id,
                                message=f"Mock framework import from {module_name!r} is forbidden.",
                            )
                        )
                    else:
                        for alias in aliases:
                            if alias.name in MOCK_SYMBOLS:
                                violations.append(
                                    TestSlopViolation(
                                        path=relative_path,
                                        line=lineno,
                                        rule_id=self.rule_id,
                                        message=f"Mock symbol {alias.name!r} is forbidden.",
                                    )
                                )
                case ast.Name(id=name, lineno=lineno) if name in MOCK_SYMBOLS:
                    violations.append(
                        TestSlopViolation(
                            path=relative_path,
                            line=lineno,
                            rule_id=self.rule_id,
                            message=f"Mock symbol {name!r} is forbidden.",
                        )
                    )
        return tuple(violations)


class NoFakeOrStubClassRule(TestSlopRule):
    """Forbid Fake*/Dummy*/Stub*/Mock* stand-in classes in tests/."""

    rule_id = "TEST-SLOP-3"

    def check_module(
        self,
        relative_path: Path,
        tree: ast.Module,
    ) -> tuple[TestSlopViolation, ...]:
        violations: list[TestSlopViolation] = []
        for node in ast.walk(tree):
            match node:
                case ast.ClassDef(name=class_name, lineno=lineno):
                    bare = class_name.lstrip("_")
                    if bare.startswith(FAKE_AFFIXES) or bare.endswith(FAKE_AFFIXES):
                        violations.append(
                            TestSlopViolation(
                                path=relative_path,
                                line=lineno,
                                rule_id=self.rule_id,
                                message=(
                                    f"Stand-in class {class_name!r} is forbidden; "
                                    "exercise the real owner."
                                ),
                            )
                        )
        return tuple(violations)


class NoTypePinningOutsideInvariantsRule(TestSlopRule):
    """Forbid assert issubclass/hasattr and inspect.getsource outside tests/invariants/."""

    rule_id = "TEST-SLOP-4"

    def check_module(
        self,
        relative_path: Path,
        tree: ast.Module,
    ) -> tuple[TestSlopViolation, ...]:
        if _tests_subdir(relative_path) in {"invariants", "diagnostics"}:
            return ()
        violations: list[TestSlopViolation] = []
        for node in ast.walk(tree):
            match node:
                case ast.Assert(test=test_expr, lineno=lineno):
                    for child in ast.walk(test_expr):
                        match child:
                            case ast.Call(
                                func=ast.Name(id="issubclass" | "hasattr" as fn_name)
                            ):
                                violations.append(
                                    TestSlopViolation(
                                        path=relative_path,
                                        line=lineno,
                                        rule_id=self.rule_id,
                                        message=(
                                            f"`assert {fn_name}(...)` pins type/attribute "
                                            "existence outside tests/invariants/."
                                        ),
                                    )
                                )
                case ast.Call(
                    func=ast.Attribute(value=ast.Name(id="inspect"), attr="getsource"),
                    lineno=lineno,
                ):
                    violations.append(
                        TestSlopViolation(
                            path=relative_path,
                            line=lineno,
                            rule_id=self.rule_id,
                            message=(
                                "`inspect.getsource(...)` source-text pinning is "
                                "forbidden outside tests/invariants/."
                            ),
                        )
                    )
        return tuple(violations)


class NoDocsOrWorkflowPinningRule(TestSlopRule):
    """Forbid pinning docs/ or .github/workflows/ text outside invariants/contracts."""

    rule_id = "TEST-SLOP-5"

    def check_module(
        self,
        relative_path: Path,
        tree: ast.Module,
    ) -> tuple[TestSlopViolation, ...]:
        if _tests_subdir(relative_path) in ALLOWED_PINNING_ROOTS:
            return ()
        violations: list[TestSlopViolation] = []
        has_file_read = any(
            isinstance(node, ast.Attribute) and node.attr == "read_text"
            for node in ast.walk(tree)
        )
        if not has_file_read:
            return ()
        for node in ast.walk(tree):
            match node:
                case ast.Constant(value=str(text), lineno=lineno) if text.startswith(
                    PINNED_PREFIXES
                ) and text.endswith(PINNED_SUFFIXES):
                    violations.append(
                        TestSlopViolation(
                            path=relative_path,
                            line=lineno,
                            rule_id=self.rule_id,
                            message=(
                                f"Pinning prose/workflow file {text!r} is forbidden "
                                "outside tests/invariants/."
                            ),
                        )
                    )
        return tuple(violations)


class NoMonkeypatchMutationOrStandInRule(TestSlopRule):
    """Forbid monkeypatch.setattr/delattr/setitem and SimpleNamespace in new/changed tests."""

    rule_id = "TEST-SLOP-6"
    enforced_on_full_tree = False

    def check_module(
        self,
        relative_path: Path,
        tree: ast.Module,
    ) -> tuple[TestSlopViolation, ...]:
        violations: list[TestSlopViolation] = []
        for node in ast.walk(tree):
            match node:
                case ast.Attribute(
                    value=ast.Name(id="monkeypatch"),
                    attr=attr_name,
                    lineno=lineno,
                ) if attr_name in MONKEYPATCH_MUTATIONS:
                    violations.append(
                        TestSlopViolation(
                            path=relative_path,
                            line=lineno,
                            rule_id=self.rule_id,
                            message=(
                                f"`monkeypatch.{attr_name}` runtime patching is "
                                "forbidden; exercise the real path."
                            ),
                        )
                    )
                case ast.Name(id="SimpleNamespace", lineno=lineno):
                    violations.append(
                        TestSlopViolation(
                            path=relative_path,
                            line=lineno,
                            rule_id=self.rule_id,
                            message=(
                                "`SimpleNamespace` fake object is forbidden; "
                                "construct the real type."
                            ),
                        )
                    )
        return tuple(violations)


def _iter_test_files(
    paths: Sequence[Path],
    repo_root: Path,
) -> Iterable[tuple[Path, Path]]:
    candidates = paths if paths else (repo_root / "tests",)
    seen: set[Path] = set()
    for candidate in candidates:
        resolved = (
            candidate if candidate.is_absolute() else repo_root / candidate
        ).resolve()
        if not resolved.exists():
            continue
        files = sorted(resolved.rglob("*.py")) if resolved.is_dir() else [resolved]
        for file_path in files:
            if file_path.suffix != ".py" or file_path in seen:
                continue
            try:
                relative = file_path.relative_to(repo_root.resolve())
            except ValueError:
                continue
            if relative.parts[:1] != ("tests",):
                continue
            seen.add(file_path)
            yield file_path, relative


def check_paths(
    paths: Sequence[Path] = (),
    *,
    repo_root: Path = REPOSITORY_ROOT,
    strict: bool = False,
) -> tuple[TestSlopViolation, ...]:
    """Scan Python files under tests/ and return every AST test-slop violation."""
    rules = TestSlopRule.rules_for(full_tree=not strict)
    violations: list[TestSlopViolation] = []
    for file_path, relative_path in _iter_test_files(paths, repo_root):
        tree = ast.parse(
            file_path.read_text(encoding="utf-8"),
            filename=relative_path.as_posix(),
        )
        for rule in rules:
            violations.extend(rule.check_module(relative_path, tree))
    return tuple(
        sorted(violations, key=lambda item: (item.path.as_posix(), item.line, item.rule_id))
    )


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "paths",
        nargs="*",
        type=Path,
        help="Optional test files or directories to check (defaults to tests/).",
    )
    parser.add_argument(
        "--strict",
        action="store_true",
        help="Also enforce TEST-SLOP-6 (monkeypatch mutations and SimpleNamespace).",
    )
    args = parser.parse_args(argv)
    violations = check_paths(args.paths, strict=args.strict)
    for violation in violations:
        print(violation.format())
    if violations:
        print(f"test-slop gate failed: {len(violations)} violation(s)")
        return 1
    mode = "strict" if args.strict else "full-tree"
    print(f"test-slop gate passed ({mode}): 0 violations")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
