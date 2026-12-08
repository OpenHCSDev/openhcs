from __future__ import annotations

import ast
import importlib
import os
from functools import lru_cache
from typing import Callable, Optional, Set


class ImportStatementExtractor(ast.NodeVisitor):
    """
    AST visitor to extract import statements from a function's source code.

    This visitor identifies explicit import statements (import x, from x import y)
    both at the module level and inside functions. It does not analyze attribute
    access patterns, avoiding false positives from local aliases like 'np' instead
    of 'numpy'.
    """

    def __init__(self, module_name: Optional[str] = None):
        """
        Initialize the extractor.

        Args:
            module_name: The name of the module being analyzed (for resolving relative imports)
        """
        self.modules: Set[str] = set()
        self.module_name = module_name
        # Common Python standard library modules to skip
        self.stdlib_modules = {
            "os",
            "sys",
            "re",
            "math",
            "json",
            "collections",
            "itertools",
            "functools",
            "typing",
            "datetime",
            "time",
            "pathlib",
            "io",
            "logging",
            "warnings",
            "contextlib",
            "copy",
            "pickle",
            "random",
            "string",
            "enum",
            "dataclasses",
            "inspect",
            "ast",
            "importlib",
            "types",
            "numbers",
            "abc",
            "threading",
            "multiprocessing",
            "concurrent",
            "queue",
            "subprocess",
            "shutil",
            "tempfile",
            "glob",
            "fnmatch",
            "hashlib",
            "base64",
            "uuid",
            "decimal",
            "fractions",
            "statistics",
            "secrets",
            "textwrap",
            "unicodedata",
            "codecs",
            "csv",
            "configparser",
            "xml",
            "html",
            "urllib",
            "http",
            "email",
            "mimetypes",
            "socket",
            "ssl",
            "hashlib",
            "hmac",
            "secrets",
            "zipfile",
            "tarfile",
            "gzip",
            "bz2",
            "lzma",
            "sqlite3",
            "decimal",
            "fractions",
            "statistics",
            "typing",
            "typing_extensions",
            "builtins",
            "__builtins__",
            "__future__",
            "warnings",
            "openhcs",
        }

    def visit_Import(self, node: ast.Import) -> None:
        """Visit import statements."""
        for alias in node.names:
            module_name = alias.name.split(".")[0]
            self._add_module_if_external(module_name)
        self.generic_visit(node)

    def visit_FunctionDef(self, node: ast.FunctionDef) -> None:
        """Visit function definitions to extract inline imports."""
        self.visit_function_scope(node)

    def visit_function_scope(
        self,
        node: ast.FunctionDef | ast.AsyncFunctionDef,
    ) -> None:
        """Visit any function-like scope while preserving inline import discovery."""
        self.generic_visit(node)

    visit_AsyncFunctionDef = visit_FunctionDef

    def visit_ImportFrom(self, node: ast.ImportFrom) -> None:
        """Visit from-import statements (AST uses node.level for relative imports)."""
        level = node.level or 0

        if level > 0:
            # Relative import: use node.level to determine how many levels to go up
            absolute_module = self._resolve_relative_import(node.module, level)
            if absolute_module:
                # Only consider the true top-level package
                self._add_module_if_external(absolute_module.split(".")[0])
        elif node.module:
            # Absolute import: no level means it's an absolute import
            self._add_module_if_external(node.module.split(".")[0])

        self.generic_visit(node)

    def _resolve_relative_import(
        self, module: Optional[str], level: int
    ) -> Optional[str]:
        """Resolve an ImportFrom module and level to an absolute module name.

        Args:
            module: The ImportFrom module (e.g. 'image_stack_operations' for
                `from .image_stack_operations import ...`).
            level: The ImportFrom level (1='.', 2='..', ...).

        Returns:
            Absolute module name if resolution succeeds, None otherwise
        """
        if self.module_name is None:
            return None

        # Split the current module name into parts
        # e.g., 'openhcs.processing.backends.processors.numpy_processor'
        # -> ['openhcs', 'processing', 'backends', 'processors', 'numpy_processor']
        module_parts = self.module_name.split(".")

        # Remove the last part (the module name itself)
        # e.g., ['openhcs', 'processing', 'backends', 'processors', 'numpy_processor']
        # -> ['openhcs', 'processing', 'backends', 'processors']
        module_parts = module_parts[:-1]

        # Go up the specified number of levels
        # In Python relative imports:
        # - '.' (level=1) means current package (same directory) -> don't go up
        # - '..' (level=2) means parent package -> go up 1 level
        # - '...' (level=3) means grandparent package -> go up 2 levels
        # So we need to go up (level - 1) levels
        levels_to_go_up = max(level - 1, 0)

        if levels_to_go_up >= len(module_parts):
            return None

        module_parts = (
            module_parts[:-levels_to_go_up] if levels_to_go_up > 0 else module_parts
        )

        # Add the module path parts (may be nested like "utils.foo")
        if module:
            modules = module.split(".")
            module_parts.extend(modules)

        # Join to get the absolute module name
        absolute_module = ".".join(module_parts)
        return absolute_module

    def _add_module_if_external(self, module_name: str) -> None:
        """
        Add a module if it's external (not stdlib, builtin, or openhcs).

        Args:
            module_name: The module name to check
        """
        if module_name in self.stdlib_modules:
            return
        self.modules.add(module_name)


def extract_import_statements(func: Callable) -> Set[str]:
    """
    Extract explicit import statements from a function's module's source code.

    This function parses the entire module's source code using AST and identifies
    only explicit import statements (import x, from x import y), avoiding
    false positives from attribute access patterns.

    Args:
        func: The function to analyze for import statements

    Returns:
        Set of top-level module names that are explicitly imported
    """
    # Get the module name from the function
    module_name = func.__module__
    if module_name is None:
        return set()

    try:
        module = importlib.import_module(module_name)
        module_file = module.__file__
        if module_file is None:
            return set()
        stat = os.stat(module_file)
    except (ImportError, OSError, ValueError):
        # Can't get source code
        return set()

    return set(
        _extract_import_statements_from_module_file(
            module_name,
            module_file,
            stat.st_mtime_ns,
            stat.st_size,
        )
    )


@lru_cache(maxsize=512)
def _extract_import_statements_from_module_file(
    module_name: str,
    module_file: str,
    mtime_ns: int,
    size_bytes: int,
) -> frozenset[str]:
    del mtime_ns, size_bytes
    try:
        with open(module_file, "r", encoding="utf-8") as f:
            source = f.read()
    except (OSError, UnicodeDecodeError):
        return frozenset()

    try:
        # Parse the source code into an AST
        tree = ast.parse(source)
    except SyntaxError:
        # Can't parse the source
        return frozenset()

    # Extract import statements using the AST visitor
    extractor = ImportStatementExtractor(module_name)
    extractor.visit(tree)

    return frozenset(extractor.modules)
