"""OpenHCS function catalog declaration discovery and package metadata policy."""

from __future__ import annotations

import ast
import importlib.abc
import importlib.metadata
import importlib.util
import inspect
import logging
from abc import ABC, abstractmethod
from collections.abc import Callable
from types import ModuleType
from typing import Any, ClassVar

from metaclass_registry import LazyDiscoveryDict

from openhcs.processing.backends.lib_registry.openhcs_catalog_eligibility import (
    _module_source,
    _parsed_source,
)


logger = logging.getLogger(__name__)


class OpenHCSFunctionCatalogModule(ModuleType, ABC):
    """Module type that exposes OpenHCS registry functions through a catalog."""

    @abstractmethod
    def openhcs_registry_functions(self) -> tuple[Callable[..., Any], ...]:
        """Return processing functions owned by this module's catalog."""


class _CatalogDeclarationSourceSelection(ast.NodeVisitor):
    """Read declaration eligibility through Python's native AST traversal owner."""

    def __init__(
        self,
        keys: frozenset[str],
        attributes: tuple[str, ...],
        normalize: Callable[[str], str],
    ) -> None:
        self.keys = keys
        self.attributes = attributes
        self.normalize = normalize
        self.selected = False

    def visit_FunctionDef(self, node: ast.FunctionDef) -> None:
        """Function bodies cannot supply enclosing class declaration fields."""

    def visit_AsyncFunctionDef(self, node: ast.AsyncFunctionDef) -> None:
        """Async function bodies are likewise outside class-field ownership."""

    def visit_ClassDef(self, node: ast.ClassDef) -> None:
        for statement in node.body:
            if isinstance(statement, ast.Assign):
                targets = statement.targets
            elif isinstance(statement, ast.AnnAssign):
                targets = (statement.target,)
            else:
                continue
            if not any(
                isinstance(target, ast.Name) and target.id in self.attributes
                for target in targets
            ):
                continue
            if statement.value is None:
                continue
            try:
                value = ast.literal_eval(statement.value)
            except (ValueError, TypeError):
                self.selected = True
                return
            if value is None:
                continue
            values = (value,) if isinstance(value, str) else value
            if any(self.normalize(item) in self.keys for item in values):
                self.selected = True
                return
        self.generic_visit(node)


class OpenHCSFunctionCatalogDeclaration(ABC):
    """Nominal declaration that assigns local callables to one catalog module."""

    registry_catalog_module: ClassVar[str | None] = None
    __registry__: ClassVar[LazyDiscoveryDict]

    @classmethod
    def discover_source_declarations(
        cls,
        lookup_keys: frozenset[str],
        attributes: tuple[str, ...],
        normalize: Callable[[str], str],
        declared_keys: Callable[[type], frozenset[str]],
    ) -> tuple[type, ...]:
        """Select declaration sources, then read the original registered owners.

        Source literals are eligibility only, never registered membership or
        callable metadata. Nonliteral declarations must be imported to resolve
        their value. Loaders without source likewise require discovery rather
        than a source-based exclusion; failures remain authoritative. No
        projection is cached.
        """
        missing = lookup_keys.difference(
            key
            for declaration in dict.values(cls.__registry__)
            for key in declared_keys(declaration)
        )
        if not missing:
            return tuple(
                declaration
                for declaration in dict.values(cls.__registry__)
                if lookup_keys.intersection(declared_keys(declaration))
            )

        def eligible(module_name: str) -> bool:
            spec = importlib.util.find_spec(module_name)
            if spec is None or not isinstance(spec.loader, importlib.abc.InspectLoader):
                raise ImportError(f"No declaration source loader for {module_name!r}")
            source = spec.loader.get_source(module_name)
            if source is None:
                return True
            module_ast = _parsed_source(source, spec.origin or module_name)
            selection = _CatalogDeclarationSourceSelection(
                missing, attributes, normalize
            )
            selection.visit(module_ast)
            return selection.selected

        cls.__registry__.discover_matching(eligible)
        return tuple(
            declaration
            for declaration in dict.values(cls.__registry__)
            if lookup_keys.intersection(declared_keys(declaration))
        )

    @classmethod
    @abstractmethod
    def declared_function_names(cls) -> tuple[str, ...]:
        """Return the local callable names owned by this declaration."""

    @classmethod
    def for_backend_function_name(cls, function_name: str) -> type | None:
        """Resolve one function through this nominal catalog's declarations."""
        if not isinstance(function_name, str) or not function_name.strip():
            raise ValueError(
                f"{cls.__name__}.function_name must be a non-empty string."
            )
        matches = cls.discover_source_declarations(
            frozenset((function_name,)),
            ("function_name", "function_variants", "callable_name"),
            str,
            lambda declaration: frozenset(declaration.declared_function_names()),
        )
        if len(matches) > 1:
            raise ValueError(
                f"Function {function_name!r} is owned by multiple catalog "
                f"declarations: {tuple(owner.__name__ for owner in matches)!r}."
            )
        return matches[0] if matches else None

    @classmethod
    def require_registry_catalog_module(cls) -> str:
        """Return the non-empty catalog module declared by this owner."""

        module_name = cls.registry_catalog_module
        if not isinstance(module_name, str) or not module_name.strip():
            raise ValueError(
                f"{cls.__name__}.registry_catalog_module must be a non-empty string."
            )
        return module_name

    @classmethod
    def prepare_declared_callable(cls, implementation: Callable[..., Any]) -> None:
        """Complete one owned callable before any reader projects it.

        Fresh catalog scans and cached-catalog reconstruction both pass through
        this hook, so what a reader sees never depends on which path ran.
        """


def _catalog_declaration_for_callable(
    func: Callable[..., Any],
) -> type[OpenHCSFunctionCatalogDeclaration] | None:
    """Return the local nominal declaration that owns one callable, if any."""

    declared = inspect.unwrap(func)
    implementation_module = importlib.import_module(declared.__module__)
    owners = tuple(
        candidate
        for candidate in vars(implementation_module).values()
        if isinstance(candidate, type)
        and candidate is not OpenHCSFunctionCatalogDeclaration
        and issubclass(candidate, OpenHCSFunctionCatalogDeclaration)
        and candidate.__module__ == declared.__module__
        and declared.__name__ in candidate.declared_function_names()
    )
    if not owners:
        return None
    if len(owners) > 1:
        raise ValueError(
            f"OpenHCS callable {declared.__module__}.{declared.__name__} is claimed "
            "by multiple catalog declarations: "
            f"{tuple(owner.__name__ for owner in owners)!r}."
        )
    return owners[0]


def _registry_catalog_module_for_callable(func: Callable[..., Any]) -> str:
    """Return the local nominal owner's catalog module or the defining module."""

    owner = _catalog_declaration_for_callable(func)
    if owner is None:
        return inspect.unwrap(func).__module__
    return owner.require_registry_catalog_module()


def module_matches_catalog_declaration(
    module_name: str,
    keys: frozenset[str],
    attributes: tuple[str, ...],
    normalize: Callable[[str], str],
) -> bool:
    """Return whether ``module_name``'s source declares one of ``keys``."""

    module_source = _module_source(module_name)
    if module_source is None:
        return True
    source, origin = module_source
    selection = _CatalogDeclarationSourceSelection(keys, attributes, normalize)
    selection.visit(_parsed_source(source, origin))
    return selection.selected
