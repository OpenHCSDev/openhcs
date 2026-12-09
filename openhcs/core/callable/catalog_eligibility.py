from __future__ import annotations

import ast
import importlib.abc
import importlib.metadata
import importlib.util
import logging
from collections.abc import Callable, Iterator, Mapping
from arraypipe.application import Application
from functools import lru_cache
from typing import Any

from arraypipe.util.process_environment import ProcessEnvironment
from metaclass_registry import import_module_preserving_root_logging

from arraybridge.types import MemoryType
from openhcs.core.callable.callable_contract import CallableContract
from openhcs.core.callable.unified_registry import FunctionMetadata
from packaging.requirements import Requirement
from packaging.utils import canonicalize_name

logger = logging.getLogger(__name__)


_MEMORY_DECORATOR_IMPORT_MODULES = frozenset(
    {
        "openhcs.core.memory",
        "openhcs.core.memory.decorators",
    }
)


def _allowed_catalog_memory_types() -> frozenset[str]:
    """Return the installed memory types eligible for this catalog's registry imports.

    A declaration whose framework is not installed (an optional extra) is not
    part of this installation's catalog; CPU-only mode further admits NumPy only.
    """
    installed = frozenset(
        memory_type.value for memory_type in MemoryType if memory_type.library.is_installed()
    )
    if ProcessEnvironment.cpu_only_mode():
        return installed & {MemoryType.NUMPY.value}
    return installed


def _catalog_memory_types(func: Callable) -> frozenset[MemoryType] | None:
    """Return every available framework role admitted by current catalog policy."""

    try:
        declared = CallableContract.from_callable(func).declared_memory_types
    except ValueError:
        return None
    allowed = _allowed_catalog_memory_types()
    if any(memory_type.value not in allowed for memory_type in declared):
        return None
    return declared


@lru_cache(maxsize=1024)
def _parsed_source(source: str, origin: str) -> ast.Module:
    """Parse one module source once for every question discovery asks of it."""

    return ast.parse(source, filename=origin)


def _module_source(module_name: str) -> tuple[str, str] | None:
    """Return loader-decoded module source and origin, or None without source."""

    spec = importlib.util.find_spec(module_name)
    if spec is None or not isinstance(spec.loader, importlib.abc.InspectLoader):
        return None
    source = spec.loader.get_source(module_name)
    if source is None:
        return None
    return source, spec.origin or module_name


def _module_declares_allowed_memory_type(
    module_name: str,
    allowed_memory_types: frozenset[str],
) -> bool:
    spec = importlib.util.find_spec(module_name)
    if spec is not None and spec.submodule_search_locations is not None:
        return True
    module_source = _module_source(module_name)
    if module_source is None:
        return False
    return _source_declares_allowed_memory_type(*module_source, allowed_memory_types)


_REQUIRED_DISTRIBUTIONS_NAME = "REQUIRED_DISTRIBUTIONS"


@lru_cache(maxsize=1)
def _application_requirements() -> tuple[Requirement, ...]:
    """Return the active application's installed distribution requirements.

    Installed metadata is fixed for the life of the process; parsing it once
    serves every module the catalog asks about.
    """

    return tuple(
        Requirement(value) for value in importlib.metadata.requires(Application.active().name) or ()
    )


def _distribution_excluded_by_package_metadata(name: str) -> bool:
    """Return whether OpenHCS's own requirement markers leave ``name`` out here.

    A distribution is legitimately absent only when no OpenHCS requirement for
    it applies to this environment (markers, extras) and it is not installed.
    A distribution OpenHCS requires here is never excluded, so its absence
    surfaces as the module's import failure.
    """

    canonical = canonicalize_name(name)
    requirements = tuple(
        requirement
        for requirement in _application_requirements()
        if canonicalize_name(requirement.name) == canonical
    )
    if not requirements:
        raise ValueError(
            f"Distribution {name!r} is not declared by the OpenHCS package "
            "requirements; a module cannot depend on an undeclared distribution."
        )
    if any(
        marker is None or marker.evaluate({"extra": ""})
        for marker in (requirement.marker for requirement in requirements)
    ):
        return False
    try:
        importlib.metadata.distribution(name)
    except importlib.metadata.PackageNotFoundError:
        return True
    return False


@lru_cache(maxsize=1024)
def _source_required_distributions(source: str, origin: str) -> tuple[str, ...]:
    """Read a module's literal ``REQUIRED_DISTRIBUTIONS`` declaration."""

    for statement in _parsed_source(source, origin).body:
        if isinstance(statement, ast.Assign):
            targets = statement.targets
        elif isinstance(statement, ast.AnnAssign):
            targets = (statement.target,)
        else:
            continue
        if not any(
            isinstance(target, ast.Name) and target.id == _REQUIRED_DISTRIBUTIONS_NAME
            for target in targets
        ):
            continue
        value = ast.literal_eval(statement.value)
        if not isinstance(value, tuple) or not all(
            isinstance(item, str) and item for item in value
        ):
            raise ValueError(
                f"{origin}: {_REQUIRED_DISTRIBUTIONS_NAME} must be a literal tuple "
                "of distribution names."
            )
        return value
    return ()


def _module_in_this_catalog(
    module_name: str,
    allowed_memory_types: frozenset[str],
) -> bool:
    """Memory-type eligibility and the package requirement markers decide.

    A module whose ``REQUIRED_DISTRIBUTIONS`` names a distribution those
    markers leave out of this environment is not in this installation's catalog.
    """

    if not _module_declares_allowed_memory_type(module_name, allowed_memory_types):
        logger.debug(
            "Skipping OpenHCS module %s - no allowed memory decorators", module_name
        )
        return False
    excluded = _module_distributions_excluded_by_package_metadata(module_name)
    if excluded:
        logger.info(
            "Skipping OpenHCS module %s - package requirements exclude %s here",
            module_name,
            ", ".join(excluded),
        )
    return not excluded


def _catalog_policy_context() -> dict[str, Any]:
    """The declaration-import policy as catalogue cache identity."""

    return {
        "allowed_memory_types": sorted(_allowed_catalog_memory_types()),
        "distributions_excluded_by_package_metadata": sorted(
            {
                canonicalize_name(requirement.name)
                for requirement in _application_requirements()
                if _distribution_excluded_by_package_metadata(requirement.name)
            }
        ),
    }


def _module_distributions_excluded_by_package_metadata(
    module_name: str,
) -> tuple[str, ...]:
    """Return the module's declared distributions this installation excludes."""

    module_source = _module_source(module_name)
    if module_source is None:
        return ()
    return tuple(
        name
        for name in _source_required_distributions(*module_source)
        if _distribution_excluded_by_package_metadata(name)
    )


@lru_cache(maxsize=1024)
def _source_declares_allowed_memory_type(
    source: str,
    origin: str,
    allowed_memory_types: frozenset[str],
) -> bool:
    """Inspect loader-decoded source; content identity invalidates edited modules."""

    try:
        module_ast = _parsed_source(source, origin)
    except SyntaxError:
        return True
    import_bindings = _module_import_bindings(module_ast)
    declared_memory_types = {
        memory_type
        for node in ast.walk(module_ast)
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef))
        for decorator in node.decorator_list
        for memory_type in (_memory_type_from_decorator(decorator, import_bindings),)
        if memory_type is not None
    }
    if not declared_memory_types:
        return False
    return bool(declared_memory_types & allowed_memory_types)


def _module_import_bindings(module_ast: ast.Module) -> dict[str, str]:
    """Return local names bound to exact absolute import declarations."""

    bindings: dict[str, str] = {}
    for statement in module_ast.body:
        if isinstance(statement, ast.ImportFrom):
            if statement.level or statement.module is None:
                continue
            for imported in statement.names:
                if imported.name == "*":
                    continue
                bindings[imported.asname or imported.name] = (
                    f"{statement.module}.{imported.name}"
                )
        elif isinstance(statement, ast.Import):
            for imported in statement.names:
                if imported.asname is not None:
                    bindings[imported.asname] = imported.name
                    continue
                root_name = imported.name.partition(".")[0]
                bindings[root_name] = root_name
    return bindings


def _dotted_expression_name(expression: ast.expr) -> str | None:
    """Return a dotted name without inferring runtime attribute semantics."""

    if isinstance(expression, ast.Name):
        return expression.id
    if not isinstance(expression, ast.Attribute):
        return None
    owner = _dotted_expression_name(expression.value)
    return None if owner is None else f"{owner}.{expression.attr}"


def _memory_type_from_decorator(
    decorator: ast.expr,
    import_bindings: dict[str, str],
) -> str | None:
    """Resolve a decorator through its import declaration to ArrayBridge taxonomy."""

    decorator_func = decorator.func if isinstance(decorator, ast.Call) else decorator
    dotted_name = _dotted_expression_name(decorator_func)
    if dotted_name is None:
        return None
    local_root, *attributes = dotted_name.split(".")
    imported_root = import_bindings.get(local_root)
    if imported_root is None:
        return None
    declaration_path = ".".join((imported_root, *attributes))
    module_name, _, declaration_name = declaration_path.rpartition(".")
    if module_name not in _MEMORY_DECORATOR_IMPORT_MODULES:
        return None
    try:
        return MemoryType(declaration_name).value
    except ValueError:
        return None


class DeclaredCanonicalLookup:
    """Resolve explicit ``<registry>:`` declarations of this catalog locally without cold catalog builds."""

    @classmethod
    def _canonical_metadata_claims(
        cls,
        function_id: str,
        *,
        catalog_provider: Callable[[bool], Mapping[str, FunctionMetadata]],
        prepare_catalog: bool = True,
    ) -> Iterator[FunctionMetadata]:
        registry_name, separator, name = function_id.partition(":")
        local_matches: list[FunctionMetadata] = []
        if separator and registry_name == cls._registry_name and name:
            registry = cls()
            registry._ensure_module_inventory()
            allowed_memory_types = _allowed_catalog_memory_types()
            for module_name in registry.MODULES_TO_SCAN or ():
                if not _module_in_this_catalog(module_name, allowed_memory_types):
                    continue
                module_parts = module_name.split(".")
                try:
                    backends_idx = module_parts.index("backends")
                except ValueError:
                    continue
                meaningful_parts = module_parts[backends_idx + 1 :]
                if not meaningful_parts:
                    continue
                prefix = f"{'_'.join(meaningful_parts)}_"
                if not name.startswith(prefix):
                    continue
                attr_name = name[len(prefix) :]
                if not attr_name.isidentifier() or attr_name.startswith("_"):
                    continue
                module = import_module_preserving_root_logging(module_name)
                candidate = getattr(module, attr_name, None)
                if candidate is None:
                    continue
                metadata = cls.metadata_for_declared_callable(candidate)
                if metadata is not None and metadata.composite_key == function_id:
                    local_matches.append(metadata)
        for metadata in local_matches:
            yield metadata
        yield from super()._canonical_metadata_claims(
            function_id,
            catalog_provider=catalog_provider,
            prepare_catalog=prepare_catalog and not local_matches,
        )
