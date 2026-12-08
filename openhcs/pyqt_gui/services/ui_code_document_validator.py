from __future__ import annotations

import ast
from pathlib import Path

from formbridge.contracts import AgentError
from openhcs.agent.services.function_catalog_contract_summary import (
    FunctionCatalogServiceABC,
    UnknownFunctionIdError,
)
from openhcs.core.callable.function_reference import (
    FunctionReference,
    RegistryFunctionReference,
)
from openhcs.ui.shared.plate_manager_code_document import PlateManagerDocumentAssignments


class DeclarativeCodeDocumentAstValidator(ast.NodeVisitor):
    """AST validator for the generated plate-manager code document shape."""

    def __init__(
        self,
        *,
        allowed_import_roots: frozenset[str],
        allowed_external_value_types: frozenset[type[object]],
        allowed_builtin_references: frozenset[str],
        function_catalog: FunctionCatalogServiceABC | None = None,
    ) -> None:
        self._allowed_import_roots = allowed_import_roots
        self._allowed_external_value_types = allowed_external_value_types
        self._allowed_builtin_references = allowed_builtin_references
        self._function_catalog = function_catalog
        self.catalog_bindings: dict[tuple[str, str], FunctionReference] = {}
        self.catalog_key_bindings: dict[str, FunctionReference] = {}
        self.registry_lookup_names: set[str] = set()
        self._function_names: set[str] = set()
        self._imported_names: set[str] = set()
        self._path_constructor_names: set[str] = set()
        self._helper_bindings: set[str] = set()
        self._path_bindings: set[str] = set()
        self.errors: list[AgentError] = []

    def visit_Import(self, node: ast.Import) -> None:
        for alias in node.names:
            root_name = alias.name.split(".", maxsplit=1)[0]
            if root_name not in self._allowed_import_roots:
                self._error("unsafe_import", f"Import is not allowed: {alias.name}")
                continue
            self._imported_names.add(alias.asname or root_name)

    def visit_ImportFrom(self, node: ast.ImportFrom) -> None:
        if node.module is None or node.level:
            self._error("unsafe_import", "Relative imports are not allowed.")
            return
        module_name = node.module
        if module_name == "pathlib":
            for alias in node.names:
                if alias.name != "Path":
                    self._error(
                        "unsafe_import",
                        f"Import is not allowed: pathlib.{alias.name}",
                    )
                    continue
                imported_name = alias.asname or alias.name
                self._imported_names.add(imported_name)
                self._path_constructor_names.add(imported_name)
            return
        root_name = module_name.split(".", maxsplit=1)[0]
        for alias in node.names:
            if alias.name == "*":
                self._error("unsafe_import", "Wildcard imports are not allowed.")
                continue
            lookup = RegistryFunctionReference.registry_lookup
            if (module_name, alias.name) == (lookup.module_name, lookup.function_name):
                self.registry_lookup_names.add(alias.asname or alias.name)
            if (
                root_name not in self._allowed_import_roots
                and not self._is_declared_external_value_import(
                    module_name,
                    alias.name,
                )
                and not self._bind_catalog_import(module_name, alias)
            ):
                self._error(
                    "unsafe_import",
                    f"Import is not allowed: {module_name}.{alias.name}",
                )
                continue
            self._imported_names.add(alias.asname or alias.name)

    def visit_Assign(self, node: ast.Assign) -> None:
        if len(node.targets) != 1 or not isinstance(node.targets[0], ast.Name):
            self._error("unsafe_assignment", "Only one named assignment is allowed.")
            return
        target = node.targets[0]
        if target.id in PlateManagerDocumentAssignments.names():
            self.visit(node.value)
            return
        if target.id in self._helper_bindings:
            self._error(
                "unexpected_assignment",
                f"Unexpected assignment target: {target.id}",
            )
            return
        if self._is_absolute_path_binding(node.value) or self._is_path_expression(
            node.value
        ):
            self._helper_bindings.add(target.id)
            self._path_bindings.add(target.id)
            return
        if self._is_safe_literal_binding(node.value):
            self._helper_bindings.add(target.id)
            return
        self._error(
            "unexpected_assignment",
            f"Unexpected assignment target: {target.id}",
        )

    def visit_AnnAssign(self, node: ast.AnnAssign) -> None:
        self._error("unsafe_assignment", "Annotated assignments are not allowed.")

    def visit_AugAssign(self, node: ast.AugAssign) -> None:
        self._error("unsafe_assignment", "Augmented assignments are not allowed.")

    def visit_Expr(self, node: ast.Expr) -> None:
        self._error("unsafe_statement", "Standalone expressions are not allowed.")

    def visit_Call(self, node: ast.Call) -> None:
        if (
            isinstance(node.func, ast.Name)
            and node.func.id in self.registry_lookup_names
        ):
            self._bind_catalog_key(node)
            return
        if not self._is_approved_constructor_call(node.func):
            self._error("unsafe_call", "Only approved constructor calls are allowed.")
            return
        for arg in node.args:
            self.visit(arg)
        for keyword in node.keywords:
            self.visit(keyword.value)

    def visit_Name(self, node: ast.Name) -> None:
        if not isinstance(node.ctx, ast.Load):
            return
        if (
            node.id in self._imported_names
            or node.id in self._helper_bindings
            or node.id in self._allowed_builtin_references
        ):
            return
        self._error("unknown_name", f"Name is not imported by the document: {node.id}")

    def visit_Attribute(self, node: ast.Attribute) -> None:
        self.visit(node.value)

    def visit_BinOp(self, node: ast.BinOp) -> None:
        if self._is_path_expression(node):
            return
        self._error(
            "unsafe_path_expression",
            "Only validated Path bindings may use the / operator.",
        )

    def visit_List(self, node: ast.List) -> None:
        self._visit_sequence(node.elts)

    visit_Tuple = visit_List
    visit_Set = visit_List

    def visit_Dict(self, node: ast.Dict) -> None:
        for key, value in zip(node.keys, node.values):
            if key is not None:
                self.visit(key)
            self.visit(value)

    def visit_Constant(self, node: ast.Constant) -> None:
        return None

    def generic_visit(self, node: ast.AST) -> None:
        safe_nodes = (
            ast.Module,
            ast.Load,
            ast.keyword,
            ast.UnaryOp,
            ast.USub,
            ast.UAdd,
        )
        if isinstance(node, safe_nodes):
            super().generic_visit(node)
            return
        self._error(
            "unsafe_statement",
            f"Unsupported source construct: {type(node).__name__}",
        )

    def _visit_sequence(self, values: list[ast.expr]) -> None:
        for value in values:
            self.visit(value)

    def _is_approved_constructor_call(self, func: ast.expr) -> bool:
        if isinstance(func, ast.Name):
            return (
                func.id in self._imported_names
                and func.id not in self._function_names
                and func.id[:1].isupper()
            )
        return False

    def _bind_catalog_import(self, module_name: str, alias: ast.alias) -> bool:
        if self._function_catalog is None:
            return False
        identity = (module_name, alias.name)
        if identity not in self.catalog_bindings:
            detail = self._function_catalog.get_by_import_path(
                f"{module_name}.{alias.name}", max_doc_chars=0
            )
            if detail is None:
                return False
            reference = self._function_catalog.reference(detail.entry.function_id)
            if (reference.original_module, reference.function_name) != identity:
                return False
            self.catalog_bindings[identity] = reference
        self._function_names.add(alias.asname or alias.name)
        return True

    def _bind_catalog_key(self, node: ast.Call) -> None:
        """Admit ``get_function('<key>')`` only for a key the catalog owns."""
        match node:
            case ast.Call(args=[ast.Constant(value=str() as key)], keywords=[]):
                pass
            case _:
                self._error(
                    "unsafe_call",
                    "Registry lookups take one literal catalog function id.",
                )
                return
        if self._function_catalog is None:
            self._error("unsafe_call", "Registry lookups need a function catalog.")
            return
        if key in self.catalog_key_bindings:
            return
        try:
            self.catalog_key_bindings[key] = self._function_catalog.reference(key)
        except UnknownFunctionIdError as exc:
            self._error("unknown_function_id", str(exc))

    def _is_absolute_path_binding(self, node: ast.expr) -> bool:
        if not isinstance(node, ast.Call):
            return False
        if not isinstance(node.func, ast.Name):
            return False
        if node.func.id not in self._path_constructor_names:
            return False
        if node.keywords or len(node.args) != 1:
            return False
        value = node.args[0]
        return (
            isinstance(value, ast.Constant)
            and isinstance(value.value, str)
            and Path(value.value).is_absolute()
        )

    @staticmethod
    def _is_safe_literal_binding(node: ast.expr) -> bool:
        """Return whether a helper assignment is one immutable scalar literal."""

        return isinstance(node, ast.Constant) and type(node.value) in (
            str,
            int,
            float,
            bool,
            bytes,
            type(None),
        )

    def _is_path_expression(self, node: ast.expr) -> bool:
        if isinstance(node, ast.Name):
            return node.id in self._path_bindings
        if not isinstance(node, ast.BinOp) or not isinstance(node.op, ast.Div):
            return False
        if not self._is_path_expression(node.left):
            return False
        if not isinstance(node.right, ast.Constant) or not isinstance(
            node.right.value,
            str,
        ):
            return False
        relative = Path(node.right.value)
        return not relative.is_absolute() and ".." not in relative.parts

    def _error(self, code: str, message: str) -> None:
        self.errors.append(AgentError(code=code, message=message))

    def _is_declared_external_value_import(
        self,
        module_name: str,
        imported_name: str,
    ) -> bool:
        return any(
            declared_type.__module__ == module_name
            and declared_type.__name__ == imported_name
            for declared_type in self._allowed_external_value_types
        )
