"""Process-local runtime projection of persisted custom-function declarations.

Lives beside ``unified_registry`` so registry discovery and service lifecycle
can coordinate with custom-function declarations without importing the
``openhcs.processing.custom_functions`` authoring package.
"""
from __future__ import annotations

import gc
import hashlib
import inspect
import threading
from abc import ABC, abstractmethod
from collections.abc import Callable, Iterator, Mapping
from concurrent.futures import Future
from contextlib import contextmanager
from copy import copy
from dataclasses import dataclass, field
from traceback import TracebackException
from types import FunctionType, ModuleType
from typing import ClassVar

from openhcs.core.callable.function_contract_metadata import FunctionContractAttribute
from openhcs.processing.backends.lib_registry.unified_registry import FunctionMetadata


class ValidationError(Exception):
    """Exception raised when custom function code is invalid.

    Attributes:
        message: Human-readable error description
        line_number: Optional line number where error occurred
        code_snippet: Optional code snippet showing the error
    """

    def __init__(self, message: str, line_number: int = 0, code_snippet: str = ""):
        self.message = message
        self.line_number = line_number
        self.code_snippet = code_snippet
        super().__init__(self._format_message())

    def _format_message(self) -> str:
        """Format error message with line number and code snippet if available."""
        parts = [self.message]
        if self.line_number > 0:
            parts.append(f"Line {self.line_number}")
        if self.code_snippet:
            parts.append(f"Code: {self.code_snippet}")
        return " | ".join(parts)

    @classmethod
    def at_line(cls, message: str, code: str, line_number: int) -> ValidationError:
        """The error for one line of ``code`` (0 for none), quoting that line."""
        lines = code.splitlines()
        on_a_line = 0 < line_number <= len(lines)
        return cls(
            message,
            line_number,
            lines[line_number - 1].strip() if on_a_line else "",
        )

    def __copy__(self) -> ValidationError:
        """Copy declared values without reformatting an already formatted arg."""
        error = type(self)(self.message, self.line_number, self.code_snippet)
        error.__dict__.update(self.__dict__)
        return error


@dataclass(frozen=True, slots=True)
class CustomFunctionSource:
    """Content identity of one persisted custom-function declaration."""

    function_name: str
    content_sha256: str

    @staticmethod
    def content_digest(source_bytes: bytes) -> str:
        """The exact byte identity used by preparation, persistence and observers."""
        return hashlib.sha256(source_bytes).hexdigest()


@dataclass(frozen=True, slots=True)
class CustomFunctionSourceRevision:
    """Exact persisted source set owned by ``CustomFunctionManager``."""

    sources: tuple[CustomFunctionSource, ...]

    @property
    def function_names(self) -> frozenset[str]:
        """Return declaration names derived from the manager's file convention."""
        return frozenset(source.function_name for source in self.sources)


@dataclass(frozen=True, slots=True)
class CustomFunctionSourceSnapshot:
    """Exact source bytes with their content proof."""

    source: CustomFunctionSource
    content: bytes

    @property
    def file_name(self) -> str:
        return f"{self.source.function_name}.py"

    @property
    def code(self) -> str:
        """The source text; a source that is not UTF-8 is invalid."""
        try:
            return self.content.decode("utf-8")
        except UnicodeDecodeError as exc:
            raise ValidationError(
                f"Persisted custom function '{self.file_name}' is not UTF-8."
            ) from exc

    def require_declared_name(self, declared_name: str) -> None:
        """A persisted source declares the function its file is named after."""
        if declared_name != self.source.function_name:
            raise ValidationError(
                f"Persisted custom function '{self.file_name}' declares "
                f"'{declared_name}'. The filename and declaration "
                "name must match."
            )


@dataclass(frozen=True, slots=True, eq=False)
class CustomFunctionSourceNamespace:
    """One exact source execution; runtime identity is intentionally nominal."""

    source: CustomFunctionSource
    bindings: dict[str, object] = field(repr=False)
    member_prefix: ClassVar[str] = "__openhcs_member_"

    @property
    def export_attribute(self) -> str:
        """Derive the revision-specific namespace address on its callable."""
        return f"__openhcs_source_{self.source.content_sha256}"

    def member_attribute(self, relative_qualname: str) -> str:
        """Encode one lexical name, without colliding with namespace members."""
        return self.member_prefix + relative_qualname.encode("utf-8").hex()

    def bind(self, declaration: Callable) -> None:
        """Qualify existing helpers and attach their sole execution namespace."""
        for relative_qualname, member in tuple(self._owned_members()):
            member.__qualname__ = (
                f"{self.source.function_name}.{self.export_attribute}."
                f"{self.member_attribute(relative_qualname)}"
            )
        vars(declaration)[self.export_attribute] = self
        vars(declaration)[FunctionContractAttribute.declaration_validation] = (
            self.require_current
        )

    def _owned_members(self) -> Iterator[tuple[str, type | FunctionType]]:
        """Discover Python declarations, not imported aliases or runtime locals."""
        module_name = self.bindings["__name__"]
        for name, value in self.bindings.items():
            if name == self.source.function_name:
                continue
            # This discriminates Python's external global-symbol categories,
            # not an OpenHCS role family. Imported types are never renamed.
            if not isinstance(value, (type, FunctionType)):
                continue
            if value.__module__ != module_name or value.__qualname__ != name:
                continue
            yield name, value
            if isinstance(value, type):
                yield from self._nested_classes(value, name)

    def _nested_classes(
        self,
        owner: type,
        relative_qualname: str,
    ) -> Iterator[tuple[str, type]]:
        for name, value in vars(owner).items():
            if not isinstance(value, type):
                continue
            nested_qualname = f"{relative_qualname}.{name}"
            if (
                value.__module__ == self.bindings["__name__"]
                and value.__qualname__ == nested_qualname
            ):
                yield nested_qualname, value
                yield from self._nested_classes(value, nested_qualname)

    def require_current(self) -> None:
        """Reject replaced, removed, changed-on-disk or unpublished ownership."""
        with CustomFunctionRuntimeRegistry.lifecycle():
            declaration = CustomFunctionRuntimeRegistry.declaration_for_source(
                self.source
            )
            if declaration is None:
                raise RuntimeError(
                    f"Custom function source {self.source.function_name!r} changed; "
                    "recompile the pipeline."
                )
            declaration.require_source_namespace(self)

    def __getattr__(self, name: str) -> object:
        """Resolve the stdpickle global address through the retained globals."""
        if not name.startswith(self.member_prefix):
            raise AttributeError(name)
        try:
            relative_qualname = bytes.fromhex(name[len(self.member_prefix) :]).decode(
                "utf-8"
            )
        except (ValueError, UnicodeDecodeError) as exc:
            raise AttributeError(name) from exc

        with CustomFunctionRuntimeRegistry.lifecycle():
            self.require_current()
            first, *remaining = relative_qualname.split(".")
            try:
                value = self.bindings[first]
            except KeyError as exc:
                raise AttributeError(name) from exc
            for component in remaining:
                value = getattr(value, component)
            return value


class CustomFunctionPreparationFuture(Future[FunctionMetadata]):
    """Share source preparation, not the execution frames of its failure.

    A failed revision remains terminal: later readers never execute it again.
    Python's exception copy protocol preserves its type and declared values;
    formatted traceback evidence preserves the original source/cause chain.
    Each reader raises its own exception rather than extending a cached trace.
    """

    def set_exception(self, exception: BaseException) -> None:
        evidence = "".join(
            TracebackException.from_exception(exception, capture_locals=False).format()
        )
        failure = copy(exception)
        failure.__traceback__ = None
        failure.__cause__ = None
        failure.__context__ = None
        failure.__notes__ = ["Original custom-source preparation:\n" + evidence]
        super().set_exception(failure)

    def result(self, timeout: float | None = None) -> FunctionMetadata:
        failure = self.exception(timeout=timeout)
        if failure is None:
            return super().result(timeout=timeout)
        error = copy(failure)
        error.__notes__ = list(failure.__notes__)
        raise error from None


class CustomFunctionMetadata(FunctionMetadata):
    """Metadata whose lifetime is owned by the original custom-source registry."""

    def require_current_declaration(self) -> None:
        super().require_current_declaration()
        CustomFunctionRuntimeRegistry.require_current_metadata(self)


class CustomFunctionCanonicalLookup:
    """Independent source-lookup capability composed with the registry template."""

    @classmethod
    def _canonical_metadata_claims(
        cls,
        function_id: str,
        *,
        catalog_provider: Callable[[bool], Mapping[str, FunctionMetadata]],
        prepare_catalog: bool = True,
    ) -> Iterator[FunctionMetadata]:
        registry_name, _, name = function_id.partition(":")
        local = None
        if (
            registry_name == cls._registry_name
            and name.isidentifier()
            and not name.startswith("_")
        ):
            local = CustomFunctionRuntimeRegistry.metadata_for_name(name)
        if local is not None:
            yield local
        yield from super()._canonical_metadata_claims(
            function_id,
            catalog_provider=catalog_provider,
            prepare_catalog=prepare_catalog and local is None,
        )


class CustomFunctionLifetime(ABC):
    """Lifetime owned by one process-local custom-function declaration."""

    @classmethod
    def require_current_source(cls, source: CustomFunctionSource) -> None:
        """Validate the durable source; only a persisted function owns a file."""

    @staticmethod
    def from_persist(persist: bool) -> type[CustomFunctionLifetime]:
        return PersistedLifetime if persist else EphemeralLifetime

    @classmethod
    def handle_publish(cls, owner: type[CustomFunctionRuntimeRegistry]) -> None:
        """Dispatch behavior for publish."""

    @classmethod
    def handle_remove(cls, owner: type[CustomFunctionRuntimeRegistry]) -> None:
        """Dispatch behavior for remove."""

    @classmethod
    @abstractmethod
    def apply_persisted_reload(
        cls,
        name: str,
        declaration: CustomFunctionRuntimeDeclaration,
        incoming_names: Mapping[str, FunctionMetadata],
        *,
        retained_declarations: dict[str, CustomFunctionRuntimeDeclaration],
        removed_persisted_names: set[str],
    ) -> None:
        """Retain or retire one existing declaration during a persisted reload."""


class PersistedLifetime(CustomFunctionLifetime):
    """Declared by a source file in the custom-function store."""

    @classmethod
    def require_current_source(cls, source: CustomFunctionSource) -> None:
        manager_type = CustomFunctionRuntimeRegistry._require_source_manager()
        manager_type(create_storage=False).require_source(source)

    @classmethod
    def handle_publish(cls, owner: type[CustomFunctionRuntimeRegistry]) -> None:
        owner._source_revision = None

    @classmethod
    def handle_remove(cls, owner: type[CustomFunctionRuntimeRegistry]) -> None:
        owner._source_revision = None

    @classmethod
    def apply_persisted_reload(
        cls,
        name: str,
        declaration: CustomFunctionRuntimeDeclaration,
        incoming_names: Mapping[str, FunctionMetadata],
        *,
        retained_declarations: dict[str, CustomFunctionRuntimeDeclaration],
        removed_persisted_names: set[str],
    ) -> None:
        del declaration, retained_declarations
        if name not in incoming_names:
            removed_persisted_names.add(name)


class EphemeralLifetime(CustomFunctionLifetime):
    """Declared only in this process."""

    @classmethod
    def apply_persisted_reload(
        cls,
        name: str,
        declaration: CustomFunctionRuntimeDeclaration,
        incoming_names: Mapping[str, FunctionMetadata],
        *,
        retained_declarations: dict[str, CustomFunctionRuntimeDeclaration],
        removed_persisted_names: set[str],
    ) -> None:
        del removed_persisted_names
        if name not in incoming_names:
            retained_declarations[name] = declaration


@dataclass(frozen=True, slots=True)
class CustomFunctionRuntimeDeclaration:
    """One projected custom function together with its source lifetime."""

    metadata: FunctionMetadata
    lifetime: type[CustomFunctionLifetime]

    def require_source_namespace(
        self,
        namespace: CustomFunctionSourceNamespace,
    ) -> None:
        """Require this exact canonical namespace, with the declared source lifetime."""
        if vars(self.metadata.func).get(namespace.export_attribute) is not namespace:
            raise RuntimeError(
                "Custom source namespace changed; recompile the pipeline."
            )
        self.lifetime.require_current_source(namespace.source)


class CustomFunctionRuntimeRegistry:
    """Atomic process projection of custom-function declarations.

    This owner serializes source lifecycle operations with public-module,
    prepared-heap, and metadata publication. Callers prepare declarations
    before entering the publication boundary; readers therefore observe either
    the old projection or the complete replacement, never a partially updated view.
    """

    _declarations_by_name: ClassVar[dict[str, CustomFunctionRuntimeDeclaration]] = {}
    _published_exports: ClassVar[dict[str, Callable]] = {}
    _preparation_outcomes: ClassVar[dict[CustomFunctionSource, Future[FunctionMetadata]]] = {}
    _preparation_threads: ClassVar[dict[CustomFunctionSource, int]] = {}
    _source_revision: CustomFunctionSourceRevision | None = None
    _export_module: ClassVar[ModuleType | None] = None
    _source_manager_type: ClassVar[type | None] = None
    _startup_heap_prepared = False
    _startup_heap_frozen = False
    _lock = threading.RLock()

    @classmethod
    def freeze_prepared_catalog_once(cls, inventory_lock: threading.RLock) -> None:
        """Exclude the prepared startup graph from later cyclic collections.

        Catalog and custom-source locks follow the existing inventory-first
        order; retirement needs only the source lifecycle lock.
        """
        with inventory_lock, cls._lock:
            if cls._startup_heap_prepared:
                return
            gc.collect()
            gc.freeze()
            cls._startup_heap_prepared = True
            cls._startup_heap_frozen = True

    @classmethod
    def release_prepared_catalog(cls) -> None:
        """Thaw before a captured source graph or endpoint is retired.

        Custom declaration mutations already hold this reentrant lifecycle
        lock. Do not acquire the inventory lock here and reverse its order.
        """
        with cls._lock:
            if cls._startup_heap_frozen:
                gc.unfreeze()
                cls._startup_heap_frozen = False

    @classmethod
    def bind_export_module(cls, module: ModuleType) -> None:
        cls._export_module = module

    @classmethod
    def _require_export_module(cls) -> ModuleType:
        if cls._export_module is None:
            raise RuntimeError(
                "CustomFunctionRuntimeRegistry export module not bound."
            )
        return cls._export_module

    @classmethod
    def bind_source_manager(cls, manager_type: type) -> None:
        cls._source_manager_type = manager_type

    @classmethod
    def _require_source_manager(cls) -> type:
        if cls._source_manager_type is None:
            raise RuntimeError(
                "CustomFunctionRuntimeRegistry source manager not bound."
            )
        return cls._source_manager_type

    @classmethod
    def _canonical_metadata_for_publication(
        cls,
        metadata: FunctionMetadata,
    ) -> FunctionMetadata:
        """Retain an exact source owner recreated after preparation selected it."""
        revision = cls._declaration_revision(metadata)
        if revision is None:
            return metadata
        declaration = cls.declaration_for_source(
            CustomFunctionSource(metadata.original_name, revision)
        )
        return metadata if declaration is None else declaration.metadata

    @classmethod
    def declaration_for_source(
        cls,
        source: CustomFunctionSource,
    ) -> CustomFunctionRuntimeDeclaration | None:
        """Return the canonical declaration for this exact source, if published."""
        with cls._lock:
            declaration = cls._declarations_by_name.get(source.function_name)
            if declaration is None:
                return None
            if cls._declaration_revision(
                declaration.metadata
            ) != source.content_sha256 or not cls.owns_published_export(
                source.function_name
            ):
                return None
            return declaration

    @classmethod
    def published_sources_for_content(
        cls, content_sha256: str, *, function_name: str | None = None,
    ) -> tuple[CustomFunctionSource, ...]:
        """Observe existing exact declarations without loading or evaluating source."""
        with cls._lock:
            sources = tuple(
                CustomFunctionSource(name, content_sha256)
                for name, declaration in cls._declarations_by_name.items()
                if (function_name is None or name == function_name)
                and cls._declaration_revision(declaration.metadata) == content_sha256
            )
            return tuple(
                source
                for source in sources
                if cls.declaration_for_source(source) is not None
            )

    @classmethod
    @contextmanager
    def lifecycle(cls):
        """Serialize one source mutation or lazy-load transaction."""
        with cls._lock:
            yield

    @classmethod
    def metadata_by_name(cls) -> Mapping[str, FunctionMetadata]:
        """Return a stable snapshot of the custom metadata view."""
        with cls._lock:
            return {
                name: declaration.metadata
                for name, declaration in cls._declarations_by_name.items()
            }

    @classmethod
    def metadata_for_name(cls, name: str) -> FunctionMetadata | None:
        """Load at most this source through the existing preparation/publication owner."""
        with cls._lock:
            declaration = cls._declarations_by_name.get(name)
            if declaration is not None:
                return declaration.metadata

        manager_type = cls._source_manager_type
        if manager_type is None:
            return None
        manager_type(create_storage=False).load_custom_function(
            name, clear_caches=False, publish_only_if_missing=True,
        )
        with cls._lock:
            declaration = cls._declarations_by_name.get(name)
            return None if declaration is None else declaration.metadata

    @classmethod
    def require_current_metadata(cls, metadata: FunctionMetadata) -> None:
        """Reject removed, replaced, displaced or changed-on-disk source claims."""
        with cls._lock:
            declaration = cls._declarations_by_name.get(metadata.original_name)
            if declaration is None or declaration.metadata is not metadata:
                raise RuntimeError(
                    "Custom function declaration changed; recompile the pipeline."
                )
            if not cls.owns_published_export(metadata.original_name):
                raise RuntimeError(
                    "Custom function public export changed; recompile the pipeline."
                )
            revision = cls._declaration_revision(metadata)
            if revision is not None:
                declaration.lifetime.require_current_source(
                    CustomFunctionSource(metadata.original_name, revision)
                )

    @classmethod
    def metadata_for_callable(cls, func: Callable) -> FunctionMetadata | None:
        """Return the exact custom metadata claim for one wrapper declaration."""
        declared = inspect.unwrap(func)
        with cls._lock:
            for declaration in cls._declarations_by_name.values():
                metadata = declaration.metadata
                if inspect.unwrap(metadata.func) is declared:
                    return metadata
        return None

    @classmethod
    def prepare_source_once(
        cls,
        source: CustomFunctionSource,
        factory: Callable[[], FunctionMetadata],
    ) -> FunctionMetadata:
        """Share one preparation outcome for one exact persisted source revision."""
        current_thread = threading.get_ident()
        with cls._lock:
            published = cls.declaration_for_source(source)
            if published is not None:
                return published.metadata
            for stale_key in tuple(cls._preparation_outcomes):
                if (
                    stale_key.function_name == source.function_name
                    and stale_key != source
                ):
                    cls.release_prepared_catalog()
                    cls._preparation_outcomes.pop(stale_key, None)
                    cls._preparation_threads.pop(stale_key, None)
            outcome = cls._preparation_outcomes.get(source)
            prepares = outcome is None
            if outcome is None:
                outcome = CustomFunctionPreparationFuture()
                cls._preparation_outcomes[source] = outcome
                cls._preparation_threads[source] = current_thread
            elif (
                not outcome.done()
                and cls._preparation_threads.get(source) == current_thread
            ):
                raise RuntimeError(
                    f"Recursive preparation of custom function {source.function_name!r} "
                    "for the same source revision is not supported."
                )

        if prepares:
            try:
                outcome.set_result(factory())
            except BaseException as exc:
                outcome.set_exception(exc)
            finally:
                with cls._lock:
                    cls._preparation_threads.pop(source, None)
        prepared = outcome.result()
        with cls._lock:
            published = cls.declaration_for_source(source)
            return prepared if published is None else published.metadata

    @classmethod
    def publish(
        cls,
        metadata: FunctionMetadata,
        lifetime: type[CustomFunctionLifetime],
    ) -> None:
        """Publish one prepared declaration with its exact source lifetime."""
        with cls._lock:
            metadata = cls._canonical_metadata_for_publication(metadata)
            cls._publish_locked(metadata, lifetime)
            lifetime.handle_publish(cls)

    @classmethod
    def ensure_can_publish(cls, metadata: FunctionMetadata) -> None:
        """Fail unless ``metadata`` may claim its public package export."""
        with cls._lock:
            cls._ensure_declaration_available_locked(metadata.original_name)
            cls._ensure_export_available_locked(metadata.original_name)

    @classmethod
    def ensure_can_publish_persisted(cls, metadata: FunctionMetadata) -> None:
        """Fail unless a persisted source may take its name when all are replaced."""
        with cls._lock:
            function_name = metadata.original_name
            cls._ensure_export_available_locked(function_name)
            existing = cls._declarations_by_name.get(function_name)
            if (
                existing is not None
                and existing.lifetime is EphemeralLifetime
                and cls._declaration_revision(existing.metadata)
                != cls._declaration_revision(metadata)
            ):
                raise ValueError(
                    f"Persisted custom function {function_name!r} conflicts with "
                    "an ephemeral declaration in this process."
                )

    @classmethod
    def ensure_can_replace(
        cls,
        old_name: str,
        metadata: FunctionMetadata,
    ) -> None:
        """Fail unless a replacement can retain or claim its package export."""
        with cls._lock:
            cls._ensure_declaration_available_locked(
                metadata.original_name,
                replacing_name=old_name,
            )
            cls._ensure_export_available_locked(
                metadata.original_name,
                replacing_name=old_name,
            )

    @classmethod
    def owns_published_export(cls, function_name: str) -> bool:
        """Return whether the runtime owns the exact current package export."""
        with cls._lock:
            published = cls._published_exports.get(function_name)
            if published is None:
                return False
            custom_functions = cls._require_export_module()
            return vars(custom_functions).get(function_name) is published

    @classmethod
    def replace(cls, old_name: str, metadata: FunctionMetadata) -> None:
        """Atomically replace one runtime declaration, including a rename."""
        with cls._lock:
            metadata = cls._canonical_metadata_for_publication(metadata)
            new_name = metadata.original_name
            cls._ensure_export_available_locked(
                new_name,
                replacing_name=old_name,
            )
            cls.release_prepared_catalog()
            cls._declarations_by_name.pop(old_name, None)
            if old_name != new_name:
                cls._remove_preparation_outcomes_locked(old_name)
                cls._remove_module_exports_locked((old_name,))
            cls._publish_locked(metadata, PersistedLifetime)
            cls._source_revision = None

    @classmethod
    def replace_all(
        cls,
        metadata_by_name: Mapping[str, FunctionMetadata],
        revision: CustomFunctionSourceRevision,
    ) -> None:
        """Replace persisted declarations while retaining ephemeral owners."""
        with cls._lock:
            metadata_by_name = {
                name: cls._canonical_metadata_for_publication(metadata)
                for name, metadata in metadata_by_name.items()
            }
            for metadata in metadata_by_name.values():
                cls.ensure_can_publish_persisted(metadata)
            ephemeral_declarations: dict[str, CustomFunctionRuntimeDeclaration] = {}
            removed_persisted_names: set[str] = set()
            for name, declaration in cls._declarations_by_name.items():
                declaration.lifetime.apply_persisted_reload(
                    name,
                    declaration,
                    metadata_by_name,
                    retained_declarations=ephemeral_declarations,
                    removed_persisted_names=removed_persisted_names,
                )

            previous_names = tuple(cls._declarations_by_name)
            for function_name in removed_persisted_names:
                cls._remove_preparation_outcomes_locked(function_name)
            cls._remove_module_exports_locked(previous_names)
            cls._declarations_by_name = {
                **ephemeral_declarations,
                **{
                    name: CustomFunctionRuntimeDeclaration(
                        metadata=metadata,
                        lifetime=PersistedLifetime,
                    )
                    for name, metadata in metadata_by_name.items()
                },
            }
            for declaration in cls._declarations_by_name.values():
                cls._publish_module_export_locked(declaration.metadata)
            cls._source_revision = revision

    @classmethod
    def remove(cls, function_name: str) -> None:
        """Remove one runtime projection and its public module export."""
        with cls._lock:
            cls._remove_preparation_outcomes_locked(function_name)
            cls._remove_module_exports_locked((function_name,))
            declaration = cls._declarations_by_name.pop(function_name, None)
            if declaration is not None:
                declaration.lifetime.handle_remove(cls)

    @classmethod
    def clear(cls) -> None:
        """Clear every derived runtime projection and source revision."""
        with cls._lock:
            function_names = tuple(cls._declarations_by_name)
            cls._remove_module_exports_locked(function_names)
            cls._declarations_by_name.clear()
            cls._preparation_outcomes.clear()
            cls._preparation_threads.clear()
            cls._source_revision = None

    @classmethod
    def source_revision(cls) -> CustomFunctionSourceRevision | None:
        """Return the persisted source revision projected into this process."""
        with cls._lock:
            return cls._source_revision

    @classmethod
    def _publish_locked(
        cls,
        metadata: FunctionMetadata,
        lifetime: type[CustomFunctionLifetime],
    ) -> None:
        existing = cls._declarations_by_name.get(metadata.original_name)
        replacing_name = (
            metadata.original_name
            if existing is not None and existing.metadata is metadata
            else None
        )
        cls._ensure_declaration_available_locked(
            metadata.original_name, replacing_name=replacing_name
        )
        cls._ensure_export_available_locked(metadata.original_name)
        cls._declarations_by_name[metadata.original_name] = (
            CustomFunctionRuntimeDeclaration(
                metadata=metadata,
                lifetime=lifetime,
            )
        )
        cls._publish_module_export_locked(metadata)

    @classmethod
    def _ensure_declaration_available_locked(
        cls,
        function_name: str,
        *,
        replacing_name: str | None = None,
    ) -> None:
        existing = cls._declarations_by_name.get(function_name)
        if existing is None or function_name == replacing_name:
            return
        raise ValueError(f"Custom function {function_name!r} already exists.")

    @staticmethod
    def _declaration_revision(metadata: FunctionMetadata) -> str | None:
        return vars(metadata.func).get(FunctionContractAttribute.declaration_revision)

    @classmethod
    def _remove_preparation_outcomes_locked(cls, function_name: str) -> None:
        """Forget source outcomes when their persisted declaration is removed."""
        cls.release_prepared_catalog()

        for key in tuple(cls._preparation_outcomes):
            if key.function_name == function_name:
                cls._preparation_outcomes.pop(key, None)
                cls._preparation_threads.pop(key, None)

    @classmethod
    def _ensure_export_available_locked(
        cls,
        function_name: str,
        *,
        replacing_name: str | None = None,
    ) -> None:
        """Protect public attributes owned outside the custom runtime."""
        custom_functions = cls._require_export_module()
        namespace = vars(custom_functions)
        if function_name not in namespace:
            return
        current = namespace[function_name]
        published = cls._published_exports.get(function_name)
        if published is not None and current is published:
            return
        if replacing_name == function_name:
            replacing = cls._declarations_by_name.get(replacing_name)
            if replacing is not None and current is replacing.metadata.func:
                return
        raise ValueError(
            f"Custom function {function_name!r} conflicts with existing public "
            "package export owned outside the custom-function runtime."
        )

    @classmethod
    def _publish_module_export_locked(cls, metadata: FunctionMetadata) -> None:
        custom_functions = cls._require_export_module()
        setattr(custom_functions, metadata.original_name, metadata.func)
        cls._published_exports[metadata.original_name] = metadata.func

    @classmethod
    def _remove_module_exports_locked(cls, function_names: tuple[str, ...]) -> None:
        custom_functions = cls._require_export_module()
        cls.release_prepared_catalog()
        namespace = vars(custom_functions)
        for function_name in function_names:
            published = cls._published_exports.pop(function_name, None)
            if published is not None and namespace.get(function_name) is published:
                namespace.pop(function_name, None)
