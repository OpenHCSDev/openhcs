"""Axis-scoped compiler session for pipeline compilation stages."""

from __future__ import annotations

from dataclasses import dataclass, field, fields, is_dataclass, replace
from pathlib import Path
from typing import Any, Mapping, MutableMapping, get_type_hints

from objectstate import DataclassFieldAccess


from openhcs.core.callable.function_pattern_syntax import (
    ABSOLUTE_ONLY_PATH_RESOLVER,
    DeclaredPathResolver,
)
from openhcs.core.pipeline.resolved_pipeline_definition import ResolvedPipelineDefinition
from openhcs.core.source.source_metadata import SourceMetadataFields
from openhcs.core.source.source_workspace_projection import VirtualWorkspaceSourceProjection
from openhcs.core.payload.vfs_protocol import DatasetPathDeclaration
from openhcs.core.config.pipeline_config import GlobalPipelineConfig
from openhcs.core.context.processing_context import CompilingContext
from openhcs.core.execution.compiled_step_plan import CompiledStepPlan
from openhcs.core.payload.vfs_protocol import FileManagerLike


@dataclass(frozen=True)
class CompilationDatasetScope:
    """Plate-root identity used for compiler ObjectState scopes and paths."""

    path: Path

    def __post_init__(self) -> None:
        if not self.path.is_absolute():
            raise ValueError(
                f"Compilation plate scope must be absolute, got {self.path}."
            )

    @classmethod
    def from_context(cls, context: CompilingContext) -> CompilationDatasetScope:
        return context.for_context_from_context(cls)

    @classmethod
    def from_path(cls, dataset_root: Path | str) -> CompilationDatasetScope:
        return cls(Path(dataset_root))

    @property
    def object_state_scope_id(self) -> str:
        return str(self.path)

    def resolve_address(
        self,
        value: str | Path,
        *,
        filemanager: FileManagerLike,
        backend: str,
    ) -> Path:
        """Resolve one address through VFS with this exact plate base."""

        resolved = Path(
            filemanager.resolve_address(
                value,
                backend,
                base_path=self.path,
            )
        )
        if not resolved.is_absolute():
            raise ValueError(
                "VFS path resolution must return an absolute address: "
                f"{value!r} -> {resolved}."
            )
        return resolved


@dataclass(frozen=True)
class CompilationPathResolver(DeclaredPathResolver):
    """Resolve declaration-owned paths for one compilation plate."""

    dataset_scope: CompilationDatasetScope
    filemanager: FileManagerLike
    backend: str

    def resolve_contract_paths(
        self,
        contract: Any,
        kwargs: Mapping[str, object],
    ) -> dict[str, object]:
        return contract.resolve_declared_paths(kwargs, self)

    def resolve(
        self,
        value: str | Path,
        declaration: DatasetPathDeclaration,
        *,
        owner: str,
    ) -> Path:
        try:
            target = self.dataset_scope.resolve_address(
                value,
                filemanager=self.filemanager,
                backend=self.backend,
            )
            declaration.validate_target(
                target,
                filemanager=self.filemanager,
                backend=self.backend,
            )
            return target
        except Exception as error:
            error.add_note(
                f"While resolving {owner}: authored={value!r}, "
                f"dataset_root={self.dataset_scope.path}, backend={self.backend!r}."
            )
            raise


def resolve_declared_dataclass_paths(
    value: Any,
    resolver: CompilationPathResolver,
    *,
    owner: str,
) -> Any:
    """Return an immutable dataclass copy with declared paths resolved."""

    if not is_dataclass(value) or isinstance(value, type):
        return value
    annotations = get_type_hints(type(value), include_extras=True)
    replacements: dict[str, object] = {}
    for dataclass_field in fields(value):
        field_value = DataclassFieldAccess.raw_value(value, dataclass_field.name)
        declaration = DatasetPathDeclaration.from_annotation(
            annotations.get(dataclass_field.name)
        )
        if declaration is not None and field_value is not None:
            if not isinstance(field_value, (str, Path)):
                raise TypeError(
                    f"{owner}.{dataclass_field.name} declares a plate path but "
                    f"contains {type(field_value).__name__}."
                )
            resolved_value = resolver.resolve(
                field_value,
                declaration,
                owner=f"{owner}.{dataclass_field.name}",
            )
        else:
            resolved_value = resolve_declared_dataclass_paths(
                field_value,
                resolver,
                owner=f"{owner}.{dataclass_field.name}",
            )
        if resolved_value is not field_value:
            replacements[dataclass_field.name] = resolved_value
    return replace(value, **replacements) if replacements else value


@dataclass(slots=True)
class CompilationSession:
    """Compiler boundary for one ProcessingContext.

    The session is not a dict wrapper. It owns the invariants tying together the
    resolved pipeline declaration, context, and mutable
    compiled-plan map for one axis or sequential-combination context.
    """

    context: CompilingContext
    pipeline: ResolvedPipelineDefinition
    orchestrator: PipelineOrchestrator
    global_config: GlobalPipelineConfig
    plans: MutableMapping[int, CompiledStepPlan]
    source_workspace_projection: VirtualWorkspaceSourceProjection
    path_resolver: DeclaredPathResolver = ABSOLUTE_ONLY_PATH_RESOLVER
    metadata_writer: bool = False
    dataset_scope: CompilationDatasetScope | None = None
    is_zmq_execution: bool = False

    _source_literal_field_types: Mapping[str, type[object] | None] | None = field(
        default=None, init=False, repr=False
    )

    @classmethod
    def from_context(
        cls,
        *,
        context: CompilingContext,
        pipeline: ResolvedPipelineDefinition,
        orchestrator: PipelineOrchestrator,
        global_config: GlobalPipelineConfig,
        source_workspace_projection: VirtualWorkspaceSourceProjection | None = None,
        path_resolver: DeclaredPathResolver = ABSOLUTE_ONLY_PATH_RESOLVER,
        metadata_writer: bool = False,
        dataset_root: Path | None = None,
        is_zmq_execution: bool = False,
    ) -> CompilationSession:
        plans = context.require_step_plans()
        return cls(
            context=context,
            pipeline=pipeline,
            orchestrator=orchestrator,
            global_config=global_config,
            plans=plans,
            source_workspace_projection=(
                VirtualWorkspaceSourceProjection.empty(context.dataset_root)
                if source_workspace_projection is None
                else source_workspace_projection
            ),
            path_resolver=path_resolver,
            metadata_writer=metadata_writer,
            dataset_scope=(
                CompilationDatasetScope.from_path(dataset_root)
                if dataset_root is not None
                else None
            ),
            is_zmq_execution=is_zmq_execution,
        )

    def __post_init__(self) -> None:
        if self.dataset_scope is None and self.context.dataset_root is not None:
            self.dataset_scope = CompilationDatasetScope.from_context(self.context)

    @property
    def axis_id(self) -> str:
        return self.context.axis_id

    @property
    def dataset_root(self) -> Path | None:
        if self.dataset_scope is None:
            return None
        return self.dataset_scope.path

    @property
    def realized_source_metadata(
        self,
    ) -> tuple[SourceMetadataMapping, ...] | None:
        """Return the axis-scoped source metadata realized for this compilation."""

        metadata = tuple(
            self.source_workspace_projection.source_metadata_by_path.values()
        )
        return metadata or None

    @property
    def source_literal_field_types(self) -> Mapping[str, type[object] | None]:
        """Admit literal types once from this session's captured source projection."""
        if self._source_literal_field_types is None:
            self._source_literal_field_types = SourceMetadataFields.literal_field_types(
                self.realized_source_metadata or ()
            )
        return self._source_literal_field_types

    @property
    def step_count(self) -> int:
        return len(self.pipeline.steps)

    def plan(self, index: int) -> CompiledStepPlan:
        try:
            return self.plans[index]
        except KeyError as exc:
            raise ValueError(
                f"Missing compiled plan for step {index} ({self.pipeline.steps[index].name})."
            ) from exc

    def main_flow_plan_ancestry(
        self,
        index: int,
    ) -> tuple[CompiledStepPlan, ...]:
        """Return one compiled plan and its main-flow producer ancestry."""

        ancestry: list[CompiledStepPlan] = []
        visited: set[int] = set()
        current_index = index
        while True:
            if current_index in visited:
                raise ValueError(
                    f"Compiled main-flow dependency cycle includes step {current_index}."
                )
            visited.add(current_index)
            current = self.plan(current_index)
            ancestry.append(current)
            source_step_index = current.main_input_dependency.predecessor_step_index()
            if source_step_index is None:
                return tuple(ancestry)
            current_index = source_step_index
