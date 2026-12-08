from __future__ import annotations

from abc import ABC
from dataclasses import dataclass, field
from typing import ClassVar, List, Optional, Sequence

from metaclass_registry import AutoRegisterMeta

from openhcs.core.progress.execution_runtime_projection import ExecutionRuntimeProjection
from openhcs.core.progress.projection import (
    SubjectRuntimeProjection,
    SubjectRuntimeState,
)


@dataclass(frozen=True)
class RuntimeTreeNodeIdentity:
    """Typed identity inputs used by runtime tree node declarations."""

    node_id: str
    subject_name: str | None = None
    worker_slot: str | None = None
    axis_id: str | None = None
    step_index: int | None = None
    step_name: str | None = None

    def for_identity_label_for(self) -> str:
        """Handle identity presence for StepProgressTreeNode.label_for."""
        if self.step_index is None:
            return self.step_name or self.node_id
        step_name = self.step_name or f'Step {self.step_index + 1}'
        return f'🔧 {self.step_index + 1} - {step_name}'


class ExplicitPercentRuntimeTreeNode:
    """Runtime tree node whose percent is carried directly by the node."""

    @classmethod
    def aggregate_percent(
        cls,
        *,
        node_percent: float,
        child_percents: Sequence[float],
    ) -> float:
        return node_percent


class RuntimeTreeNodeDeclarationBase(
    ExplicitPercentRuntimeTreeNode,
    ABC,
    metaclass=AutoRegisterMeta,
):
    """Semantic declaration for one runtime/progress tree node kind."""

    __registry_key__ = "node_kind"
    __skip_if_no_key__ = True
    __registry__: ClassVar[dict[str, type[RuntimeTreeNodeDeclarationBase]]] = {}

    node_kind: ClassVar[str | None] = None
    sort_order: ClassVar[int] = 0

    @classmethod
    def require_node_kind(cls) -> str:
        if cls.node_kind is None:
            raise TypeError(f"{cls.__name__} does not declare a runtime node kind.")
        return cls.node_kind

    @classmethod
    def for_node_kind(cls, node_kind: str) -> type[RuntimeTreeNodeDeclarationBase]:
        return cls.__registry__[node_kind]

    @classmethod
    def info_for(cls, node: RuntimeTreeNode) -> str:
        return f"{node.percent:.1f}%"

    @classmethod
    def label_for(cls, identity: RuntimeTreeNodeIdentity) -> str:
        return identity.node_id

    @classmethod
    def to_abi_node_type(cls) -> str:
        return cls.require_node_kind()


class MeanPercentRuntimeTreeNode:
    """Runtime tree node whose percent is the mean of child percents."""

    @classmethod
    def aggregate_percent(
        cls,
        *,
        node_percent: float,
        child_percents: Sequence[float],
    ) -> float:
        if not child_percents:
            return 0.0
        return sum(child_percents) / len(child_percents)


class SubjectProgressTreeNode(MeanPercentRuntimeTreeNode, RuntimeTreeNodeDeclarationBase):
    node_kind = "subject"
    sort_order = 0

    @classmethod
    def label_for(cls, identity: RuntimeTreeNodeIdentity) -> str:
        return f"📋 {identity.subject_name or identity.node_id}"


class WorkerProgressTreeNode(
    MeanPercentRuntimeTreeNode, RuntimeTreeNodeDeclarationBase
):
    node_kind = "worker"
    sort_order = 10

    @classmethod
    def label_for(cls, identity: RuntimeTreeNodeIdentity) -> str:
        return f"Worker {identity.worker_slot or identity.node_id}"


class LabelForRuntimeTreeNodeDeclarationBase(RuntimeTreeNodeDeclarationBase):
    """Shared label_for override beneath RuntimeTreeNodeDeclarationBase."""

    @classmethod
    def label_for(cls, identity: RuntimeTreeNodeIdentity) -> str:
        return f"[{identity.axis_id or identity.node_id}]"


class PartitionProgressTreeNode(LabelForRuntimeTreeNodeDeclarationBase):
    node_kind = "partition"
    sort_order = 20


class StepProgressTreeNode(RuntimeTreeNodeDeclarationBase):
    node_kind = "step"
    sort_order = 30

    @classmethod
    def info_for(cls, node: RuntimeTreeNode) -> str:
        return node.info or f"{node.percent:.1f}%"

    @classmethod
    def label_for(cls, identity: RuntimeTreeNodeIdentity) -> str:
        return identity.for_identity_label_for()


class CompilationProgressTreeNode(LabelForRuntimeTreeNodeDeclarationBase):
    node_kind = "compilation"
    sort_order = 40


@dataclass
class RuntimeTreeNode:
    """Pure core runtime tree node."""

    node_id: str
    node_type: str
    label: str
    status: str
    info: str
    execution_id: str | None = None
    runtime_state: type[SubjectRuntimeState] | None = None
    percent: float = 0.0
    children: List[RuntimeTreeNode] = field(default_factory=list)
    declaration: type[RuntimeTreeNodeDeclarationBase] | None = field(
        default=None,
        repr=False,
    )

    def __post_init__(self) -> None:
        if self.declaration is None:
            self.declaration = RuntimeTreeNodeDeclarationBase.for_node_kind(
                self.node_type
            )
        elif self.node_type != self.declaration.require_node_kind():
            raise ValueError(
                f"Runtime node type mismatch: {self.node_type!r} does not match "
                f"{self.declaration.require_node_kind()!r}."
            )

    @classmethod
    def from_declaration(
        cls,
        *,
        declaration: type[RuntimeTreeNodeDeclarationBase],
        identity: RuntimeTreeNodeIdentity,
        status: str,
        info: str,
        execution_id: str | None = None,
        runtime_state: type[SubjectRuntimeState] | None = None,
        percent: float = 0.0,
        children: Optional[List[RuntimeTreeNode]] = None,
    ) -> RuntimeTreeNode:
        return cls(
            node_id=identity.node_id,
            node_type=declaration.to_abi_node_type(),
            label=declaration.label_for(identity),
            status=status,
            info=info,
            execution_id=execution_id,
            runtime_state=runtime_state,
            percent=percent,
            children=children or [],
            declaration=declaration,
        )

    @property
    def require_declaration(self) -> type[RuntimeTreeNodeDeclarationBase]:
        if self.declaration is None:
            raise ValueError(f"Runtime node {self.node_id!r} has no declaration.")
        return self.declaration


@dataclass(frozen=True)
class RuntimeTreeProjection:
    """Core runtime tree projection."""

    roots: tuple[RuntimeTreeNode, ...]
    runtime: ExecutionRuntimeProjection


class RuntimeTreeStatusProjector:
    """Own percent aggregation and parent status projection."""

    def finalize_subject_node(self, node: RuntimeTreeNode) -> None:
        self.aggregate_percent_recursive(node)
        if self.all_leaves_queued(node):
            node.status = "⏳ Queued"
        self.apply_node_info_text(node)

    def finalize_projected_subject_node(
        self,
        node: RuntimeTreeNode,
        *,
        subject_projection: SubjectRuntimeProjection,
    ) -> None:
        self.aggregate_percent_recursive(node)
        if subject_projection.status_label:
            node.status = subject_projection.status_label
            node.percent = subject_projection.percent
        elif self.all_leaves_queued(node):
            node.status = "⏳ Queued"
        self.apply_node_info_text(node)
        node.info = subject_projection.queued_percent_info(node.percent, node.info)

    def aggregate_percent_recursive(self, node: RuntimeTreeNode) -> float:
        if not node.children:
            return node.percent
        child_values = [
            self.aggregate_percent_recursive(child) for child in node.children
        ]
        node.percent = node.require_declaration.aggregate_percent(
            node_percent=node.percent,
            child_percents=child_values,
        )
        return node.percent

    def apply_node_info_text(self, node: RuntimeTreeNode) -> None:
        node.info = node.require_declaration.info_for(node)
        for child in node.children:
            self.apply_node_info_text(child)

    @staticmethod
    def all_leaves_queued(node: RuntimeTreeNode) -> bool:
        return node.runtime_state.all_leaves_queued(node.children)


class RuntimeTreeNodeFactory:
    """Own construction of runtime tree model nodes."""

    def make_runtime_node(
        self,
        *,
        declaration: type[RuntimeTreeNodeDeclarationBase],
        identity: RuntimeTreeNodeIdentity,
        status: str,
        info: str,
        execution_id: str | None = None,
        runtime_state: type[SubjectRuntimeState] | None = None,
        percent: float = 0.0,
        children: Optional[List[RuntimeTreeNode]] = None,
    ) -> RuntimeTreeNode:
        return RuntimeTreeNode.from_declaration(
            declaration=declaration,
            identity=identity,
            status=status,
            info=info,
            execution_id=execution_id,
            runtime_state=runtime_state,
            percent=percent,
            children=children,
        )

    def make_step_node(
        self,
        *,
        axis_id: str,
        step_idx: int,
        step_name: str,
        status: str,
        info: str,
        percent: float,
    ) -> RuntimeTreeNode:
        return self.make_runtime_node(
            declaration=StepProgressTreeNode,
            identity=RuntimeTreeNodeIdentity(
                node_id=f"{axis_id}_step_{step_idx}",
                axis_id=axis_id,
                step_index=step_idx,
                step_name=step_name,
            ),
            status=status,
            info=info,
            percent=percent,
        )

    def make_partition_progress_node(
        self,
        *,
        axis_id: str,
        status: str,
        runtime_state: type[SubjectRuntimeState],
        percent: float,
        children: List[RuntimeTreeNode],
    ) -> RuntimeTreeNode:
        return self.make_runtime_node(
            declaration=PartitionProgressTreeNode,
            identity=RuntimeTreeNodeIdentity(node_id=axis_id, axis_id=axis_id),
            status=status,
            info="",
            runtime_state=runtime_state,
            percent=percent,
            children=children,
        )
