from __future__ import annotations

from abc import ABC
from dataclasses import dataclass
from typing import ClassVar

from metaclass_registry import AutoRegisterMeta

from openhcs.agent.dto.common import NamedDescriptionFields
from openhcs.agent.dto.config import DefaultReprRequiredMixin
from openhcs.core.artifacts.streaming import AutomaticStreaming


class FunctionParameterSource(ABC, metaclass=AutoRegisterMeta):
    """Who supplies one callable parameter, as agent-facing docs describe it.

    Each source is a subclass; ``name`` is its spelling on the wire.
    """

    __registry_key__ = "name"
    __skip_if_no_key__ = True

    name: ClassVar[str | None] = None
    runtime_description: ClassVar[str] = ""
    """Why the agent must not pass this parameter; empty when the agent passes it."""
    detail_section_order: ClassVar[int] = 1
    detail_section_title: ClassVar[str] = "Runtime inputs:"

    @classmethod
    def render_detail_line(cls, renderer: type, parameter: FunctionParameterSpec) -> str:
        """Render one parameter line in function-detail output."""
        return renderer._runtime_parameter_line(parameter)

    @classmethod
    def is_required_parameter(cls, *, has_default: bool) -> bool:
        """Whether callers must supply this parameter when no default is declared."""
        del has_default
        return False

    @classmethod
    def format_runtime_contract_help(
        cls,
        *,
        parameter_name: str,
        annotation: str,
        extra_lines: tuple[str, ...] = (),
    ) -> str | None:
        """Format OpenHCS-supplied parameter contract guidance, or None for agent kwargs."""
        pieces = [
            (
                "Function parameter contract: "
                f"{parameter_name} is supplied by OpenHCS "
                f"({cls.name}); do not pass it as a "
                "FunctionStep kwarg."
            )
        ]
        if annotation:
            pieces.append(f"- type: {annotation}")
        pieces.extend(extra_lines)
        return "\n".join(pieces)


class SuppliedByAgent(FunctionParameterSource):
    """The agent passes this parameter as a FunctionStep kwarg."""

    name = "agent"
    detail_section_order = 0
    detail_section_title = "Agent parameters:"

    @classmethod
    def render_detail_line(cls, renderer: type, parameter: FunctionParameterSpec) -> str:
        return renderer._parameter_line(parameter)

    @classmethod
    def is_required_parameter(cls, *, has_default: bool) -> bool:
        return not has_default

    @classmethod
    def format_runtime_contract_help(
        cls,
        *,
        parameter_name: str,
        annotation: str,
        extra_lines: tuple[str, ...] = (),
    ) -> str | None:
        del parameter_name, annotation, extra_lines
        return None


class SuppliedAtRuntime(FunctionParameterSource):
    """OpenHCS supplies this parameter during execution."""


class SuppliedFromPrimaryInput(SuppliedAtRuntime):
    name = "runtime_primary_input"
    runtime_description = (
        "Supplied by OpenHCS from the FunctionStep input image payload; do not "
        "pass this as a function kwarg."
    )


class SuppliedFromArtifactInput(SuppliedAtRuntime):
    name = "runtime_artifact_input"
    runtime_description = (
        "Supplied by OpenHCS from a declared artifact input during pipeline "
        "execution; do not pass this as a function kwarg."
    )


class SuppliedByRuntime(SuppliedAtRuntime):
    name = "runtime_parameter"
    runtime_description = (
        "Supplied by OpenHCS runtime execution infrastructure; do not pass this "
        "as a function kwarg."
    )


class SuppliedAsRuntimeAdapter(SuppliedAtRuntime):
    name = "runtime_adapter"
    runtime_description = (
        "Supplied by OpenHCS as a runtime adapter object; do not pass this as a "
        "function kwarg."
    )


@dataclass(frozen=True, slots=True, kw_only=True)
class FunctionParameterSpec(NamedDescriptionFields, DefaultReprRequiredMixin):
    annotation: str | None
    supplied_by: type[FunctionParameterSource] = SuppliedByAgent
    enum_import_path: str | None = None
    enum_members: tuple[str, ...] = ()

    def __post_init__(self) -> None:
        if not (
            isinstance(self.supplied_by, type)
            and issubclass(self.supplied_by, FunctionParameterSource)
        ):
            raise TypeError(
                "FunctionParameterSpec.supplied_by requires a "
                f"FunctionParameterSource class, got {self.supplied_by!r}."
            )

    def for_parameter_active_kwarg_context_lines(self, pieces) -> None:
        """Handle parameter presence for _active_kwarg_context_lines."""
        if self.default_repr is not None:
            pieces.append(f'default={self.default_repr}')


@dataclass(frozen=True, slots=True)
class FunctionArtifactSpec:
    name: str
    kind: str
    required: bool = True
    sidecar_role: str | None = None
    materialization_uses_source_identity_filename: bool = False
    viewer_streaming: str = AutomaticStreaming.name
    """The declared ``ViewerStreaming`` member's registered name."""


@dataclass(frozen=True, slots=True)
class CellProfilerArtifactBindingSummary:
    """One module-owned setting that declares a compile-time artifact term."""

    direction: str
    kind: str
    setting_names: tuple[str, ...]
    parameter_name: str
    runtime_parameter_name: str | None = None
    repeated: bool = False


@dataclass(frozen=True, slots=True)
class CellProfilerModuleDeclarationSummary:
    module_name: str
    declaration_class: str
    validated: bool
    function_names: tuple[str, ...]
    aliases: tuple[str, ...] = ()
    artifact_bindings: tuple[CellProfilerArtifactBindingSummary, ...] = ()
    exact_artifact_contract_requires_compilation: bool = True


@dataclass(frozen=True, slots=True)
class FunctionRuntimeContractSummary:
    callable_kind: str
    processing_contract: str | None = None
    runtime_bound_parameters: tuple[str, ...] = ()
    required_axis_roles: tuple[str, ...] = ()
    artifact_inputs: tuple[FunctionArtifactSpec, ...] = ()
    artifact_outputs: tuple[FunctionArtifactSpec, ...] = ()
    cellprofiler_module: CellProfilerModuleDeclarationSummary | None = None
    source_binding_rule: str | None = None
    materialization_rule: str | None = None
    measurement_rule: str | None = None
    pattern_compatibility_rule: str | None = None
