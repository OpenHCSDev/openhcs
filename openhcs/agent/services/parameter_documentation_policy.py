from __future__ import annotations

import inspect
from abc import ABC, abstractmethod
from collections.abc import Callable
from enum import Enum

from python_introspect import (
    UnifiedParameterAnalyzer,
    enum_import_path,
    enum_input_values,
    enum_member_names,
    parameter_exclusions,
)

from formbridge.services.help_document import HelpDocument
from formbridge.services.parameter_help_service import (
    dataclass_type_from_annotation,
    docstring_info_for_target,
)
from openhcs.agent.dto.function_parameter_dto import (
    FunctionParameterSource,
    FunctionParameterSpec,
    SuppliedAsRuntimeAdapter,
    SuppliedByAgent,
    SuppliedByRuntime,
    SuppliedFromArtifactInput,
    SuppliedFromPrimaryInput,
)
from openhcs.core.callable.callable_contract import CallableContract
from openhcs.core.callable.invocation_contract_providers import PipelineInvocationContractProviderAuthority


class SummaryView(ABC):
    """How much of a callable summary a catalog entry shows."""

    @classmethod
    @abstractmethod
    def bounded(cls, text: str) -> str:
        """Return ``text`` as this view shows it."""


class ParameterDocumentationPolicy:
    """Nominal policy for exposing callable parameters to agents."""

    variadic_kinds = frozenset(
        {inspect.Parameter.VAR_POSITIONAL, inspect.Parameter.VAR_KEYWORD}
    )

    def detail_doc(
        self,
        func: Callable,
        metadata_doc: str,
        contract: CallableContract | None = None,
    ) -> str | None:
        """Project authored prose from the original semantic callable owner.

        Runtime decorators can document controls that a host declaration removes.
        Their copied prose is not the public contract. Added parameter help stays
        on the final signature's typed parameter projection; request bindings
        remain semantic boundaries rather than being unwrapped to implementations.
        """
        callable_contract = contract or CallableContract.from_callable(func)
        doc = inspect.getdoc(callable_contract.resolve_raw_runtime_callable())
        if doc is not None:
            return doc
        if metadata_doc.strip():
            return metadata_doc
        return None

    def summary(
        self,
        func: Callable,
        metadata_doc: str,
        view: type[SummaryView],
        contract: CallableContract | None = None,
    ) -> str | None:
        doc = self.detail_doc(func, metadata_doc, contract)
        if doc is None:
            return None
        for line in doc.splitlines():
            stripped = line.strip()
            if stripped:
                return view.bounded(stripped)
        return None

    def should_document(
        self,
        name: str,
        parameter: inspect.Parameter,
        *,
        skip_keyword_bag: bool = False,
        hidden_names: frozenset[str] = frozenset(),
    ) -> bool:
        if name in hidden_names:
            return False
        if skip_keyword_bag and name == "kwargs":
            return False
        return parameter.kind not in self.variadic_kinds

    def visible_signature(
        self, func: Callable, contract: CallableContract | None = None
    ) -> inspect.Signature:
        sig = inspect.signature(func)
        supplied_by = self.supplied_by(func, contract)
        hidden_names = parameter_exclusions(func)
        visible_parameters = tuple(
            (
                parameter.replace(annotation=inspect.Parameter.empty)
                for name, parameter in sig.parameters.items()
                if self.should_document(
                    name, parameter, skip_keyword_bag=True, hidden_names=hidden_names
                )
                and issubclass(supplied_by[name], SuppliedByAgent)
            )
        )
        return sig.replace(parameters=visible_parameters)

    def parameter_specs(
        self, func: Callable, contract: CallableContract | None = None
    ) -> tuple[FunctionParameterSpec, ...]:
        sig = inspect.signature(func)
        supplied_by = self.supplied_by(func, contract)
        authored_descriptions = docstring_info_for_target(func).parameters or {}
        analyzed_parameters = UnifiedParameterAnalyzer.analyze(func)
        specs = []
        for name, parameter in sig.parameters.items():
            if not self.should_document(name, parameter):
                continue
            supplier = supplied_by[name]
            specs.append(
                FunctionParameterSpec(
                    name=name,
                    annotation=_format_annotation(parameter.annotation),
                    default_repr=_format_default(parameter.default),
                    required=supplier.is_required_parameter(
                        has_default=parameter.default is not inspect.Parameter.empty
                    ),
                    supplied_by=supplier,
                    description=self.parameter_description(
                        authored_descriptions.get(name),
                        supplier,
                        annotation=(
                            analyzed_parameters[name].param_type
                            if name in analyzed_parameters
                            else parameter.annotation
                        ),
                    ),
                    enum_import_path=enum_import_path(parameter.annotation),
                    enum_members=enum_member_names(parameter.annotation),
                    enum_values=enum_input_values(parameter.annotation),
                )
            )
        return tuple(specs)

    def agent_parameter_names(
        self, func: Callable, contract: CallableContract | None = None
    ) -> tuple[str, ...]:

        contract = contract or CallableContract.from_callable(func)
        sig = inspect.signature(func)
        supplied_by = self.supplied_by(func, contract)
        hidden_names = parameter_exclusions(func)
        ordinary = tuple(
            (
                name
                for name, parameter in sig.parameters.items()
                if self.should_document(name, parameter, hidden_names=hidden_names)
                and issubclass(supplied_by[name], SuppliedByAgent)
            )
        )
        runtime_names = (
            contract.runtime_owned_parameter_names
            | hidden_names
            | {contract.primary_input_parameter_name}
        )
        compile_only = tuple(
            name
            for name in PipelineInvocationContractProviderAuthority.compile_time_parameter_names(contract)
            if name not in runtime_names
        )
        return tuple(dict.fromkeys((*ordinary, *compile_only)))

    def supplied_by(
        self, func: Callable, contract: CallableContract | None = None
    ) -> dict[str, FunctionParameterSource]:
        sig = inspect.signature(func)
        callable_contract = contract or CallableContract.from_callable(func)
        hidden_names = parameter_exclusions(func)
        supplied_by = {
            name: SuppliedByAgent
            for name, parameter in sig.parameters.items()
            if self.should_document(name, parameter)
        }
        for name in hidden_names:
            if name in supplied_by:
                supplied_by[name] = SuppliedByRuntime
        primary_input_name = callable_contract.primary_input_parameter_name
        if primary_input_name in supplied_by:
            supplied_by[primary_input_name] = SuppliedFromPrimaryInput
        for name in callable_contract.artifact_input_parameter_names:
            if name in supplied_by:
                supplied_by[name] = SuppliedFromArtifactInput
        for name in callable_contract.runtime_bound_parameter_names:
            if name in supplied_by:
                supplied_by[name] = SuppliedByRuntime
        runtime_context_parameter = callable_contract.runtime_context_parameter
        if runtime_context_parameter in supplied_by:
            supplied_by[runtime_context_parameter] = (
                SuppliedByRuntime
            )
        runtime_adapter = callable_contract.runtime_adapter
        if (
            runtime_adapter is not None
            and runtime_adapter.parameter_name in supplied_by
        ):
            supplied_by[runtime_adapter.parameter_name] = (
                SuppliedAsRuntimeAdapter
            )
        return supplied_by

    def parameter_description(
        self,
        authored_description: str | None,
        supplier: FunctionParameterSource,
        *,
        annotation: object = inspect.Parameter.empty,
    ) -> str | None:
        """Compose declaration-owned field help with callable/runtime prose."""
        declaration = dataclass_type_from_annotation(annotation)
        if declaration is not None:
            document = HelpDocument.from_docstring_info(
                docstring_info_for_target(declaration)
            ).bounded()
            authored_description = "\n\n".join(
                part for part in (authored_description, document.content) if part
            )
        runtime_description = supplier.runtime_description
        if authored_description and runtime_description:
            return f"{authored_description.rstrip()} {runtime_description}"
        return authored_description or runtime_description or None


PARAMETER_DOCUMENTATION_POLICY = ParameterDocumentationPolicy()


def _format_annotation(annotation) -> str | None:
    if annotation is inspect.Parameter.empty:
        return None
    if isinstance(annotation, type):
        return annotation.__name__
    return str(annotation)


def _format_default(default) -> str | None:
    if default is inspect.Parameter.empty:
        return None
    if isinstance(default, Enum):
        return f"{type(default).__name__}.{default.name}"
    return repr(default)
