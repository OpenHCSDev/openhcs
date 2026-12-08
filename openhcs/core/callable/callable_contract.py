"""Typed callable contracts used by compiler phases.

This module centralizes metadata extraction from processing callables so the
compiler has one source of truth for memory and artifact declarations.
"""
from __future__ import annotations


import dataclasses
import inspect
from collections.abc import Callable, Iterable, MutableMapping
from dataclasses import dataclass
from pathlib import Path
from types import MappingProxyType
from typing import (
    Any,
    Mapping,
    get_args,
    get_type_hints,
)

from arraybridge import MemoryType
from python_introspect import (
    coerce_enum_member,
    declared_enum_type,
    enum_member_type,
    is_union_type,
    resolve_annotated,
    validate_annotation_value,
)

from openhcs.core.callable.callable_declaration_values import (
    CallableDeclaration,
    CallableNamespace,
)
from openhcs.core.callable.callable_declarations import (
    CallableContractRuntimeCache,
    CallableImportIdentity,
    ImagePayloadConsumption,
)
from openhcs.core.callable.callable_declared_fields import (
    DeclaredSignature,
    _is_function_reference,
)
from openhcs.core.callable.callable_request_binding import CallableSignature
from openhcs.core.callable.runtime_batch_executors import RuntimeBatchCallableFamily
from openhcs.core.config.pipeline_config import runtime_config_parameter
from openhcs.core.payload.aligned_image_slice_context import AlignedImageSliceContext
from openhcs.core.payload.aligned_image_stacks import AlignedImageStack
from openhcs.core.util.artifact_key_selection import ArtifactPlanKeySelector
from openhcs.core.artifacts.plans import ArtifactOutputPlan
from openhcs.core.artifacts.specs import ArtifactSpec, ArtifactSpecCollection
from openhcs.core.artifacts.kinds import ImageArtifactType
from openhcs.core.callable.function_contract_metadata import FunctionContractAttribute
from openhcs.core.payload.vfs_protocol import DatasetPathDeclaration
from openhcs.core.payload.aligned_image_payload import pack_aligned_image_outputs
from openhcs.core.payload.runtime_image_values import owned_runtime_value
from openhcs.core.payload.runtime_output_matching import split_runtime_output
from openhcs.core.payload.runtime_slice_projection import RuntimeSliceProjection
from openhcs.core.pipeline.annotation_checks import special_input_parameter_accepts_sequence
from openhcs.core.artifacts.plans import ArtifactSpecRef


@dataclass(frozen=True, kw_only=True)
class CallableContract(CallableDeclaration, ArtifactPlanKeySelector):
    """A callable's declaration bound to the callable it was read from.

    The declaration fields are inherited; this class adds the callable
    identity and what invoking it needs: the runtime callable, the semantic
    signature, kwarg validation and the positional return ABI.
    """

    func: Callable[..., object] | FunctionReference
    function_name: str
    module_name: str | None
    runtime_batch_executors: Mapping[RuntimeBatchExecutionDomain, Callable] | None = (
        None
    )

    canonical_return_output_specs: ArtifactSpecCollection = dataclasses.field(
        init=False,
        repr=False,
        compare=False,
    )
    trailing_return_output_specs: ArtifactSpecCollection = dataclasses.field(
        init=False,
        repr=False,
        compare=False,
    )
    _return_specs_by_ref: Mapping[ArtifactSpecRef, ArtifactSpec] = dataclasses.field(
        init=False,
        repr=False,
        compare=False,
    )
    canonical_return_output_refs: tuple[ArtifactSpecRef, ...] = dataclasses.field(
        init=False,
        repr=False,
        compare=False,
    )
    _trailing_return_output_refs: tuple[ArtifactSpecRef, ...] = dataclasses.field(
        init=False,
        repr=False,
        compare=False,
    )

    def __post_init__(self) -> None:
        """Capture the declared positional ABI once, before any returned values.

        A ref may fill a second return slot only when the declaration names
        that slot in ``repeated_return_slots``; any other repeat is rejected.
        """
        CallableDeclaration.__post_init__(self)
        outputs = self.artifact_outputs
        repeated_slots = frozenset(self.repeated_return_slots)
        by_ref: dict[ArtifactSpecRef, ArtifactSpec] = {}
        for position, spec in enumerate(outputs):
            ref = spec.ref()
            if position in repeated_slots:
                if by_ref.get(ref) != spec:
                    raise ValueError(
                        f"Callable return slot {position} is declared as a repeat, "
                        f"but no earlier slot declares {spec!r}."
                    )
                continue
            if ref in by_ref:
                raise ValueError(
                    f"Callable output ABI contains duplicate artifact ref {ref!r}."
                )
            by_ref[ref] = spec
        if any(position >= len(outputs) for position in repeated_slots):
            raise ValueError(
                f"Callable repeated return slots {self.repeated_return_slots!r} "
                f"exceed its {len(outputs)} declared output slot(s)."
            )
        canonical_count = self.execution_scope.canonical_return_count(
            outputs, ImageArtifactType
        )
        refs = tuple(spec.ref() for spec in outputs)
        object.__setattr__(
            self,
            "canonical_return_output_specs",
            ArtifactSpecCollection(outputs[:canonical_count]),
        )
        object.__setattr__(
            self,
            "trailing_return_output_specs",
            ArtifactSpecCollection(outputs[canonical_count:]),
        )
        object.__setattr__(
            self,
            "_return_specs_by_ref",
            MappingProxyType(by_ref),
        )
        object.__setattr__(
            self,
            "canonical_return_output_refs",
            refs[:canonical_count],
        )
        object.__setattr__(
            self,
            "_trailing_return_output_refs",
            refs[canonical_count:],
        )

    def __reduce__(
        self,
    ) -> tuple[Callable[..., CallableContract], tuple[Any, ...]]:
        """Serialize immutable mapping-backed executors across worker queues."""
        if self.runtime_batch_executors is None:
            return (
                _rebuild_callable_contract,
                (
                    type(self),
                    self.field_values(),
                    self.func,
                    self.function_name,
                    self.module_name,
                ),
            )
        return (
            _rebuild_callable_contract_with_executors,
            (
                type(self),
                self.field_values(),
                self.func,
                self.function_name,
                self.module_name,
                dict(self.runtime_batch_executors),
            ),
        )

    @classmethod
    def from_callable(
        cls,
        func: Callable[..., object] | FunctionReference,
    ) -> CallableContract:
        """Build a contract from callable attributes once at compiler boundary."""
        projection = CallableProjection.from_callable(func)
        declaration = CallableDeclaration.from_namespace(
            projection.namespace, projection.name,
        )
        if callable(projection.func):
            declaration = declaration.bound_to_callable(
                projection.func,
                context_declared=(
                    FunctionContractAttribute.runtime_context_parameter
                    in projection.namespace
                ),
            )
        return cls(
            **declaration.field_values(),
            func=func,
            function_name=projection.name,
            module_name=projection.module_name,
            runtime_batch_executors=RuntimeBatchCallableFamily(
                func=func,
                raw_processing_function=declaration.raw_processing_function,
            ).executors(),
        )

    @property
    def declaration(self) -> CallableDeclaration:
        """The declaration alone, without the callable it is bound to."""
        return CallableDeclaration(**self.field_values())

    @property
    def main_flow_outputs(self) -> ArtifactSpecCollection:
        """Return declared outputs eligible for the canonical image flow."""

        return ArtifactSpecCollection(
            spec for spec in self.artifact_outputs if spec.participates_in_main_flow
        )

    def contextualize_returned_canonical_output(
        self,
        returned_output: Any,
        *,
        plane_projection: RuntimePlaneAxisValueProjection | None = None,
    ) -> Any:
        """Attach the compiled canonical ABI to one exact returned image axis."""


        canonical_specs = self.canonical_return_output_specs.specs
        if len(canonical_specs) <= 1:
            return returned_output
        canonical_output, trailing_outputs = split_runtime_output(returned_output)
        canonical_output = owned_runtime_value(canonical_output)
        output_values = canonical_output.canonical_return_output_slices(
            canonical_specs=canonical_specs,
            function_name=self.function_name,
            plane_projection=plane_projection,
            slice_value_for_plane=RuntimeSliceProjection.value_for_slice,
        )
        if output_values is None:
            return returned_output
        if len(output_values) != len(canonical_specs):
            raise ValueError(
                f"{self.function_name} returned {len(output_values)} "
                "canonical output value(s) for "
                f"{len(canonical_specs)} compiled output spec(s)."
            )
        contextualized_output = pack_aligned_image_outputs(
            output_values,
            slice_contexts=AlignedImageSliceContext.main_flow_for_artifact_specs(
                canonical_specs
            ),
        )
        return (
            (contextualized_output, *trailing_outputs)
            if trailing_outputs
            else contextualized_output
        )

    def resolve_returned_output(
        self, returned_output: Any
    ) -> dict[ArtifactSpecRef, Any]:
        """Resolve every output in the callable ABI."""


        canonical_output, trailing_values = split_runtime_output(returned_output)
        trailing_specs = self.trailing_return_output_specs.specs
        if len(trailing_values) != len(trailing_specs):
            raise ValueError(
                "Runtime callable trailing return count does not match its "
                f"declared trailing output slots: {len(trailing_values)} != "
                f"{len(trailing_specs)}."
            )
        resolved: dict[ArtifactSpecRef, Any] = {}
        canonical_specs = self.canonical_return_output_specs.specs
        if len(canonical_specs) == 1:
            resolved[self.canonical_return_output_refs[0]] = canonical_output
        elif canonical_specs:
            if not isinstance(canonical_output, AlignedImageStack):
                raise TypeError(
                    "Multiple canonical output specs require an AlignedImageStack with "
                    "one exact named slice context per output."
                )
            resolved.update(
                canonical_output.output_values_for_artifact_specs(canonical_specs)
            )
        # A declared repeated slot refills its output; the first slot's value is kept.
        for ref, value in zip(
            self._trailing_return_output_refs, trailing_values, strict=True,
        ):
            resolved.setdefault(ref, value)
        return resolved

    def resolve_returned_plan_values(
        self,
        returned_output: Any,
        selected_output_plans: tuple[ArtifactOutputPlan, ...],
    ) -> tuple[
        dict[ArtifactSpecRef, Any],
        tuple[RuntimeMatchedOutput, ...],
    ]:
        """Resolve the complete ABI and bind exact selected runtime plans once."""

        returned_values = self.resolve_returned_output(returned_output)
        specs_by_ref = self._return_specs_by_ref
        selected_refs: set[ArtifactSpecRef] = set()
        matched_outputs: list[RuntimeMatchedOutput] = []
        for plan in selected_output_plans:
            if not isinstance(plan, ArtifactOutputPlan):
                raise TypeError(
                    "Selected runtime outputs must be ArtifactOutputPlan values, "
                    f"got {type(plan).__name__}."
                )
            ref = plan.ref()
            if ref in selected_refs:
                raise ValueError(
                    f"Selected runtime output plans contain duplicate ref {ref!r}."
                )
            selected_refs.add(ref)
            spec = specs_by_ref.get(ref)
            if spec is None:
                raise ValueError(
                    f"Selected output plan {ref!r} is not declared by the callable ABI."
                )
            matched_outputs.append((plan, spec, returned_values[ref]))
        return returned_values, tuple(matched_outputs)

    @property
    def output_group_scope_sources(self) -> tuple[ArtifactSpecRef, ...]:
        """Return exact input identities owning declared output group scopes."""

        return tuple(
            dict.fromkeys(
                source_ref
                for output_spec in self.artifact_outputs
                for source_ref in output_spec.group_scope_sources()
            )
        )

    @property
    def group_scope_inputs(self) -> ArtifactSpecCollection:
        """Return inputs whose declared relations own this invocation's group scope."""

        input_specs = self.artifact_inputs
        source_refs = self.output_group_scope_sources
        if not source_refs:
            return input_specs
        sources = ArtifactSpecCollection(
            source_spec
            for source_ref in source_refs
            for source_spec in (input_specs.by_ref(source_ref),)
            if source_spec is not None
        )
        missing = tuple(
            source_ref
            for source_ref in source_refs
            if input_specs.by_ref(source_ref) is None
        )
        if missing:
            raise ValueError(
                f"Callable {self.function_name!r} output group-scope relations "
                f"reference undeclared inputs {missing!r}."
            )
        return sources

    @property
    def lifecycle_anchor_owner_inputs(self) -> ArtifactSpecCollection:
        """Inputs whose stored values, not main-flow anchors, drive invocation.

        A callable fed main-flow pixels runs once per main-flow anchor; its
        undeclared artifact inputs are context for that anchor. A declared
        group-lineage relation still names its owning inputs.
        """
        if self.main_flow_supplies_primary_image and not self.output_group_scope_sources:
            return ArtifactSpecCollection(())
        return self.group_scope_inputs

    @property
    def main_flow_supplies_primary_image(self) -> bool:
        """Whether the runtime passes main-flow pixels as the primary argument.

        Such a callable runs once per main-flow cohort.
        """
        adapter = self.runtime_adapter
        return self.accepts_implicit_main_flow_input and not (
            adapter is not None and adapter.manages_artifact_inputs
        )

    def preserves_input_main_flow(self) -> bool:
        """Return whether declared artifact outputs leave main flow unchanged."""

        return self.artifact_output_policy.preserves_input_main_flow(self)

    @property
    def invocation_domain_inputs(self) -> ArtifactSpecCollection:
        """Derive carrier inputs through the declared adapter's nominal owner."""
        adapter = self.runtime_adapter
        return (
            self.group_scope_inputs
            if adapter is None
            else adapter.invocation_domain_inputs(self)
        )

    @property
    def config_bound_parameters(self) -> tuple[inspect.Parameter, ...]:
        """PipelineConfig-owned parameters declared by the callable signature."""


        signature = self.canonical_signature
        return tuple(
            normalized
            for parameter in signature.parameters.values()
            for normalized in (runtime_config_parameter(parameter),)
            if normalized is not None
        )

    @property
    def config_bound_parameter_names(self) -> tuple[str, ...]:
        """Names of config values supplied by the compiled step scope."""

        return tuple(parameter.name for parameter in self.config_bound_parameters)

    @property
    def overridable_runtime_parameter_names(self) -> frozenset[str]:
        """Runtime settings that authoring may override on a function occurrence.

        Config bindings consume explicit values before public-ABI validation;
        semantic controls remain executable kwargs. Neither is an injected
        runtime object, even when the default form hides its parameter.
        """
        return frozenset(self.config_bound_parameter_names).union(
            parameter.require_parameter_name()
            for parameter in self.runtime_bound_parameter_types
            if parameter.is_semantic_control
        )

    @property
    def runtime_owned_parameter_names(self) -> frozenset[str]:
        """Parameters supplied by compiled artifact, config, or runtime state."""

        names = {
            *self.artifact_input_parameter_names,
            *self.runtime_bound_parameter_names,
            *self.config_bound_parameter_names,
        }
        if self.runtime_context_parameter is not None:
            names.add(self.runtime_context_parameter)
        if self.runtime_adapter is not None:
            names.add(self.runtime_adapter.require_parameter_name())
        return frozenset(names)

    @property
    def declared_path_parameters(self) -> Mapping[str, DatasetPathDeclaration]:
        """Plate-relative path declarations owned by the semantic ABI."""
        return CallableSignature.from_signature(
            self.canonical_signature
        ).declared_path_parameters

    def declared_path_values(
        self,
        kwargs: Mapping[str, object],
    ) -> Mapping[str, tuple[DatasetPathDeclaration, object]]:
        """Return authored or signature-default values for declared paths."""

        signature = self.canonical_signature
        values: dict[str, tuple[DatasetPathDeclaration, object]] = {}
        for parameter_name, declaration in self.declared_path_parameters.items():
            value = kwargs.get(parameter_name, signature.parameters[parameter_name].default)
            if parameter_name not in kwargs and value is inspect.Parameter.empty:
                continue
            if value is not None:
                values[parameter_name] = (declaration, value)
        return MappingProxyType(values)

    def resolve_declared_paths(
        self,
        kwargs: Mapping[str, object],
        resolver: CompilationPathResolver,
    ) -> dict[str, object]:
        """Resolve only explicitly declared public path arguments."""

        resolved = dict(kwargs)
        for parameter_name, (declaration, value) in self.declared_path_values(
            kwargs
        ).items():
            if not isinstance(value, (str, Path)):
                raise TypeError(
                    f"Callable {self.function_name!r} path parameter "
                    f"{parameter_name!r} requires str or Path, got "
                    f"{type(value).__name__}."
                )
            resolved[parameter_name] = resolver.resolve(
                value,
                declaration,
                owner=f"callable {self.function_name}.{parameter_name}",
            )
        return resolved

    def require_processing_contract(self) -> type[ProcessingContract]:
        """Return the declared processing contract or fail at the contract boundary."""
        processing_contract = self.processing_contract
        if processing_contract is None:
            raise TypeError(
                f"Callable {self.function_name!r} must declare a ProcessingContract."
            )
        return processing_contract

    def runtime_main_flow_call_argument(self, source_payload: Any) -> Any:
        """Project this callable's ABI without discarding an adapter's context."""
        if self.runtime_adapter is not None:
            return source_payload
        return self.raw_main_flow_call_argument(source_payload)

    def raw_main_flow_call_argument(self, source_payload: Any) -> Any:
        """Pass the main-flow value as the primary parameter declares it.

        A bare array enters the payload family here; a parameter that does not
        declare the payload's type receives the payload's array.
        """

        signature = self.canonical_signature
        primary_name = self.primary_input_name(signature.parameters)
        annotation = (
            None if primary_name is None else signature.parameters[primary_name].annotation
        )
        if (
            annotation is inspect.Parameter.empty
            and self.image_payload_consumption is ImagePayloadConsumption.COMPOSED
        ):
            return source_payload
        source_payload = owned_runtime_value(source_payload)
        return source_payload if any(
            isinstance(source_payload, argument_type)
            for argument_type in _nominal_argument_types(annotation)
        ) else source_payload.array_data

    def main_flow_call_argument(self, source_payload: Any) -> Any:
        """Let the processing declaration retain context needed before raw calls."""
        return self.require_processing_contract().main_flow_call_argument(
            self, source_payload,
        )

    @property
    def collapses_input_plane_axis(self) -> bool:
        """Whether the nominal processing declaration reduces the stack axis."""
        return self.processing_contract is not None and (
            self.require_processing_contract().collapses_input_plane_axis
        )

    @property
    def artifact_specs(self) -> ArtifactSpecCollection:
        """All artifact specs declared by this callable, each output once."""
        repeated_slots = frozenset(self.repeated_return_slots)
        return ArtifactSpecCollection(
            (
                *self.artifact_inputs,
                *(
                    spec
                    for position, spec in enumerate(self.artifact_outputs)
                    if position not in repeated_slots
                ),
            )
        )

    @property
    def primary_input_parameter_name(self) -> str | None:
        """FunctionStep input payload parameter declared by callable signature."""
        signature = self.canonical_signature
        return self.primary_input_name(signature.parameters)

    @property
    def accepts_implicit_main_flow_input(self) -> bool:
        """Whether the callable accepts its primary input from unnamed main flow."""

        primary_input = self.primary_input_parameter_name
        return (
            primary_input is not None
            and primary_input not in self.runtime_owned_parameter_names
        )

    def runtime_batch_executor(
        self,
        domain: RuntimeBatchExecutionDomain,
    ) -> Callable | None:
        """Return the declared runtime batch executor for one domain."""
        if self.runtime_batch_executors is None:
            return None
        return self.runtime_batch_executors.get(domain)

    def require_memory_types(
        self, *, callable_label: str | None = None
    ) -> tuple[str, str]:
        """Admit both declared memory domains before runtime conversion."""
        if self.input_memory_type is None or self.output_memory_type is None:
            raise ValueError(
                f"Callable {self.function_name!r} is missing memory types."
            )
        valid_types = frozenset(memory_type.value for memory_type in MemoryType)
        if (
            self.input_memory_type not in valid_types
            or self.output_memory_type not in valid_types
        ):
            raise ValueError(
                f"Function '{callable_label or self.function_name}' has invalid "
                f"memory types: {self.input_memory_type}/{self.output_memory_type}. "
                f"Valid: {', '.join(sorted(valid_types))}"
            )
        return self.input_memory_type, self.output_memory_type

    def require_execution_memory_type(
        self, *, step_name: str | None = None
    ) -> MemoryType | None:
        """Admit the declared execution framework with its callable context."""
        declaration = self.execution_memory_type
        if declaration is None:
            return None
        valid_types = frozenset(memory_type.value for memory_type in MemoryType)
        if declaration not in valid_types:
            step_context = "" if step_name is None else f" in step {step_name!r}"
            raise ValueError(
                f"Callable {self.function_name!r}{step_context} "
                f"declares invalid execution memory type {declaration!r}; "
                f"valid memory types are {', '.join(sorted(valid_types))}."
            )
        return MemoryType(declaration)

    def resolve_runtime_callable(self) -> Callable[..., object]:
        """Return the executable callable for this contract."""
        cache = CallableContractRuntimeCache.process_cache()
        with CallableContractRuntimeCache.resolution_lock:
            cached = cache.get_bound(self)
        if cached is not None:
            return cached
        resolved = _resolve_declared_callable(self.func)
        runtime_adapter = self.runtime_adapter
        if runtime_adapter is not None:
            resolved = runtime_adapter.executable_callable(resolved, self)
        with CallableContractRuntimeCache.resolution_lock:
            cache.put_bound(self, resolved)
        return resolved

    def resolve_canonical_raw_callable(self) -> Callable[..., object]:
        """Return the declaration-owned callable whose signature defines behavior."""
        declared = self.raw_processing_function
        return _resolve_declared_callable(self.func if declared is None else declared)

    def canonical_raw_import_identity(self) -> CallableImportIdentity:
        """Return the complete import identity of the canonical raw callable."""

        return CallableImportIdentity.from_callable(
            self.resolve_canonical_raw_callable()
        )

    def resolve_raw_runtime_callable(self) -> Callable[..., object]:
        """Remove runtime wrappers without crossing a semantic request binding."""
        canonical = self.resolve_canonical_raw_callable()
        if self.request_binding is None:
            return inspect.unwrap(canonical)

        binding_key = FunctionContractAttribute.callable_request_binding

        def is_request_boundary(candidate: Callable[..., object]) -> bool:
            namespace = _callable_namespace(candidate)
            if binding_key not in namespace:
                return False
            wrapped = namespace.get("__wrapped__")
            return not callable(wrapped) or binding_key not in _callable_namespace(
                wrapped
            )

        resolved = inspect.unwrap(canonical, stop=is_request_boundary)
        if binding_key not in _callable_namespace(resolved):
            raise RuntimeError(
                f"Callable {self.function_name!r} declares a request binding, but "
                "its canonical raw callable has no request-binding boundary."
            )
        return resolved

    def resolve_signature(self, raw_callable: Callable[..., object]) -> inspect.Signature:
        """Resolve the semantic ABI once after declaration preparation."""
        signature = inspect.signature(raw_callable)
        annotations = (
            self.request_binding.public_annotations_dict
            if self.request_binding is not None
            else get_type_hints(raw_callable, include_extras=True)
        )
        return signature.replace(
            parameters=tuple(
                parameter.replace(annotation=annotations.get(name, parameter.annotation))
                for name, parameter in signature.parameters.items()
            ),
            return_annotation=annotations.get("return", signature.return_annotation),
        )

    @property
    def canonical_parameter_annotations(self) -> Mapping[str, object]:
        """Derive annotations from the original semantic signature owner."""
        return {
            name: parameter.annotation
            for name, parameter in self.canonical_signature.parameters.items()
        }

    @property
    def canonical_signature(self) -> inspect.Signature:
        """The prepared semantic signature; unprepared authoring resolves it live."""
        if self.prepared_canonical_signature is not None:
            return self.prepared_canonical_signature
        return self.resolve_signature(self.resolve_canonical_raw_callable())

    def with_prepared_signature(self) -> CallableContract:
        """Snapshot each actual target independently after declaration preparation."""
        canonical = self.resolve_canonical_raw_callable()
        runtime = self.resolve_raw_runtime_callable()
        return dataclasses.replace(
            self,
            prepared_canonical_signature=self.resolve_signature(canonical),
            prepared_runtime_signature=(
                None if runtime is canonical else self.resolve_signature(runtime)
            ),
        )

    @property
    def raw_runtime_signature(self) -> inspect.Signature:
        """The distinct raw execution signature, or the shared canonical one."""
        if self.prepared_runtime_signature is not None:
            return self.prepared_runtime_signature
        if self.prepared_canonical_signature is not None:
            return self.prepared_canonical_signature
        return self.resolve_signature(self.resolve_raw_runtime_callable())

    def decode_public_kwargs(self, kwargs: Mapping[str, object]) -> dict[str, object]:
        """Descend declared scalar enums at authoring, before source projection."""

        decoded = dict(kwargs)
        for name, annotation in self.canonical_parameter_annotations.items():
            if name not in kwargs or enum_member_type(resolve_annotated(annotation)) is None:
                continue
            value = kwargs[name]
            decoded[name] = value if value is None else coerce_enum_member(annotation, value)
            validate_annotation_value(
                annotation, decoded[name], path=f"{self.function_name}.{name}",
            )
        return decoded

    def validate_public_kwargs(
        self,
        kwargs: Mapping,
        *,
        runtime_loaded_artifact_parameter_names: Iterable[str] = (),
    ) -> tuple[tuple[object, object], ...]:
        """Validate behavior kwargs against the canonical raw callable ABI."""

        if not isinstance(kwargs, Mapping):
            raise TypeError(
                "CallableContract.validate_public_kwargs requires a mapping."
            )
        signature = self.canonical_signature
        runtime_owned_value = object()
        call_kwargs = dict(kwargs)
        runtime_loaded_parameters = frozenset(runtime_loaded_artifact_parameter_names)

        def bind_runtime_owned(parameter_name: str) -> None:
            parameter = signature.parameters.get(parameter_name)
            if parameter is None:
                return
            if parameter_name in call_kwargs and call_kwargs[parameter_name] is not runtime_owned_value:
                raise TypeError(
                    f"Callable {self.function_name!r} public kwargs cannot set "
                    f"runtime-owned parameter {parameter_name!r}."
                )
            if parameter.kind is inspect.Parameter.POSITIONAL_ONLY:
                raise TypeError(
                    f"Callable {self.function_name!r} runtime-owned parameter "
                    f"{parameter_name!r} cannot be positional-only."
                )
            call_kwargs[parameter_name] = runtime_owned_value

        overridable_parameters = self.overridable_runtime_parameter_names
        for parameter_name in (
            *(name for name in self.artifact_input_parameter_names
              if name not in call_kwargs or name in runtime_loaded_parameters),
            self.runtime_context_parameter,
            self.runtime_adapter.require_parameter_name() if self.runtime_adapter is not None else None,
            *(parameter_type.require_parameter_name()
              for parameter_type in self.runtime_bound_parameter_types
              if parameter_type.require_parameter_name() not in overridable_parameters),
            *self.config_bound_parameter_names,
        ):
            if parameter_name is not None:
                bind_runtime_owned(parameter_name)

        primary_input = self.primary_input_parameter_name
        call_args = () if primary_input is None else (runtime_owned_value,)
        try:
            signature.bind(*call_args, **call_kwargs)
        except TypeError as exc:
            raise TypeError(
                f"Callable {self.function_name!r} has invalid public kwargs for "
                f"canonical raw signature {signature}: {exc}"
            ) from exc
        resolved_annotations = self.canonical_parameter_annotations
        for parameter_name, value in kwargs.items():
            annotation = resolved_annotations.get(parameter_name)
            if declared_enum_type(annotation) is None:
                continue
            try:
                validate_annotation_value(
                    annotation,
                    value,
                    path=f"{self.function_name}.{parameter_name}",
                )
            except (TypeError, ValueError) as exc:
                raise TypeError(
                    f"Callable {self.function_name!r} has invalid public value "
                    f"for {parameter_name!r}: {exc}"
                ) from exc
        return tuple(kwargs.items())

    def validate_artifact_input_parameter_bindings(self) -> None:
        """Validate exact artifact occurrences against the normalized callable ABI."""

        artifact_parameters = {}
        parameters = self.canonical_signature.parameters
        for parameter_name in self.artifact_input_parameter_names:
            parameter = parameters.get(parameter_name)
            if parameter is None:
                raise ValueError(
                    f"Callable {self.function_name!r} does not declare parameter "
                    f"{parameter_name!r}."
                )
            artifact_parameters[parameter_name] = parameter
        specs_by_parameter: dict[str, list[ArtifactSpec]] = {}
        for spec in self.artifact_inputs:
            parameter_name = spec.parameter_name
            if parameter_name is None:
                continue
            if parameter_name not in artifact_parameters:
                raise ValueError(
                    f"Callable {self.function_name!r} artifact input {spec.ref()!r} "
                    f"binds undeclared artifact-fed parameter {parameter_name!r}."
                )
            parameter = artifact_parameters[parameter_name]
            if (
                parameter.annotation is not inspect.Signature.empty
                and spec.artifact_type.runtime_parameter_types()
                and not spec.artifact_type.accepts_parameter_annotation(
                    parameter.annotation
                )
            ):
                raise TypeError(
                    f"Callable {self.function_name!r} parameter "
                    f"{parameter_name!r} does not accept "
                    f"{spec.artifact_type.value} artifact payloads."
                )
            specs_by_parameter.setdefault(parameter_name, []).append(spec)

        for parameter_name, parameter in artifact_parameters.items():
            bound_specs = tuple(specs_by_parameter.get(parameter_name, ()))
            if not bound_specs:
                if parameter.default is inspect.Parameter.empty:
                    raise ValueError(
                        f"Callable {self.function_name!r} artifact-fed parameter "
                        f"{parameter_name!r} has no exact artifact declaration "
                        "binding."
                    )
                continue
            if (
                len(bound_specs) <= 1
                or (
                    self.runtime_adapter is not None
                    and self.runtime_adapter.manages_artifact_inputs
                )
                or special_input_parameter_accepts_sequence(parameter)
            ):
                continue
            if any(
                spec.artifact_type.handle_validate_artifact_input_parameter_bindings()
                for spec in bound_specs
            ):
                raise ValueError(
                    f"Callable {self.function_name!r} scalar artifact-fed parameter "
                    f"{parameter_name!r} has multiple exact artifact occurrences "
                    f"{tuple(spec.ref() for spec in bound_specs)!r}."
                )

    def validate_plate_scoped_abi(self, step_name: str, batch_type) -> None:
        """Require the exact generic ABI for a plate-scoped callable."""
        if any(
            value is not None
            for value in (
                self.input_memory_type,
                self.output_memory_type,
                self.execution_memory_type,
                self.processing_contract,
            )
        ):
            raise ValueError(
                f"Plate-scoped callable {self.function_name!r} in step "
                f"{step_name!r} cannot declare axis-local memory or processing "
                "contracts."
            )
        if not self.artifact_outputs:
            raise ValueError(
                f"Plate-scoped callable {self.function_name!r} in step "
                f"{step_name!r} must declare artifact outputs."
            )
        if self.runtime_adapter is not None:
            raise ValueError(
                f"Plate-scoped callable {self.function_name!r} in step "
                f"{step_name!r} cannot declare a runtime image adapter."
            )
        if self.runtime_bound_parameter_types != (batch_type,):
            raise ValueError(
                f"Plate-scoped callable {self.function_name!r} in step "
                f"{step_name!r} must declare {batch_type.__name__} as its "
                "only runtime-bound parameter."
            )
        if self.runtime_image_execution_mode is not None:
            raise ValueError(
                f"Plate-scoped callable {self.function_name!r} in step "
                f"{step_name!r} cannot declare an image execution mode."
            )

        runtime_callable = self.resolve_runtime_callable()
        parameter_name = batch_type.require_parameter_name()
        parameter = inspect.signature(runtime_callable).parameters.get(
            parameter_name
        )
        if parameter is None:
            raise ValueError(
                f"Plate-scoped callable {self.function_name!r} in step "
                f"{step_name!r} must declare keyword-only parameter "
                f"{parameter_name!r}."
            )
        if (
            parameter.kind is not inspect.Parameter.KEYWORD_ONLY
            or parameter.default is not inspect.Parameter.empty
        ):
            raise ValueError(
                f"Plate-scoped callable {self.function_name!r} in step "
                f"{step_name!r} parameter {parameter_name!r} must be required "
                "and keyword-only."
            )
        return runtime_callable, parameter_name

    def for_contract_contract_of(self):
        """Handle contract presence for CallableProjection.contract_of."""
        if self.prepared_canonical_signature is None:
            return self.with_prepared_signature()
        return self

    def for_contract_runtime_contract_summary(self):
        """Handle contract presence for _runtime_contract_summary."""
        return None if self.processing_contract is None else self.processing_contract.key


def _rebuild_callable_contract(
    contract_type: type[CallableContract],
    declaration_values: dict[str, Any],
    func: Callable[..., object] | FunctionReference,
    function_name: str,
    module_name: str | None,
) -> CallableContract:
    """Rebuild a CallableContract without runtime batch executors."""
    return contract_type(
        **declaration_values,
        func=func,
        function_name=function_name,
        module_name=module_name,
        runtime_batch_executors=None,
    )


def _rebuild_callable_contract_with_executors(
    contract_type: type[CallableContract],
    declaration_values: dict[str, Any],
    func: Callable[..., object] | FunctionReference,
    function_name: str,
    module_name: str | None,
    executors: dict[object, object],
) -> CallableContract:
    """Rebuild a CallableContract with immutable batch executors."""
    return contract_type(
        **declaration_values,
        func=func,
        function_name=function_name,
        module_name=module_name,
        runtime_batch_executors=MappingProxyType(executors),
    )


def _resolve_declared_callable(func: Any) -> Callable[..., object]:
    """Resolve one callable declaration without applying runtime adapters."""

    if _is_function_reference(func):
        return func.resolve()
    if callable(func):
        return func
    raise TypeError(f"Invalid callable contract function: {func}")


def _callable_namespace(func: Any) -> CallableNamespace:
    """Return the readable metadata namespace for a callable-like object."""
    if _is_function_reference(func):
        return func.declaration.as_namespace()
    return vars(func)


def _mutable_callable_namespace(func: Any) -> MutableMapping[str, Any]:
    """Return the writable metadata namespace for a Python callable."""
    namespace = vars(func)
    if not isinstance(namespace, MutableMapping):
        raise TypeError(f"{func!r} does not expose a mutable metadata namespace.")
    return namespace


@dataclass(frozen=True)
class CallableProjection:
    """Nominal view over callable metadata used at compiler/runtime boundaries."""

    func: Any
    name: str
    module_name: str | None
    namespace: CallableNamespace

    @classmethod
    def from_callable(cls, func: Any) -> CallableProjection:
        """Project a callable or compiler function reference into stable metadata."""
        if _is_function_reference(func):
            name = func.function_name
            module_name = func.original_module
        else:
            name = func.__name__
            module_name = func.__module__
        namespace = _callable_namespace(func)
        if not isinstance(name, str):
            raise TypeError(
                f"Callable name must be a string, got {type(name).__name__}."
            )
        if module_name is not None and not isinstance(module_name, str):
            raise TypeError(
                f"{name!r}.__module__ must be a string or None, "
                f"got {type(module_name).__name__}."
            )
        return cls(func=func, name=name, module_name=module_name, namespace=namespace)

    def has_published_signature(self) -> bool:
        """Whether catalog preparation already published this callable's signature."""
        return DeclaredSignature().read(
            self.namespace.get(FunctionContractAttribute.canonical_signature),
            owner=f"{self.name!r}.{FunctionContractAttribute.canonical_signature}",
        ) is not None

    def declared_callable(self) -> Any:
        """Keep ready library references or resolve live authored targets, preparing nothing."""
        if self.has_published_signature():
            return self.func
        return _resolve_declared_callable(self.func)

    def declared_contract(self) -> CallableContract:
        """The contract read from the declaration alone, preparing nothing.

        A signature is read from the callable's annotations and preparation never
        changes it. Authoring a pipeline (converting a ``.cppipe``, lowering a
        function pattern) runs no kernel, so it must neither compile nor load
        one: kernels belong to the catalog preparation of the process that executes.
        """
        return self.contract_of(self.declared_callable())

    def contract_of(self, resolved: Any) -> CallableContract:
        contract = CallableContract.from_callable(resolved)
        contract = contract.for_contract_contract_of()
        return dataclasses.replace(
            contract, func=self.func, function_name=self.name,
            module_name=self.module_name,
        )

    def warm_canonical_signature(self) -> None:
        """Publish prepared target signatures only after all library hooks finish."""
        contract = CallableContract.from_callable(self.func).with_prepared_signature()
        contract.publish_signatures(_mutable_callable_namespace(self.func))

    def prepare_targets(self) -> tuple[Any, ...]:
        """Return wrapper/raw callables that may carry preparation metadata."""
        targets: list[Any] = []
        seen: set[int] = set()
        pending = [self.func]
        while pending:
            target = pending.pop()
            target_id = id(target)
            if target_id in seen:
                continue
            seen.add(target_id)
            targets.append(target)
            namespace = _callable_namespace(target)
            raw = namespace.get(FunctionContractAttribute.raw_processing_function)
            if callable(raw):
                pending.append(raw)
            wrapped = namespace.get("__wrapped__")
            if callable(wrapped):
                pending.append(wrapped)
        return tuple(targets)


def _nominal_argument_types(annotation: object) -> tuple[type, ...]:
    annotation = resolve_annotated(annotation)
    if is_union_type(annotation):
        return tuple(
            argument_type for member in get_args(annotation)
            for argument_type in _nominal_argument_types(member)
        )
    return (
        (annotation,)
        if annotation is not Any and isinstance(annotation, type)
        else ()
    )
