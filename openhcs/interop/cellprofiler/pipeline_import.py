"""Pure CellProfiler module translation into public OpenHCS declarations."""

from __future__ import annotations

from dataclasses import dataclass, replace
from inspect import Parameter, signature
from pathlib import Path

from arraypipe.artifacts.plans import ArtifactInputPlan
from arraypipe.artifacts.specs import ArtifactSpec
from arraypipe.axes.axis_declarations import AxisFamily, Ungrouped
from arraypipe.callable.callable_contract import CallableContract
from arraypipe.callable.function_pattern_syntax import (
    DEFAULT_GROUP_KEY,
    FunctionInvocationKey,
    FunctionPatternSyntax,
)
from arraypipe.callable.invocation_artifacts import ArtifactDeclarationStepContext
from arraypipe.config.input_source import ReadPipelineStart
from arraypipe.config.pipeline_config import (
    LazyProcessingConfig,
    LazyStepSourceBindingsConfig,
    PipelineConfig,
    ProcessingConfig,
    SourceBindingsConfig,
    StepSourceBindingsConfig,
)
from arraypipe.payload.vfs_protocol import FileManagerLike
from arraypipe.steps.function_step import FunctionStep
from objectstate import config_context
from objectstate.lazy_factory import (
    resolve_lazy_configurations_for_serialization,
)

from polystore.constants import Backend
from openhcs.interop.cellprofiler.module_declarations import CellProfilerModule
from openhcs.interop.cellprofiler.parser import CPPipeParser
from openhcs.interop.cellprofiler.parser_models import ModuleBlock
from openhcs.interop.cellprofiler.pipeline_import_lowering import (
    _lower_module_batch,
    _ParsedTargetUnit,
    _public_step_source_bindings,
)
from openhcs.interop.cellprofiler.settings_binder import SettingsBinder


@dataclass(frozen=True, slots=True)
class _ParsedPipelineDeclaration:
    """One parsed pipeline projected through declaration-owned contracts."""

    executable_modules: tuple[tuple[type[CellProfilerModule], ModuleBlock], ...]
    pipeline_processing: ProcessingConfig
    pipeline_config: PipelineConfig
    step_source_bindings: StepSourceBindingsConfig
    initial_context: ArtifactDeclarationStepContext
    target_units: tuple[_ParsedTargetUnit, ...]


def import_cellprofiler_pipeline(
    cppipe_path: str | Path,
    *,
    filemanager: FileManagerLike | None = None,
    backend: Backend = Backend.DISK,
    source_root: str | Path | None = None,
) -> tuple[list[FunctionStep], PipelineConfig]:
    """Translate one `.cppipe` into ordinary public OpenHCS declarations."""

    path = Path(cppipe_path)
    parser = CPPipeParser()
    modules = tuple(
        parser.parse(path)
        if filemanager is None
        else parser.parse_from_filemanager(
            path, filemanager=filemanager, backend=backend
        )
    )
    if not modules:
        raise ValueError(f"CellProfiler pipeline {path} contains no modules.")
    source_bindings = CellProfilerModule.source_bindings_for_modules(
        modules,
        SourceBindingsConfig(image_plane_sources=parser.image_plane_sources),
    )
    return _public_pipeline(
        modules,
        source_bindings,
        binder=SettingsBinder(
            source_root=path.parent if source_root is None else source_root,
        ),
    )


def cellprofiler_terminal_artifact_specs(
    cppipe_path: str | Path,
    *,
    filemanager: FileManagerLike | None = None,
    backend: Backend = Backend.DISK,
    source_root: str | Path | None = None,
) -> tuple[ArtifactSpec, ...]:
    """Return processing outputs not consumed or replaced later in a pipeline.

    Inspection-only sidecars (QA checkpoints) are not pipeline results.

    The projection uses the same parsed module contracts and artifact context as
    :func:`import_cellprofiler_pipeline`.  Setup-module source declarations and
    consumer-local guesses therefore cannot become terminal processing outputs.
    """

    path = Path(cppipe_path)
    parser = CPPipeParser()
    modules = tuple(
        parser.parse(path)
        if filemanager is None
        else parser.parse_from_filemanager(
            path, filemanager=filemanager, backend=backend
        )
    )
    if not modules:
        raise ValueError(f"CellProfiler pipeline {path} contains no modules.")
    source_bindings = CellProfilerModule.source_bindings_for_modules(
        modules,
        SourceBindingsConfig(image_plane_sources=parser.image_plane_sources),
    )
    declaration = _parsed_pipeline_declaration(
        modules,
        source_bindings,
        binder=SettingsBinder(
            source_root=path.parent if source_root is None else source_root,
        ),
    )
    terminal_specs: list[ArtifactSpec] = []
    units = declaration.target_units
    for position, unit in enumerate(units):
        later_units = units[position + 1 :]
        later_input_refs = frozenset(
            spec.ref().for_plan_type(ArtifactInputPlan)
            for later_unit in later_units
            for spec in later_unit.contract.artifact_inputs
        )
        later_output_refs = frozenset(
            spec.ref().for_plan_type(ArtifactInputPlan)
            for later_unit in later_units
            for spec in later_unit.contract.artifact_outputs
        )
        for spec in unit.contract.artifact_outputs:
            if spec.is_inspection_only():
                continue
            input_ref = spec.ref().for_plan_type(ArtifactInputPlan)
            if input_ref in later_input_refs or input_ref in later_output_refs:
                continue
            terminal_specs.append(spec)
    return tuple(terminal_specs)


def _public_pipeline(
    modules: tuple[ModuleBlock, ...],
    source_bindings: SourceBindingsConfig,
    *,
    binder: SettingsBinder,
) -> tuple[list[FunctionStep], PipelineConfig]:
    declaration = _parsed_pipeline_declaration(
        modules,
        source_bindings,
        binder=binder,
    )
    executable_modules = declaration.executable_modules
    pipeline_processing = declaration.pipeline_processing
    pipeline_config = declaration.pipeline_config
    step_source_bindings = declaration.step_source_bindings
    forward_context = declaration.initial_context
    target_units = declaration.target_units
    emissions: list[
        tuple[
            FunctionPatternSyntax,
            str,
            ProcessingConfig,
            StepSourceBindingsConfig,
        ]
    ] = []
    next_module_num = 1
    module_position = 0
    while module_position < len(executable_modules):
        module_type = executable_modules[module_position][0]
        run_end = module_position + 1
        while (
            run_end < len(executable_modules)
            and executable_modules[run_end][0] is module_type
        ):
            run_end += 1

        lowered = None
        consumed_end = run_end
        while consumed_end > module_position:
            lowered = _lower_module_batch(
                module_type,
                target_units[module_position:consumed_end],
                step_context=replace(
                    forward_context,
                    step_name=executable_modules[module_position][1].name,
                    step_index=len(emissions),
                ),
                first_module_num=next_module_num,
            )
            if lowered is not None:
                break
            consumed_end -= 1
        if lowered is None:
            raise ValueError(
                f"CellProfiler module {executable_modules[module_position][1].name} "
                "cannot be represented by public FunctionStep declarations."
            )

        forward_context = lowered.accepted_context
        next_module_num = lowered.next_module_num
        emissions.append(
            (
                lowered.function_pattern,
                executable_modules[module_position][1].name,
                lowered.processing_config,
                lowered.step_source_bindings,
            )
        )
        module_position = consumed_end

    steps = [
        FunctionStep(
            func=function_pattern,
            name=module_name,
            processing_config=LazyProcessingConfig.from_config(
                processing_config,
                inherited=pipeline_processing,
            ),
            source_bindings=LazyStepSourceBindingsConfig.from_config(
                public_step_source_bindings,
                inherited=step_source_bindings,
            ),
        )
        for (
            function_pattern,
            module_name,
            processing_config,
            public_step_source_bindings,
        ) in emissions
    ]
    return steps, pipeline_config


def _parsed_pipeline_declaration(
    modules: tuple[ModuleBlock, ...],
    source_bindings: SourceBindingsConfig,
    *,
    binder: SettingsBinder,
) -> _ParsedPipelineDeclaration:
    """Resolve one module sequence through the importer contract graph once."""

    executable_modules: list[tuple[type[CellProfilerModule], ModuleBlock]] = []
    for module in modules:
        if not module.enabled:
            continue
        module_type = CellProfilerModule.require_module(module.name)
        module_type.validate_pipeline_import(module)
        module_type.answer_emits_function_step(executable_modules, module)

    pipeline_processing = _pipeline_processing_config(
        executable_modules,
        source_bindings,
    )
    source_fragments = () if source_bindings.is_empty else (source_bindings,)
    pipeline_config = PipelineConfig.from_config(
        *source_fragments,
        pipeline_processing,
    )
    with config_context(pipeline_config):
        step_source_bindings = resolve_lazy_configurations_for_serialization(
            LazyStepSourceBindingsConfig()
        )
    if not isinstance(step_source_bindings, StepSourceBindingsConfig):
        raise TypeError(
            "CellProfiler source declarations must resolve to "
            f"StepSourceBindingsConfig, got {type(step_source_bindings).__name__}."
        )

    forward_context = ArtifactDeclarationStepContext().with_source_binding_scope(
        source_bindings=step_source_bindings,
        group_by=Ungrouped,
        input_source=ReadPipelineStart,
    )
    target_units = _parsed_target_units(
        executable_modules,
        binder=binder,
        step_context=forward_context,
        inherited_processing_config=pipeline_processing,
    )
    resolved_executable_modules = tuple(executable_modules)
    return _ParsedPipelineDeclaration(
        executable_modules=resolved_executable_modules,
        pipeline_processing=pipeline_processing,
        pipeline_config=pipeline_config,
        step_source_bindings=step_source_bindings,
        initial_context=forward_context,
        target_units=target_units,
    )


def _pipeline_processing_config(
    executable_modules: list[tuple[type[CellProfilerModule], ModuleBlock]],
    source_bindings: SourceBindingsConfig,
) -> ProcessingConfig:
    """Resolve pipeline-wide axes from exact source and callable declarations."""

    family = AxisFamily.active()
    variable_components = tuple(source_bindings.source_stack_components)
    if source_bindings.grouping_metadata_fields:
        grouped_components = tuple(
            dict.fromkeys(
                axis
                for module_type, _module in executable_modules
                for function_name in module_type.declared_function_names()
                for role in CallableContract.from_callable(
                    module_type.require_callable(function_name)
                ).required_axis_roles
                for axis in family.with_role(role)
            )
        )
        if len(grouped_components) > 1:
            raise ValueError(
                "CellProfiler source grouping contains callables with incompatible "
                f"required axis roles {grouped_components!r}."
            )
        variable_components = tuple(
            dict.fromkeys((*variable_components, *grouped_components))
        )
    if not variable_components:
        return ProcessingConfig()
    inherited = ProcessingConfig()
    group_by = inherited.group_by
    if group_by is not None and any(
        axis in variable_components for axis in group_by.grouping_axes()
    ):
        group_by = Ungrouped
    return replace(
        inherited,
        variable_components=list(variable_components),
        group_by=group_by,
    )


def _parsed_target_units(
    executable_modules: list[tuple[type[CellProfilerModule], ModuleBlock]],
    *,
    binder: SettingsBinder,
    step_context: ArtifactDeclarationStepContext,
    inherited_processing_config: ProcessingConfig,
) -> tuple[_ParsedTargetUnit, ...]:
    """Build the parsed target graph once in exact module order."""

    numbered_invocations, _next_module_num = (
        CellProfilerModule.number_step_invocation_blocks(
            tuple((module,) for _module_type, module in executable_modules),
            first_module_num=1,
        )
    )
    source_bindings = step_context.source_bindings
    probe_context = step_context
    units: list[_ParsedTargetUnit] = []
    for target_position, (
        (module_type, _module),
        numbered_blocks,
    ) in enumerate(zip(executable_modules, numbered_invocations, strict=True)):
        module = numbered_blocks[0]
        primary_function_name = module_type.require_callable().__name__
        invocation_key = FunctionInvocationKey(
            function_name=primary_function_name,
            group_key=DEFAULT_GROUP_KEY,
            position=0,
        )
        declaration_context = replace(
            probe_context,
            step_name=module.name,
            step_index=target_position,
            source_bindings=source_bindings,
        )
        contract = module_type.callable_contract(
            module=module,
            invocation_key=invocation_key,
            step_context=declaration_context,
        )
        raw_callable = module_type.resolve_function(
            module,
            contract=contract,
            source_bindings=source_bindings,
        )
        selected_invocation_key = replace(
            invocation_key,
            function_name=raw_callable.__name__,
        )
        if selected_invocation_key != invocation_key:
            invocation_key = selected_invocation_key
            contract = module_type.callable_contract(
                module=module,
                invocation_key=invocation_key,
                step_context=declaration_context,
            )
            resolved_callable = module_type.resolve_function(
                module,
                contract=contract,
                source_bindings=source_bindings,
            )
            if resolved_callable is not raw_callable:
                raise ValueError(
                    f"CellProfiler module {module.name}({module.module_num}) callable "
                    "selection did not converge after rebuilding its exact artifact "
                    "contract."
                )
        if raw_callable is not module_type.require_callable(raw_callable.__name__):
            raise ValueError(
                f"CellProfiler module {module.name} resolved a noncanonical callable."
            )
        input_source = module_type.input_source_for_contract(
            contract,
            step_context=declaration_context,
        )
        public_source_bindings = _public_step_source_bindings(
            source_bindings,
            contract.artifact_inputs,
            input_source,
        )
        processing_context = declaration_context.with_source_binding_scope(
            source_bindings=public_source_bindings.for_input_source(input_source),
            group_by=declaration_context.group_by,
            input_source=input_source,
        )
        processing_config = module_type.processing_config(
            callable_contract=contract,
            inherited=replace(
                inherited_processing_config,
                input_source=input_source,
            ),
            step_context=declaration_context,
        )
        public_source_bindings = _public_step_source_bindings(
            source_bindings,
            contract.artifact_inputs,
            processing_config.input_source,
        )
        resolved_context = processing_context.with_source_binding_scope(
            source_bindings=public_source_bindings.for_input_source(
                processing_config.input_source
            ),
            group_by=processing_config.group_by,
            input_source=processing_config.input_source,
        )
        resolved_contract = module_type.callable_contract(
            module=module,
            invocation_key=invocation_key,
            step_context=resolved_context,
        )
        resolved_callable = module_type.resolve_function(
            module,
            contract=resolved_contract,
            source_bindings=source_bindings,
        )
        if resolved_callable is not raw_callable:
            raw_callable = resolved_callable
            invocation_key = replace(
                invocation_key,
                function_name=raw_callable.__name__,
            )
            if raw_callable is not module_type.require_callable(raw_callable.__name__):
                raise ValueError(
                    f"CellProfiler module {module.name} resolved a noncanonical "
                    "callable after input-source resolution."
                )
            resolved_contract = module_type.callable_contract(
                module=module,
                invocation_key=invocation_key,
                step_context=resolved_context,
            )
            converged_callable = module_type.resolve_function(
                module,
                contract=resolved_contract,
                source_bindings=source_bindings,
            )
            if converged_callable is not raw_callable:
                raise ValueError(
                    f"CellProfiler module {module.name}({module.module_num}) callable "
                    "selection did not converge after resolving its exact "
                    "input-source context."
                )
            processing_config = module_type.processing_config(
                callable_contract=resolved_contract,
                inherited=replace(
                    inherited_processing_config,
                    input_source=input_source,
                ),
                step_context=declaration_context,
            )
            public_source_bindings = _public_step_source_bindings(
                source_bindings,
                resolved_contract.artifact_inputs,
                processing_config.input_source,
            )
            resolved_context = resolved_context.with_source_binding_scope(
                source_bindings=public_source_bindings.for_input_source(
                    processing_config.input_source
                ),
                group_by=processing_config.group_by,
                input_source=processing_config.input_source,
            )
            resolved_contract = module_type.callable_contract(
                module=module,
                invocation_key=invocation_key,
                step_context=resolved_context,
            )
            final_callable = module_type.resolve_function(
                module,
                contract=resolved_contract,
                source_bindings=source_bindings,
            )
            if final_callable is not raw_callable:
                raise ValueError(
                    f"CellProfiler module {module.name}({module.module_num}) callable "
                    "selection did not converge after resolving its exact "
                    "input-source context."
                )
        bound_settings = module_type.bind_settings(module, binder=binder)
        parameters = signature(raw_callable).parameters
        artifact_parameters = frozenset(
            artifact_binding.require_parameter_name()
            for binding in module_type.declared_setting_bindings()
            for artifact_binding in binding.as_artifact_binding_tuple()
        )
        behavior_kwargs = {
            name: value
            for name, value in bound_settings.kwargs.items()
            if name in parameters
            and name not in artifact_parameters
            and not (
                parameters[name].default is not Parameter.empty
                and value == parameters[name].default
            )
        }
        compile_kwargs = {
            name: value
            for name, value in bound_settings.kwargs.items()
            if name not in parameters and name not in artifact_parameters
        }
        identity_kwargs = {
            name: value
            for name, value in bound_settings.kwargs.items()
            if name in artifact_parameters
        }
        next_probe_context = module_type.advance_artifact_context(
            resolved_context,
            contract=resolved_contract,
            invocation_key=invocation_key,
        )
        output_count = len(resolved_contract.artifact_outputs)
        output_producers = (
            next_probe_context.available_artifact_producers[-output_count:]
            if output_count
            else ()
        )
        if tuple(producer.spec for producer in output_producers) != tuple(
            resolved_contract.artifact_outputs
        ):
            raise ValueError(
                f"CellProfiler module {module.name}({module.module_num}) did not "
                "publish its parsed output producers in contract order."
            )
        probe_context = next_probe_context
        units.append(
            _ParsedTargetUnit(
                module=module,
                invocation_key=invocation_key,
                contract=resolved_contract,
                raw_callable=raw_callable,
                behavior_kwargs=behavior_kwargs,
                compile_kwargs=compile_kwargs,
                identity_kwargs=identity_kwargs,
                processing_config=processing_config,
                context=resolved_context,
                step_source_bindings=public_source_bindings,
                output_producers=output_producers,
                selected_input_bindings=(),
                target_position=target_position,
            )
        )
    return tuple(units)
