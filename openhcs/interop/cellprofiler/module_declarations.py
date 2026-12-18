"""CellProfiler module class declarations.

This file owns the registered CellProfiler module catalog and discovery boundary.
"""
from __future__ import annotations
from openhcs.interop.cellprofiler.module_callable_abi import RuntimeFunctionOutput


from abc import abstractmethod
import importlib
import inspect
import sys
from collections.abc import Callable, Iterable
from dataclasses import replace
from typing import (
    ClassVar,
)

from arraypipe.axes.axis_declarations import AxisRole
from arraypipe.array_callable.callable_contract import CallableContract
from arraypipe.callable.callable_declarations import CallableImportIdentity
from arraypipe.callable.catalog_declarations import FunctionCatalogDeclaration
from arraypipe.array_callable.function_pattern_syntax import NormalizedFunctionItem
from arraypipe.dataset_sources.source_bindings_config import SourceBindingsConfig
from arraypipe.measurements.measurement_dialect import MeasurementDialect
from metaclass_registry import AutoRegisterMeta, LazyDiscoveryDict, RegistryConfig

from openhcs.interop.cellprofiler.parser_models import ModuleBlock
from openhcs.interop.cellprofiler.setting_names import (
    setting_name_matches,
)
from openhcs.interop.cellprofiler_setting_normalization import (
    normalize_cellprofiler_setting_name,
)
from arraypipe.array_callable.invocation_artifacts import ArtifactDeclarationStepContext
from arraypipe.array_callable.invocation_artifacts import ArtifactInputPlan
from arraypipe.artifacts.specs import ArtifactSpec
from arraypipe.artifacts.specs import ArtifactSpecCollection
from arraypipe.artifacts.plans import ArtifactSpecRef
from arraypipe.axes.axis_declarations import Axis
from arraypipe.axes.axis_declarations import AxisFamily
from openhcs.interop.cellprofiler.module_measurement_features import CellProfilerMeasurementFeatureOwner
from openhcs.interop.cellprofiler.module_callable_abi import CellProfilerModuleCallableABI
from arraypipe.axes.axis_declarations import GroupingDeclaration
from arraypipe.config.input_source import InputSource
from arraypipe.measurements.concatenated_columnar_rows import ConcatenatedColumnarRows
from arraypipe.measurements.measurement_sparse_columnar_rows import MeasurementSparseColumnarRows
from arraypipe.measurements.runtime_measurements import MeasurementTable
from openhcs.interop.cellprofiler.parser_models import ModuleSetting
from arraypipe.measurements.measurement_declarations import ObjectLocationFeatureMarker
from arraypipe.config.pipeline_config import ProcessingConfig
from arraypipe.config.input_source import ReadPipelineStart
from arraypipe.config.input_source import ReadPreviousStep
from arraypipe.payload.runtime_tabular_values import ColumnarRows
from openhcs.interop.cellprofiler.runtime.measurement_recording import CellProfilerMeasurementTableModule
from openhcs.interop.cellprofiler.runtime.measurement_rows import measurement_table_rows
from openhcs.interop.cellprofiler.runtime.output_record_request import CellProfilerOutputRecordRequest
from arraypipe.axes.axis_declarations import Ungrouped
from arraypipe.payload.runtime_identifier import normalize_runtime_identifier

from arraypipe.artifacts.kinds import ArtifactType
from arraypipe.array_artifacts.payload_kinds import (
    MeasurementsArtifactType,
    ObjectLabelsArtifactType,
)
from arraypipe.artifacts.plans import ArtifactOutputPlan
from arraypipe.artifacts.relations import (
    ArtifactSpecRelation,
    SourceStackLineageSourceRelation,
)
from arraypipe.array_callable.callable_contract import CallableProjection
from arraypipe.array_callable.function_pattern_syntax import FunctionInvocationKey
from openhcs.interop.cellprofiler.setting_names import setting_names
from openhcs.interop.cellprofiler.settings_binder import SettingToKeywordBinding
from arraypipe.array_pipeline.artifact_planning import ArtifactGraph
from arraypipe.array_pipeline.artifact_declarations import ArtifactProducer
from openhcs.interop.cellprofiler.module_settings import CellProfilerModuleSettings
from arraypipe.array_callable.function_pattern_syntax import DEFAULT_GROUP_KEY
from arraypipe.array_artifacts.payload_kinds import ImageArtifactType
from arraypipe.array_pipeline.artifact_planning import artifact_producers_for_outputs
from openhcs.interop.cellprofiler.setting_names import setting_values
from openhcs.interop.cellprofiler.setting_names import split_symbol_names




_CELLPROFILER_BACKEND_PACKAGE = "openhcs.processing.backends.cellprofiler"
_CELLPROFILER_MODULE_REGISTRY = LazyDiscoveryDict(enable_cache=False)


def _required_string(value: object, name: str, owner: str) -> str:
    if not isinstance(value, str) or not value.strip():
        raise ValueError(f"{owner}.{name} must be a non-empty string.")
    return value


def _string_tuple(value: object, name: str, owner: str) -> tuple[str, ...]:
    if isinstance(value, str):
        raise TypeError(f"{owner}.{name} must be a tuple of strings, not str.")
    try:
        values = tuple(value)
    except TypeError as exc:
        raise TypeError(f"{owner}.{name} must be an iterable of strings.") from exc
    if not all((isinstance(item, str) and item.strip() for item in values)):
        raise ValueError(f"{owner}.{name} must contain only non-empty strings.")
    return values


def _module_lookup_key(name: str) -> str:
    return normalize_cellprofiler_setting_name(name)


def _declared_lookup_keys(module_type: type[CellProfilerModule]) -> frozenset[str]:
    return frozenset(
        (
            _module_lookup_key(name)
            for name in (module_type.require_module_name(), *module_type.aliases)
        )
    )


def _validate_unique_module_names(module_type: type[CellProfilerModule]) -> None:
    declared_keys = _declared_lookup_keys(module_type)
    declared_functions = module_type.declared_function_names()
    duplicate_functions = tuple(
        dict.fromkeys(
            function_name
            for function_name in declared_functions
            if declared_functions.count(function_name) > 1
        )
    )
    if duplicate_functions:
        raise ValueError(
            f"{module_type.__name__} declares duplicate CellProfiler function "
            f"names: {duplicate_functions!r}."
        )
    for existing_type in dict.values(CellProfilerModule.__registry__):
        if existing_type is module_type or (
            existing_type.__module__ == module_type.__module__
            and existing_type.__qualname__ == module_type.__qualname__
        ):
            continue
        module_overlap = declared_keys & _declared_lookup_keys(existing_type)
        if module_overlap:
            names = tuple(sorted(module_overlap))
            raise ValueError(
                f"{module_type.__name__} duplicates CellProfiler module names or "
                f"aliases declared by {existing_type.__name__}: {names!r}."
            )
        function_overlap = frozenset(declared_functions) & frozenset(
            existing_type.declared_function_names()
        )
        if function_overlap:
            names = tuple(sorted(function_overlap))
            raise ValueError(
                f"{module_type.__name__} duplicates CellProfiler function names "
                f"declared by {existing_type.__name__}: {names!r}."
            )


_CELLPROFILER_MODULE_REGISTRY_CONFIG = RegistryConfig(
    registry_dict=_CELLPROFILER_MODULE_REGISTRY,
    key_attribute="module_name",
    skip_if_no_key=True,
    registry_name="CellProfiler module",
    discovery_package=_CELLPROFILER_BACKEND_PACKAGE,
    discovery_recursive=True,
)


class CellProfilerModule(
    FunctionCatalogDeclaration,
    CellProfilerModuleCallableABI,
    CellProfilerModuleSettings,
    CellProfilerMeasurementTableModule,
    CellProfilerMeasurementFeatureOwner,
    metaclass=AutoRegisterMeta,
    registry_config=_CELLPROFILER_MODULE_REGISTRY_CONFIG,
):
    """Auto-registered base class for absorbed CellProfiler modules."""

    group_by_role: ClassVar[type[AxisRole] | None] = None
    __registry__ = _CELLPROFILER_MODULE_REGISTRY
    __registry_key__ = "module_name"
    __skip_if_no_key__ = True
    module_name: ClassVar[str | None] = None
    function_name: ClassVar[str | None] = None
    aliases: ClassVar[tuple[str, ...]] = ()
    _MODULE_LOOKUP_ATTRIBUTES: ClassVar[tuple[str, ...]] = ("module_name", "aliases")
    function_variants: ClassVar[tuple[str, ...]] = ()
    registry_catalog_module: ClassVar[str] = _CELLPROFILER_BACKEND_PACKAGE
    validated: ClassVar[bool] = True
    confidence: ClassVar[float] = 1.0
    respects_masks: ClassVar[bool] = False

    @classmethod
    def measurement_record_rows(
        cls, request: CellProfilerOutputRecordRequest
    ) -> ColumnarRows:
        rows = (
            MeasurementSparseColumnarRows.from_rows((), fields=())
            if cls.measurement_row_projection_types()
            else measurement_table_rows(request.output_value)
        )
        rows = cls.complete_table_measurement_rows(request, rows)
        return ConcatenatedColumnarRows(
            (rows, super().measurement_record_rows(request))
        )

    @staticmethod
    def number_step_invocation_blocks(
        invocation_blocks: tuple[tuple[ModuleBlock, ...], ...],
        *,
        first_module_num: int,
    ) -> tuple[tuple[tuple[ModuleBlock, ...], ...], int]:
        """Number known logical module-block tuples within one FunctionStep.

        Each outer tuple is already one declared logical module occurrence. Public
        FunctionStep reconstruction uses ``number_public_step_invocation_blocks``
        to derive those occurrences from nominal repeated-setting ownership.
        """

        if type(first_module_num) is not int or first_module_num < 1:
            raise TypeError(
                "CellProfiler module numbering requires a positive integer "
                f"first_module_num, got {first_module_num!r}."
            )
        if not isinstance(invocation_blocks, tuple):
            raise TypeError(
                "CellProfiler module numbering requires a tuple of invocation "
                "block tuples."
            )

        numbered_invocations: list[tuple[ModuleBlock, ...]] = []
        next_module_num = first_module_num
        for blocks in invocation_blocks:
            if not isinstance(blocks, tuple) or not blocks:
                raise TypeError(
                    "Each CellProfiler invocation must provide a non-empty "
                    "ModuleBlock tuple."
                )
            invalid = tuple(
                block for block in blocks if not isinstance(block, ModuleBlock)
            )
            if invalid:
                raise TypeError(
                    "CellProfiler invocation numbering requires ModuleBlock "
                    f"values, got {type(invalid[0]).__name__}."
                )
            module_numbers = tuple(
                range(next_module_num, next_module_num + len(blocks))
            )
            next_module_num += len(blocks)
            numbered_invocations.append(
                tuple(
                    replace(block, module_num=module_num)
                    for block, module_num in zip(
                        blocks,
                        module_numbers,
                        strict=True,
                    )
                )
            )

        return tuple(numbered_invocations), next_module_num

    @classmethod
    def public_invocation_module_identity(
        cls,
        invocation: NormalizedFunctionItem,
        blocks: tuple[ModuleBlock, ...],
    ) -> object:
        """Return one public invocation's declaration-owned logical module identity."""

        repeated_setting_names = tuple(
            binding.setting_name
            for binding in cls.declared_setting_bindings()
            if binding.repeated
        )
        if not repeated_setting_names:
            return (cls, invocation.key)
        projected_blocks = tuple(
            replace(
                block,
                module_num=0,
                setting_records=[
                    record
                    for record in block.setting_records
                    if not any(
                        setting_name_matches(record.name, setting_name)
                        for setting_name in repeated_setting_names
                    )
                ],
            )
            for block in blocks
        )
        return (cls, projected_blocks)

    @classmethod
    def number_public_step_invocation_blocks(
        cls,
        invocations: tuple[
            tuple[NormalizedFunctionItem, tuple[ModuleBlock, ...]], ...
        ],
        *,
        first_module_num: int,
    ) -> tuple[tuple[tuple[ModuleBlock, ...], ...], int]:
        """Number public invocations from nominal module and repeated-row identity."""

        logical_identities: list[object] = []
        numbered_invocations: list[tuple[ModuleBlock, ...]] = []
        next_module_num = first_module_num
        for invocation, blocks in invocations:
            module_type = cls.require_callable_contract_owner(invocation.contract)
            logical_identity = module_type.public_invocation_module_identity(
                invocation,
                blocks,
            )
            try:
                identity_index = logical_identities.index(logical_identity)
            except ValueError:
                (numbered_blocks,), next_module_num = cls.number_step_invocation_blocks(
                    (blocks,),
                    first_module_num=next_module_num,
                )
            else:
                module_numbers = tuple(
                    block.module_num for block in numbered_invocations[identity_index]
                )
                numbered_blocks = tuple(
                    replace(block, module_num=module_num)
                    for block, module_num in zip(
                        blocks,
                        module_numbers,
                        strict=True,
                    )
                )
            logical_identities.append(logical_identity)
            numbered_invocations.append(numbered_blocks)

        return tuple(numbered_invocations), next_module_num

    def __init_subclass__(cls, **kwargs: object) -> None:
        super().__init_subclass__(**kwargs)
        if "source_qualified_measurement_feature_enum_types" in cls.__dict__:
            raise TypeError(
                f"{cls.__name__} must inherit SourceQualifiedMeasurementFeatureModule "
                "instead of declaring source_qualified_measurement_feature_enum_types."
            )
        if "measurement_feature_enum_types" in cls.__dict__:
            raise TypeError(
                f"{cls.__name__} must declare RuntimeMeasurementFeature enum classes "
                "on the module class instead of maintaining measurement_feature_enum_types."
            )
        module_name = cls.__dict__.get("module_name")
        if module_name is None:
            return
        cls.module_name = _required_string(module_name, "module_name", cls.__name__)
        cls.aliases = _string_tuple(cls.aliases, "aliases", cls.__name__)
        cls.function_variants = _string_tuple(
            cls.function_variants, "function_variants", cls.__name__
        )
        if cls.function_name is None:
            if cls.function_variants:
                raise ValueError(
                    f"{cls.__name__} cannot declare function variants without a "
                    "primary function."
                )
        else:
            cls.function_name = _required_string(
                cls.function_name, "function_name", cls.__name__
            )
        if cls.function_name is not None and cls.function_name in cls.function_variants:
            raise ValueError(
                f"{cls.__name__} declares primary function {cls.function_name!r} as a variant."
            )
        resolved_setting_parameters = tuple(
            parameter_name
            for binding in cls.declared_setting_bindings()
            for parameter_name in binding.non_artifact_parameter_names()
        )
        duplicate_setting_parameters = tuple(
            dict.fromkeys(
                parameter_name
                for parameter_name in resolved_setting_parameters
                if resolved_setting_parameters.count(parameter_name) > 1
            )
        )
        if duplicate_setting_parameters:
            raise ValueError(
                f"{cls.__name__} declares duplicate setting keyword bindings: "
                f"{duplicate_setting_parameters!r}."
            )
        cls.confidence = float(cls.confidence)
        cls.validated = bool(cls.validated)
        if cls.group_by_role is not None and not (
            isinstance(cls.group_by_role, type)
            and issubclass(cls.group_by_role, AxisRole)
        ):
            raise TypeError(
                f"{cls.__name__}.group_by_role must be an axis role, got "
                f"{cls.group_by_role!r}."
            )
        _validate_unique_module_names(cls)
        CellProfilerModule._measurement_feature_marker_types_for_key_payload.__func__.cache_clear()
        CellProfilerModule.measurement_feature_types.__func__.cache_clear()
        CellProfilerModule.alternative_measurement_feature_part_aliases.__func__.cache_clear()
        CellProfilerModule.measurement_feature_part_rewrite_declarations.__func__.cache_clear()
        CellProfilerModule.measurement_category_prefix_declarations.__func__.cache_clear()
        CellProfilerModule.measurement_source_feature_prefix_declarations.__func__.cache_clear()
        CellProfilerModule.calculated_measurement_feature_prefix_declarations.__func__.cache_clear()
        CellProfilerModule.numbered_measurement_feature_prefix_alias_declarations.__func__.cache_clear()
        CellProfilerModule.scale_qualified_measurement_feature_prefix_declarations.__func__.cache_clear()
        MeasurementDialect.declarations_changed()

    @classmethod
    def declared_function_names(cls) -> tuple[str, ...]:
        """Project this module's primary/variant declaration into catalog names."""
        if cls.function_name is None:
            return ()
        return (str(cls.function_name), *cls.function_variants)

    @classmethod
    def contribute_source_bindings(
        cls,
        module: ModuleBlock,
        config: SourceBindingsConfig,
    ) -> SourceBindingsConfig:
        """Return source declarations contributed by one parsed setup module."""
        del cls, module
        return config

    @classmethod
    def source_bindings_for_modules(
        cls,
        modules: Iterable[ModuleBlock],
        config: SourceBindingsConfig,
    ) -> SourceBindingsConfig:
        """Fold enabled modules into one public source-binding configuration."""

        if not isinstance(config, SourceBindingsConfig):
            raise TypeError(
                "CellProfiler source binding import requires SourceBindingsConfig, "
                f"got {type(config).__name__}."
            )
        modules = tuple(modules)
        cls.discover_source_declarations(
            frozenset(_module_lookup_key(module.name) for module in modules if module.enabled),
            cls._MODULE_LOOKUP_ATTRIBUTES, _module_lookup_key, _declared_lookup_keys,
        )
        for module in modules:
            if not module.enabled:
                continue
            config = cls.require_module(module.name).contribute_source_bindings(
                module,
                config,
            )
        return config

    emits_function_step: ClassVar[bool] = True

    @classmethod
    def validate_pipeline_import(cls, module: ModuleBlock) -> None:
        """Validate whether one parsed module can enter a headless pipeline."""

        del cls, module

    @classmethod
    def runtime_adapter_for_scope(cls, scope, adapter_spec):
        """Return the CellProfiler workspace adapter for axis-scoped execution, else None."""

        return None if scope.spans_dataset else adapter_spec

    @classmethod
    def for_callable_import_identity(
        cls,
        identity: CallableImportIdentity,
    ) -> type[CellProfilerModule] | None:
        """Return the module owning one complete callable import identity."""

        if not isinstance(identity, CallableImportIdentity):
            raise TypeError(
                "CellProfiler callable ownership requires CallableImportIdentity, "
                f"got {type(identity).__name__}."
            )
        # Resolve the exact import module before reading its registered
        # declarations. This avoids discovering unrelated backend modules.
        importlib.import_module(identity.module_name)
        registered_modules = tuple(dict.values(cls.__registry__))
        matches = tuple(
            module_type
            for module_type in registered_modules
            if identity.function_name in module_type.declared_function_names()
            and CallableImportIdentity.from_callable(
                module_type._require_declared_callable(identity.function_name)
            ) == identity
        )
        if len(matches) > 1:
            raise ValueError(
                f"CellProfiler callable identity {identity.import_path!r} is owned "
                "by multiple module declarations: "
                f"{tuple(item.require_module_name() for item in matches)!r}."
            )
        return matches[0] if matches else None

    @classmethod
    def for_callable_contract(
        cls,
        contract: CallableContract,
    ) -> type[CellProfilerModule] | None:
        """Resolve and validate the CellProfiler owner of a callable contract."""

        if not isinstance(contract, CallableContract):
            raise TypeError(
                "CellProfiler callable ownership requires CallableContract, got "
                f"{type(contract).__name__}."
            )
        raw_callable = contract.resolve_canonical_raw_callable()
        identity = CallableImportIdentity.from_callable(raw_callable)
        module_type = cls.for_callable_import_identity(identity)
        if module_type is None:
            return None
        canonical_callable = module_type._require_declared_callable(
            identity.function_name
        )
        if raw_callable is not canonical_callable:
            raise ValueError(
                f"Callable import identity {identity.import_path!r} claims "
                f"CellProfiler module {module_type.__name__}, but its object is "
                "not the declaration-owned canonical callable."
            )
        module_type._validate_callable_parameter_exclusions(raw_callable, contract)
        return module_type

    @classmethod
    def require_callable_contract_owner(
        cls,
        contract: CallableContract,
    ) -> type[CellProfilerModule]:
        """Return the exact CellProfiler owner of ``contract`` or fail."""

        module_type = cls.for_callable_contract(contract)
        if module_type is None:
            identity = contract.canonical_raw_import_identity()
            raise KeyError(
                "No CellProfiler module declaration owns callable "
                f"{identity.import_path!r}."
            )
        return module_type

    @classmethod
    def require_module(cls, module_name: str) -> type[CellProfilerModule]:
        """Return the registered declaration for ``module_name`` or fail."""
        module_type = cls.for_module(module_name)
        if module_type is None:
            raise KeyError(
                f"No CellProfiler module declaration is registered for {module_name!r}."
            )
        return module_type

    @classmethod
    def require_module_name(cls) -> str:
        """Return this registered declaration's nominal module name."""

        return _required_string(cls.module_name, "module_name", cls.__name__)

    @classmethod
    def _require_declared_callable(
        cls,
        function_name: str | None = None,
    ) -> Callable[..., RuntimeFunctionOutput]:
        """Resolve the current exact callable without repeating authored preparation."""
        selected_name = cls.function_name if function_name is None else function_name
        selected_name = _required_string(
            selected_name,
            "function_name",
            cls.__name__,
        )
        if selected_name not in cls.declared_function_names():
            raise KeyError(
                f"CellProfiler module {cls.module_name!r} does not declare "
                f"function {selected_name!r}."
            )
        implementation_module = importlib.import_module(cls.__module__)
        implementation = vars(implementation_module).get(selected_name)
        if callable(implementation):
            return implementation
        package_name = cls.__module__.rpartition(".")[0]
        if package_name:
            importlib.import_module(package_name)
            package_prefix = f"{package_name}."
            matches = [
                candidate
                for module_name, module in tuple(sys.modules.items())
                if module_name.startswith(package_prefix)
                and (candidate := vars(module).get(selected_name)) is not None
                and callable(candidate)
                and getattr(candidate, "__module__", None) == module_name
            ]
            if len(matches) == 1:
                return matches[0]
            if len(matches) > 1:
                raise RuntimeError(
                    f"CellProfiler module {cls.module_name!r} declared ambiguous "
                    f"callable {selected_name!r} across sibling modules in {package_name!r}."
                )
        raise KeyError(
            f"CellProfiler module {cls.module_name!r} declares missing "
            f"callable {selected_name!r} in {cls.__module__!r}."
        )

    @classmethod
    def require_callable(
        cls,
        function_name: str | None = None,
    ) -> Callable[..., RuntimeFunctionOutput]:
        """Prepare and admit one raw callable at the authored declaration boundary."""

        implementation = cls._require_declared_callable(function_name)
        cls.prepare_declared_callable(implementation)
        cls._validate_callable_parameter_exclusions(
            implementation, CallableContract.from_callable(implementation),
        )
        return implementation

    @classmethod
    def _validate_callable_parameter_exclusions(
        cls,
        implementation: Callable[..., object],
        contract: CallableContract,
    ) -> None:
        """Keep current exclusion admission while reusing the owned declaration."""

        from python_introspect import parameter_exclusions

        excluded_names = parameter_exclusions(implementation)
        unowned_exclusions = tuple(
            sorted(excluded_names - contract.runtime_owned_parameter_names)
        )
        if unowned_exclusions:
            raise ValueError(
                f"CellProfiler module {cls.module_name!r} callable "
                f"{contract.function_name!r} excludes parameters without a runtime-owned "
                "callable contract declaration: "
                f"{unowned_exclusions!r}."
            )

    @classmethod
    def prepare_declared_callable(
        cls,
        implementation: Callable[..., object],
    ) -> None:
        """Project missing setting help onto the final public callable."""

        from python_introspect import DocstringExtractor, signature_analysis_target

        signature = inspect.signature(implementation)
        help_target = signature_analysis_target(implementation)
        documented = DocstringExtractor.extract(help_target).parameters or {}
        missing = tuple(
            binding
            for binding in cls.declared_setting_bindings()
            if binding.require_parameter_name() in signature.parameters
            and binding.require_parameter_name() not in documented
        )
        if not missing:
            return

        summary = inspect.getdoc(help_target) or (
            f"Execute the {cls.require_module_name()} CellProfiler operation."
        )
        lines = [summary, "", "Additional Parameters:"]
        lines.extend(
            f"    {binding.require_parameter_name()}: "
            f"{binding.parameter_help_description()}"
            for binding in missing
        )
        help_target.__doc__ = "\n".join(lines)

    @classmethod
    def for_module(cls, module_name: str) -> type[CellProfilerModule] | None:
        """Return the registered module class for a canonical name or alias."""
        lookup_key = _module_lookup_key(module_name)
        matches = cls.discover_source_declarations(
            frozenset((lookup_key,)), cls._MODULE_LOOKUP_ATTRIBUTES, _module_lookup_key,
            _declared_lookup_keys,
        )
        return matches[0] if matches else None

    @classmethod
    def invocation_module_blocks(
        cls, module: ModuleBlock
    ) -> tuple[ModuleBlock, ...]:
        """Return module-owned public invocation blocks for one parsed module."""
        return (module,)

    @classmethod
    def module_blocks_for_invocation(
        cls,
        *,
        invocation: NormalizedFunctionItem,
        step_context: ArtifactDeclarationStepContext,
    ) -> tuple[tuple[ModuleBlock, ...], tuple[str, ...]]:
        """Enumerate exact transient setting blocks for one public invocation.

        An empty block tuple means the scoped artifact context cannot satisfy the
        invocation with the authored identities. Import lowering uses that exact
        result to retain an identity; final compilation rejects it.
        """

        reconstruction_context = cls._artifact_context_for_group(
            step_context,
            group_key=invocation.key.group_key,
        )

        raw_callable = cls.require_callable(invocation.contract.function_name)
        invocation_callable = invocation.contract.resolve_canonical_raw_callable()
        if invocation_callable is not raw_callable:
            raise ValueError(
                f"CellProfiler invocation {invocation.key!r} does not reference "
                f"the canonical {cls.__name__} callable object."
            )
        signature = inspect.signature(raw_callable)
        explicit_kwargs = invocation.kwargs_dict
        declared_bindings = cls.declared_setting_bindings()
        records_by_position: list[tuple[ModuleSetting, ...]] = [
            () for _binding in declared_bindings
        ]
        consumed_identity_kwargs: list[str] = []

        for position, binding in enumerate(declared_bindings):
            resolved_records, consumed_name = binding.resolve_invocation_records(
                explicit_kwargs=explicit_kwargs,
                signature_parameters=signature.parameters,
                module_name=cls.require_module_name(),
            )
            if resolved_records:
                records_by_position[position] = resolved_records
            if consumed_name is not None:
                consumed_identity_kwargs.append(consumed_name)

        records = [
            record
            for position_records in records_by_position
            for record in position_records
        ]

        blocks: list[ModuleBlock] = []
        provisional_module = cls._module_block_from_setting_records(tuple(records))
        input_record_groups = cls._artifact_input_record_groups(
            module=provisional_module,
            invocation_key=invocation.key,
            step_context=reconstruction_context,
        )
        for block_position, input_records in enumerate(input_record_groups):
            block_records = (*records, *input_records)
            block_records = (
                *block_records,
                *cls._derived_identity_setting_records(
                    invocation=invocation,
                    block_position=block_position,
                    existing_records=block_records,
                    step_context=reconstruction_context,
                ),
            )
            blocks.append(cls._module_block_from_setting_records(block_records))
        consumed_identity_names = frozenset(consumed_identity_kwargs)
        finalized_blocks = cls.finalize_module_blocks_for_invocation(
            tuple(blocks),
            invocation=invocation,
            step_context=step_context,
        )
        return finalized_blocks, tuple(
            name for name in explicit_kwargs if name in consumed_identity_names
        )

    @classmethod
    def combine_callable_contracts(
        cls,
        contracts: Iterable[CallableContract],
    ) -> CallableContract:
        """Combine dynamic declarations for one canonical callable by occurrence."""

        contract_values = tuple(contracts)
        if not contract_values:
            raise ValueError(
                f"{cls.__name__}.combine_callable_contracts requires contracts."
            )
        first = contract_values[0]
        canonical_callable = cls.require_callable(first.function_name)
        expected_declaration = replace(
            first.declaration,
            artifact_inputs=ArtifactSpecCollection(()),
            artifact_outputs=ArtifactSpecCollection(()),
        )
        for contract in contract_values:
            if contract.resolve_canonical_raw_callable() is not canonical_callable:
                raise ValueError(
                    f"{cls.__name__} can only combine contracts for its canonical "
                    f"callable {canonical_callable.__name__!r}."
                )
            if (
                replace(
                    contract.declaration,
                    artifact_inputs=ArtifactSpecCollection(()),
                    artifact_outputs=ArtifactSpecCollection(()),
                )
                != expected_declaration
            ):
                raise ValueError(
                    f"{cls.__name__} dynamic callable contracts disagree outside "
                    "artifact declarations."
                )

        def combined_occurrences(
            collections: Iterable[ArtifactSpecCollection],
        ) -> ArtifactSpecCollection:
            combined: list[ArtifactSpec] = []
            for collection in collections:
                occurrence_counts: dict[ArtifactSpecRef, int] = {}
                for spec in collection:
                    ref = spec.ref()
                    occurrence_index = occurrence_counts.get(ref, 0)
                    occurrence_counts[ref] = occurrence_index + 1
                    matching_indices = tuple(
                        index
                        for index, declared in enumerate(combined)
                        if declared.ref() == ref
                    )
                    if occurrence_index == len(matching_indices):
                        combined.append(spec)
                        continue
                    declared = combined[matching_indices[occurrence_index]]
                    if (
                        declared != spec
                        or declared.parameter_name != spec.parameter_name
                    ):
                        raise ValueError(
                            f"{cls.__name__} has conflicting dynamic artifact "
                            f"declarations for occurrence {occurrence_index + 1} of "
                            f"{ref!r}: {declared!r} and {spec!r}."
                        )
            return ArtifactSpecCollection(tuple(combined))

        return replace(
            first,
            artifact_inputs=combined_occurrences(
                contract.artifact_inputs for contract in contract_values
            ),
            artifact_outputs=combined_occurrences(
                contract.artifact_outputs for contract in contract_values
            ),
        )

    @classmethod
    def invocation_callable_contract(
        cls,
        *,
        invocation: NormalizedFunctionItem,
        numbered_module_blocks: tuple[ModuleBlock, ...],
        consumed_kwarg_names: tuple[str, ...],
        step_context: ArtifactDeclarationStepContext,
    ) -> tuple[CallableContract, tuple[str, ...]]:
        """Resolve one invocation's exact canonically numbered blocks."""

        contracts: list[CallableContract] = []
        blocks = tuple(numbered_module_blocks)
        if not blocks or any(block.module_num < 1 for block in blocks):
            raise ValueError(
                "CellProfiler invocation contract construction requires a "
                "non-empty tuple of canonically numbered ModuleBlock values."
            )
        consumed_names = frozenset(consumed_kwarg_names)
        if len(consumed_names) != len(consumed_kwarg_names):
            raise ValueError(
                "CellProfiler invocation consumed kwarg names cannot contain "
                "duplicates."
            )
        raw_func = cls.require_callable(invocation.key.function_name)
        for block in blocks:
            contract = cls.callable_contract(
                module=block,
                invocation_key=invocation.key,
                step_context=step_context,
            )
            cls.validate_callable_artifact_abi(raw_func, contract)
            contracts.append(contract)
        if not contracts:
            raise ValueError(
                f"CellProfiler contract compilation produced no contracts for step "
                f"{step_context.step_index!r} ({step_context.step_name!r}), "
                f"invocation {invocation.key!r}, module {cls.__name__}."
            )
        combined = cls.combine_callable_contracts(contracts)
        resolved = replace(
            invocation.contract,
            artifact_inputs=combined.artifact_inputs,
            artifact_outputs=combined.artifact_outputs,
            repeated_return_slots=combined.repeated_return_slots,
        )
        return resolved, tuple(
            name for name in invocation.kwargs_dict if name in consumed_names
        )

    @classmethod
    def input_source_for_contract(
        cls,
        callable_contract: CallableContract,
        *,
        step_context: ArtifactDeclarationStepContext,
    ) -> type[InputSource]:
        """Resolve the main-flow anchor independently of auxiliary source inputs."""
        produced_refs = frozenset(
            producer.spec.ref().for_plan_type(ArtifactInputPlan)
            for producer in step_context.available_artifact_producers
        )
        if any(
            step_context.main_flow_artifacts.by_ref(spec.ref()) is not None
            and spec.ref() in produced_refs
            for spec in callable_contract.artifact_inputs
        ):
            return ReadPreviousStep
        if any(
            step_context.source_bindings.binding_for_artifact_ref(spec.ref())
            is not None
            for spec in callable_contract.artifact_inputs
        ):
            return ReadPipelineStart
        return ReadPreviousStep

    @classmethod
    def processing_config(
        cls,
        *,
        callable_contract: CallableContract,
        inherited: ProcessingConfig,
        step_context: ArtifactDeclarationStepContext | None = None,
    ) -> ProcessingConfig:
        """Translate one module invocation into ordinary processing semantics."""
        if not isinstance(callable_contract, CallableContract):
            raise TypeError(
                "CellProfilerModule.processing_config requires CallableContract, got "
                f"{type(callable_contract).__name__}."
            )
        if not isinstance(inherited, ProcessingConfig):
            raise TypeError(
                "CellProfilerModule.processing_config requires ProcessingConfig, got "
                f"{type(inherited).__name__}."
            )
        if callable_contract.execution_scope.spans_dataset:
            variable_components: tuple[type[Axis], ...] = ()
            group_by: type[GroupingDeclaration] | None = Ungrouped
            input_source: type[InputSource] = ReadPreviousStep
        else:
            family = AxisFamily.active()
            required_axes = tuple(
                dict.fromkeys(
                    axis
                    for role in callable_contract.required_axis_roles
                    for axis in family.with_role(role)
                )
            )
            variable_components = required_axes or tuple(inherited.variable_components)
            group_by = (
                family.one(cls.group_by_role)
                if cls.group_by_role is not None
                else inherited.group_by
            )
            input_source = inherited.input_source
            grouping_axes = () if group_by is None else group_by.grouping_axes()
            if grouping_axes and step_context is not None:
                (grouping_component,) = grouping_axes
                source_anchor_group_keys = step_context.source_bindings.component_group_keys_for_artifact_specs(
                    grouping_component,
                    cls.processing_group_scope_inputs(callable_contract),
                    step_context.available_artifacts,
                )
                if len(source_anchor_group_keys) > 1:
                    group_by = Ungrouped
        return replace(
            inherited,
            variable_components=list(variable_components),
            group_by=group_by,
            input_source=input_source,
        )

    @classmethod
    def processing_group_scope_inputs(
        cls,
        callable_contract: CallableContract,
    ) -> tuple[ArtifactSpec, ...]:
        """Keep the complete unbound payload domain available for an invocation."""
        return tuple(
            spec
            for spec in callable_contract.artifact_inputs
            if not spec.has_bound_parameter()
        )

    @classmethod
    def answer_emits_function_step(
        cls,
        executable_modules: list[tuple[type[CellProfilerModule], ModuleBlock]],
        module: ModuleBlock,
    ) -> None:
        """Answer emits_function_step branch on openhcs.interop.cellprofiler.module_declarations.CellProfilerModule."""
        executable_modules.extend(
            ((cls, block) for block in cls.invocation_module_blocks(module))
        )

    @classmethod
    def handle_feature_has_location_semantics(cls, feature_name: str) -> bool:
        parts = tuple(
            (
                part
                for part in normalize_runtime_identifier(feature_name).split("_")
                if part
            )
        )
        suffixes = tuple(
            (
                parts[len(prefix) :]
                for prefix in cls.measurement_category_prefixes
                if len(parts) > len(prefix) and parts[: len(prefix)] == prefix
            )
        )
        for feature_type in cls.measurement_feature_types():
            for feature in feature_type:
                family = tuple(
                    (part for part in feature.feature_family().split("_") if part)
                )
                if any(
                    suffix[: len(family)] == family for suffix in suffixes
                ) and ObjectLocationFeatureMarker.matches_feature(feature):
                    return True
        return False

    @classmethod
    def handle_measurement_projections(cls) -> object:
        return cls.database_measurement_field_projection()

    @classmethod
    def measurement_table_for_request(cls, request: CellProfilerOutputRecordRequest) -> MeasurementTable:
        """Return the native measurement table declared by the backend module."""
        module_type = cls.require_callable_contract_owner(request.callable_contract)
        table = module_type.measurement_table(request)
        if not isinstance(table, MeasurementTable):
            raise TypeError(
                f"{module_type.__name__}.measurement_table() must return MeasurementTable."
            )
        return table

    @classmethod
    def _collect_leading_derived_identity_settings(
        cls,
        records: list[ModuleSetting],
        *,
        invocation: NormalizedFunctionItem,
        existing_records: tuple[ModuleSetting, ...],
        existing_names: frozenset[str],
    ) -> None:
        """Append module-specific leading setting records before output derivation."""
        del records, invocation, existing_records, existing_names

    @classmethod
    def _append_missing_setting_record(
        cls,
        records: list[ModuleSetting],
        setting_name: str,
        value: str | Callable[[], str],
        *,
        existing_names: frozenset[str],
    ) -> None:
        """Append one ModuleSetting when setting_name is absent from existing_names."""
        if cls.normalize_setting_name(setting_name) not in existing_names:
            records.append(
                ModuleSetting(setting_name, value() if callable(value) else value)
            )

    @classmethod
    def _derived_identity_setting_records(
        cls,
        *,
        invocation: NormalizedFunctionItem,
        block_position: int,
        existing_records: tuple[ModuleSetting, ...],
        step_context: ArtifactDeclarationStepContext,
    ) -> tuple[ModuleSetting, ...]:
        """Derive missing output identities from canonical output bindings."""

        leading_records: list[ModuleSetting] = []
        cls._collect_leading_derived_identity_settings(
            leading_records,
            invocation=invocation,
            existing_records=existing_records,
            existing_names=cls._normalized_record_setting_names(existing_records),
        )
        leading = tuple(leading_records)
        effective_records = (*existing_records, *leading)
        module = cls._module_block_from_setting_records(effective_records)
        bindings = cls.artifact_bindings_for(
            module,
            invocation_key=invocation.key,
            plan_type=ArtifactOutputPlan,
        )
        derived: tuple[ModuleSetting, ...] = ()
        for artifact_type in dict.fromkeys(
            binding.require_artifact_type() for binding in bindings
        ):
            own = cls._derived_identity_setting_records_for_output_bindings(
                bindings=tuple(
                    binding
                    for binding in bindings
                    if binding.require_artifact_type() is artifact_type
                ),
                artifact_type=artifact_type,
                block_position=block_position,
                existing_records=(*effective_records, *derived),
                step_context=step_context,
            )
            derived = (*derived, *own)
        return (*leading, *derived)

    @classmethod
    def _derived_identity_setting_records_for_output_bindings(
        cls,
        *,
        bindings: tuple[SettingToKeywordBinding, ...],
        artifact_type: type[ArtifactType],
        block_position: int,
        existing_records: tuple[ModuleSetting, ...],
        step_context: ArtifactDeclarationStepContext,
    ) -> tuple[ModuleSetting, ...]:
        """Derive defaults for one MRO owner's declared output settings."""

        existing_names = cls._normalized_record_setting_names(existing_records)
        return tuple(
            ModuleSetting(
                setting_names(binding.setting_name)[0],
                cls.canonical_output_artifact_name(
                    artifact_type=artifact_type,
                    output_position=output_position,
                    block_position=block_position,
                    step_context=step_context,
                ),
            )
            for output_position, binding in enumerate(bindings)
            if cls.derives_missing_output_identity(binding)
            if not any(
                normalize_cellprofiler_setting_name(name) in existing_names
                for name in setting_names(binding.setting_name)
            )
        )

    @classmethod
    def _module_block_from_setting_records(
        cls,
        records: tuple[ModuleSetting, ...],
    ) -> ModuleBlock:
        """Build the transient module value shared by declaration algorithms."""

        return ModuleBlock(
            name=cls.require_module_name(),
            module_num=0,
            enabled=True,
            setting_records=list(records),
        )

    @classmethod
    def canonical_output_artifact_name(
        cls,
        *,
        artifact_type: type[ArtifactType],
        output_position: int,
        block_position: int,
        step_context: ArtifactDeclarationStepContext,
    ) -> str:
        """Return a deterministic default identity for one module output."""

        step_index = step_context.step_index
        if not isinstance(step_index, int):
            raise TypeError(
                f"{cls.__name__} requires an integer step index to derive output "
                "artifact identity."
            )
        suffix = artifact_type.value
        ordinal = output_position + block_position + 1
        return f"{cls.require_module_name()}_{step_index + 1}_{suffix}_{ordinal}"

    @classmethod
    def canonical_numbered_module_output_artifact_name(
        cls,
        module: ModuleBlock,
        *,
        artifact_type: type[ArtifactType],
        output_position: int,
    ) -> str:
        """Return the output identity owned by one exact numbered module block."""

        if module.module_num < 1:
            raise ValueError(
                f"{cls.__name__} requires a numbered module block to derive an "
                "occurrence-owned output artifact identity."
            )
        suffix = artifact_type.value
        return (
            f"{cls.require_module_name()}_{module.module_num}_{suffix}_"
            f"{output_position + 1}"
        )

    @classmethod
    def measurement_artifact_name(
        cls,
        module: ModuleBlock,
        *,
        invocation_key: FunctionInvocationKey,
        step_context: ArtifactDeclarationStepContext,
    ) -> str:
        """Return a deterministic measurement identity for one public invocation."""

        del invocation_key
        if module.module_num < 1:
            raise ValueError(
                f"{cls.__name__} requires a numbered module block to derive its "
                "measurement artifact identity."
            )
        step_name = step_context.for_step_context_measurement_artifact_name(cls)
        return f"{step_name}_{module.module_num}_measurements"

    @classmethod
    def finalize_artifact_contract_inputs(
        cls,
        module: ModuleBlock,
        *,
        invocation_key: FunctionInvocationKey,
        step_context: ArtifactDeclarationStepContext,
        artifact_inputs: ArtifactSpecCollection,
    ) -> tuple[ArtifactSpec, ...]:
        """Resolve declarations that depend on the complete input collection."""

        del (
            cls,
            module,
            invocation_key,
            step_context,
        )
        return artifact_inputs.specs

    @classmethod
    def _input_group_scope_replacements(
        cls,
        module: ModuleBlock,
        inputs: ArtifactSpecCollection,
    ) -> Iterable[ArtifactSpec]:
        """Return input specs with additional group-scope relations to replace by ref."""
        del cls, module, inputs
        return ()

    @staticmethod
    def _replace_artifact_input_specs(
        inputs: ArtifactSpecCollection,
        updated: Iterable[ArtifactSpec],
    ) -> tuple[ArtifactSpec, ...]:
        """Replace matching input artifact specs by reference while preserving order."""
        replacements = {spec.ref(): spec for spec in updated}
        if not replacements:
            return inputs.specs
        return tuple(replacements.get(spec.ref(), spec) for spec in inputs.specs)

    @classmethod
    def finalize_artifact_contract_outputs(
        cls,
        module: ModuleBlock,
        *,
        invocation_key: FunctionInvocationKey,
        step_context: ArtifactDeclarationStepContext,
        artifact_inputs: ArtifactSpecCollection,
        artifact_outputs: ArtifactSpecCollection,
    ) -> tuple[ArtifactSpec, ...]:
        """Resolve declarations that depend on the complete output collection."""

        del (
            cls,
            module,
            invocation_key,
            step_context,
            artifact_inputs,
        )
        return artifact_outputs.specs

    @classmethod
    def artifact_contract_outputs(
        cls,
        module: ModuleBlock,
        *,
        invocation_key: FunctionInvocationKey,
        step_context: ArtifactDeclarationStepContext,
        artifact_inputs: ArtifactSpecCollection,
    ) -> tuple[ArtifactSpec, ...]:
        """Construct output specs from active canonical artifact bindings."""

        bindings = cls.artifact_bindings_for(
            module,
            invocation_key=invocation_key,
            plan_type=ArtifactOutputPlan,
        )
        output_positions: dict[type[ArtifactType], int] = {}
        outputs: list[ArtifactSpec] = []
        for binding in bindings:
            artifact_type = binding.require_artifact_type()
            output_position = output_positions.get(artifact_type, 0)
            for name in cls.artifact_names_for_binding(module, binding):
                outputs.append(
                    cls.artifact_output_spec(
                        module,
                        binding=binding,
                        name=name,
                        invocation_key=invocation_key,
                        step_context=step_context,
                        artifact_inputs=artifact_inputs,
                        output_position=output_position,
                    )
                )
                output_position += 1
            output_positions[artifact_type] = output_position
        return tuple(outputs)

    @staticmethod
    def outputs_not_redeclared(
        inherited: tuple[ArtifactSpec, ...],
        owned_refs: Iterable[ArtifactSpecRef],
    ) -> tuple[ArtifactSpec, ...]:
        """Drop binding-derived outputs whose identity the module declares itself.

        A module that declares an output (with its own relations, or only when a
        setting enables it) owns that return slot; the copy the parent derives
        from the setting binding goes.
        """
        owned = frozenset(owned_refs)
        return tuple(spec for spec in inherited if spec.ref() not in owned)

    @classmethod
    def _output_objects_lineage_bindings(
        cls,
    ) -> tuple[SettingToKeywordBinding, SettingToKeywordBinding] | None:
        """Return ``(output_binding, source_binding)`` anchoring single-object lineage."""

        return None

    @classmethod
    def _output_objects_lineage_relation_type(
        cls,
        module: ModuleBlock,
    ) -> type[ArtifactSpecRelation]:
        """Return the lineage relation attached to the anchored output binding."""

        del module
        return SourceStackLineageSourceRelation

    @classmethod
    def _require_single_object_input_spec(
        cls,
        module: ModuleBlock,
        source_binding: SettingToKeywordBinding,
        artifact_inputs: ArtifactSpecCollection,
    ) -> ArtifactSpec:
        """Resolve the sole input object-label artifact referenced by ``source_binding``."""

        source_names = cls.artifact_names_for_binding(module, source_binding)
        if len(source_names) != 1:
            raise ValueError(
                f"{cls.__name__} requires exactly one source object artifact, "
                f"got {source_names!r}."
            )
        return artifact_inputs.require_by_name_and_artifact_type(
            source_names[0],
            ObjectLabelsArtifactType,
        )

    @classmethod
    def artifact_output_relations(
        cls,
        module: ModuleBlock,
        *,
        binding: SettingToKeywordBinding,
        name: str,
        invocation_key: FunctionInvocationKey,
        step_context: ArtifactDeclarationStepContext,
        artifact_inputs: ArtifactSpecCollection,
        output_position: int,
    ) -> tuple[ArtifactSpecRelation, ...]:
        """Return ordinary source-stack lineage for one declared output."""

        lineage_bindings = cls._output_objects_lineage_bindings()
        if lineage_bindings is not None:
            output_binding, source_binding = lineage_bindings
            if binding is output_binding:
                source = cls._require_single_object_input_spec(
                    module,
                    source_binding,
                    artifact_inputs,
                )
                relation_type = cls._output_objects_lineage_relation_type(module)
                return (relation_type(source=source.ref()),)
        del name, step_context, output_position
        primary_images = cls.primary_image_inputs(
            CallableProjection.from_callable(
                cls.require_callable(invocation_key.function_name)
            ).declared_contract(),
            artifact_inputs.specs,
        )
        contextual_inputs = tuple(
            spec
            for spec in artifact_inputs
            if spec.artifact_type.carries_source_image_context
        )
        lineage_inputs = ArtifactSpecCollection(
            primary_images
            or tuple(
                spec
                for spec in contextual_inputs
                if spec.artifact_type.participates_in_main_flow_output
            )
            or contextual_inputs
        )
        source = cls.single_artifact_lineage_input(lineage_inputs)
        return (
            ()
            if source is None
            else (SourceStackLineageSourceRelation(source=source.ref()),)
        )

    @classmethod
    def artifact_output_spec(
        cls,
        module: ModuleBlock,
        *,
        binding: SettingToKeywordBinding,
        name: str,
        invocation_key: FunctionInvocationKey,
        step_context: ArtifactDeclarationStepContext,
        artifact_inputs: ArtifactSpecCollection,
        output_position: int,
    ) -> ArtifactSpec:
        """Build one output spec from its exact setting binding."""

        return ArtifactSpec.output(
            name,
            binding.require_artifact_type(),
            relations=cls.artifact_output_relations(
                module,
                binding=binding,
                name=name,
                invocation_key=invocation_key,
                step_context=step_context,
                artifact_inputs=artifact_inputs,
                output_position=output_position,
            ),
        )

    @classmethod
    def measurement_output_relations(
        cls,
        module: ModuleBlock,
        *,
        invocation_key: FunctionInvocationKey,
        step_context: ArtifactDeclarationStepContext,
        artifact_inputs: ArtifactSpecCollection,
    ) -> tuple[ArtifactSpecRelation, ...]:
        """Terminate cooperative measurement-output relation declaration."""

        del cls, module, invocation_key, step_context, artifact_inputs
        return ()

    @classmethod
    def single_artifact_lineage_input(
        cls,
        artifact_inputs: ArtifactSpecCollection,
    ) -> ArtifactSpec | None:
        """Return the sole declared lineage input when it is unambiguous."""

        del cls
        refs = artifact_inputs.ref_set()
        if len(refs) != 1:
            return None
        return artifact_inputs.by_ref(next(iter(refs)))

    @classmethod
    def measurement_output_artifact(
        cls,
        module: ModuleBlock,
        *,
        invocation_key: FunctionInvocationKey,
        step_context: ArtifactDeclarationStepContext,
        artifact_inputs: ArtifactSpecCollection,
    ) -> ArtifactSpec:
        """Declare the standard CellProfiler measurement output artifact."""
        return ArtifactSpec.output(
            cls.measurement_artifact_name(
                module,
                invocation_key=invocation_key,
                step_context=step_context,
            ),
            MeasurementsArtifactType,
            measurement_feature_owner=cls,
            relations=cls.measurement_output_relations(
                module,
                invocation_key=invocation_key,
                step_context=step_context,
                artifact_inputs=artifact_inputs,
            ),
        )

    @classmethod
    def callable_contract(
        cls,
        *,
        module: ModuleBlock,
        invocation_key: FunctionInvocationKey,
        step_context: ArtifactDeclarationStepContext,
    ) -> CallableContract:
        """Resolve dynamic artifact names onto the canonical callable contract."""
        step_context = cls._artifact_context_for_group(
            step_context,
            group_key=invocation_key.group_key,
        )
        func = cls.require_callable(invocation_key.function_name)
        callable_contract = CallableProjection.from_callable(func).declared_contract()
        inputs = cls.artifact_contract_inputs(
            module,
            invocation_key=invocation_key,
            step_context=step_context,
        )
        inputs = cls.finalize_artifact_contract_inputs(
            module,
            invocation_key=invocation_key,
            step_context=step_context,
            artifact_inputs=ArtifactSpecCollection(inputs),
        )
        input_collection = ArtifactSpecCollection(inputs)
        inputs = cls._replace_artifact_input_specs(
            input_collection,
            cls._input_group_scope_replacements(module, input_collection),
        )
        remaining_inputs = list(inputs)
        primary_image_inputs = cls.primary_image_inputs(callable_contract, inputs)
        for primary_image_input in primary_image_inputs:
            remaining_inputs.remove(primary_image_input)
        artifact_inputs = ArtifactSpecCollection(
            (*primary_image_inputs, *remaining_inputs)
        )
        outputs = cls.artifact_contract_outputs(
            module,
            invocation_key=invocation_key,
            step_context=step_context,
            artifact_inputs=artifact_inputs,
        )
        outputs = cls.finalize_artifact_contract_outputs(
            module,
            invocation_key=invocation_key,
            step_context=step_context,
            artifact_inputs=artifact_inputs,
            artifact_outputs=ArtifactSpecCollection(outputs),
        )
        artifact_outputs = ArtifactSpecCollection(outputs)
        artifact_outputs.unique(conflict_context="module artifact output")
        resolved = replace(
            callable_contract,
            artifact_inputs=artifact_inputs,
            artifact_outputs=artifact_outputs,
            repeated_return_slots=cls.repeated_return_slots(artifact_inputs),
        )
        resolved.validate_artifact_relation_refs(owner_name=cls.__name__)
        return resolved

    @classmethod
    def finalize_module_blocks_for_invocation(
        cls,
        blocks: tuple[ModuleBlock, ...],
        *,
        invocation: NormalizedFunctionItem,
        step_context: ArtifactDeclarationStepContext,
    ) -> tuple[ModuleBlock, ...]:
        """Apply module-owned transformations after generic reconstruction."""

        del cls, invocation, step_context
        return blocks

    @classmethod
    def _artifact_input_record_groups(
        cls,
        *,
        module: ModuleBlock,
        invocation_key: FunctionInvocationKey,
        step_context: ArtifactDeclarationStepContext,
    ) -> tuple[tuple[ModuleSetting, ...], ...]:
        """Reconstruct missing input identities from the scoped artifact context."""

        bindings = cls.artifact_input_bindings_for_reconstruction(
            module,
            invocation_key=invocation_key,
            step_context=step_context,
        )
        groups: tuple[tuple[ModuleSetting, ...], ...] = ((),)
        for domain_key in dict.fromkeys(
            binding.artifact_input_domain_key() for binding in bindings
        ):
            groups = cls._combine_artifact_input_record_groups(
                groups,
                cls._artifact_input_record_groups_for_bindings(
                    module=module,
                    invocation_key=invocation_key,
                    bindings=tuple(
                        binding
                        for binding in bindings
                        if binding.artifact_input_domain_key() == domain_key
                    ),
                    step_context=step_context,
                ),
            )
        return groups

    @classmethod
    def artifact_input_bindings_for_reconstruction(
        cls,
        module: ModuleBlock,
        *,
        invocation_key: FunctionInvocationKey,
        step_context: ArtifactDeclarationStepContext,
    ) -> tuple[SettingToKeywordBinding, ...]:
        """Return active input bindings before generic ordered assignment."""

        del step_context
        return cls.artifact_bindings_for(
            module,
            invocation_key=invocation_key,
            plan_type=ArtifactInputPlan,
        )

    @classmethod
    def _artifact_input_record_groups_for_bindings(
        cls,
        *,
        module: ModuleBlock,
        invocation_key: FunctionInvocationKey,
        bindings: tuple[SettingToKeywordBinding, ...],
        step_context: ArtifactDeclarationStepContext,
    ) -> tuple[tuple[ModuleSetting, ...], ...]:
        """Derive one artifact kind's missing setting rows from current flow."""

        existing_names = cls._normalized_record_setting_names(module.iter_settings())
        missing_bindings: list[SettingToKeywordBinding] = []
        for binding in bindings:
            if any(
                normalize_cellprofiler_setting_name(name) in existing_names
                for name in setting_names(binding.setting_name)
            ):
                continue
            missing_bindings.append(binding)
        if not missing_bindings:
            return ((),)

        def unassigned_specs(
            binding: SettingToKeywordBinding,
            specs: tuple[ArtifactSpec, ...],
        ) -> tuple[ArtifactSpec, ...]:
            remaining = list(specs)
            consumed_names = (
                name
                for existing_binding in bindings
                if existing_binding not in missing_bindings
                if existing_binding.runtime_parameter_name
                == binding.runtime_parameter_name
                for name in cls.artifact_names_for_binding(module, existing_binding)
            )
            for consumed_name in consumed_names:
                matching_position = next(
                    (
                        position
                        for position, spec in enumerate(remaining)
                        if spec.name == consumed_name
                    ),
                    None,
                )
                if matching_position is not None:
                    remaining.pop(matching_position)
            return tuple(remaining)

        candidate_specs = tuple(
            unassigned_specs(
                binding,
                cls._available_artifact_input_specs(
                    binding=binding,
                    invocation_key=invocation_key,
                    step_context=step_context,
                ),
            )
            for binding in missing_bindings
        )
        if len(missing_bindings) == 1 and missing_bindings[0].repeated:
            return (
                tuple(
                    ModuleSetting(
                        setting_names(missing_bindings[0].setting_name)[0],
                        spec.name,
                    )
                    for spec in candidate_specs[0]
                ),
            )
        if len(missing_bindings) == 1:
            if not candidate_specs[0]:
                return ()
            return tuple(
                (
                    ModuleSetting(
                        setting_names(missing_bindings[0].setting_name)[0],
                        spec.name,
                    ),
                )
                for spec in candidate_specs[0]
            )
        candidate_refs = tuple(
            tuple(spec.ref().for_plan_type(ArtifactInputPlan) for spec in specs)
            for specs in candidate_specs
        )
        if all(refs == candidate_refs[0] for refs in candidate_refs[1:]):
            specs = candidate_specs[0]
            repeated_positions = tuple(
                position
                for position, binding in enumerate(missing_bindings)
                if binding.repeated
            )
            if len(repeated_positions) > 1 or (
                repeated_positions
                and repeated_positions[0] != len(missing_bindings) - 1
            ):
                return ()
            scalar_count = len(missing_bindings) - len(repeated_positions)
            if len(specs) < scalar_count:
                return ()
            records: list[ModuleSetting] = []
            candidate_position = 0
            for binding in missing_bindings:
                assigned_specs = (
                    specs[candidate_position:]
                    if binding.repeated
                    else specs[candidate_position : candidate_position + 1]
                )
                records.extend(
                    ModuleSetting(setting_names(binding.setting_name)[0], spec.name)
                    for spec in assigned_specs
                )
                candidate_position += len(assigned_specs)
            return (tuple(records),)
        if any(not specs for specs in candidate_specs):
            return ()
        candidates_by_lineage: list[dict[ArtifactSpecRef, ArtifactSpec]] = []
        for specs in candidate_specs:
            by_lineage: dict[ArtifactSpecRef, ArtifactSpec] = {}
            for spec in specs:
                lineage = spec.source_stack_scope_identity()
                if lineage in by_lineage:
                    return ()
                by_lineage[lineage] = spec
            candidates_by_lineage.append(by_lineage)
        lineage_order = tuple(candidates_by_lineage[0])
        if any(
            tuple(candidates) != lineage_order for candidates in candidates_by_lineage
        ):
            return ()
        return tuple(
            tuple(
                ModuleSetting(
                    setting_names(binding.setting_name)[0],
                    candidates[lineage].name,
                )
                for binding, candidates in zip(
                    missing_bindings,
                    candidates_by_lineage,
                    strict=True,
                )
            )
            for lineage in lineage_order
        )

    @staticmethod
    def _combine_artifact_input_record_groups(
        earlier: tuple[tuple[ModuleSetting, ...], ...],
        later: tuple[tuple[ModuleSetting, ...], ...],
    ) -> tuple[tuple[ModuleSetting, ...], ...]:
        """Compose independent input-row alternatives in declaration order."""

        return tuple((*left, *right) for left in earlier for right in later)

    @classmethod
    def derives_missing_output_identity(
        cls,
        binding: SettingToKeywordBinding,
    ) -> bool:
        """Return whether reconstruction should synthesize this output setting."""

        del cls, binding
        return True

    @classmethod
    def artifact_bindings_for(
        cls,
        module: ModuleBlock,
        *,
        invocation_key: FunctionInvocationKey | None = None,
        plan_type: type[ArtifactInputPlan] | type[ArtifactOutputPlan] | None = None,
        artifact_type: type[ArtifactType] | None = None,
    ) -> tuple[SettingToKeywordBinding, ...]:
        """Return active artifact bindings from the canonical setting declarations."""

        bindings = cls.active_artifact_bindings(
            module,
            invocation_key=invocation_key,
        )
        return tuple(
            binding
            for binding in bindings
            if plan_type is None or binding.require_artifact_plan_type() is plan_type
            if artifact_type is None or binding.require_artifact_type() is artifact_type
        )

    @classmethod
    def declared_artifact_bindings(
        cls,
        *,
        plan_type: type[ArtifactInputPlan] | type[ArtifactOutputPlan] | None = None,
        artifact_type: type[ArtifactType] | None = None,
    ) -> tuple[SettingToKeywordBinding, ...]:
        """Return the class-declared artifact bindings before value selection."""

        return tuple(
            artifact_binding
            for binding in cls.declared_setting_bindings()
            for artifact_binding in binding.as_artifact_binding_tuple()
            if plan_type is None
            or artifact_binding.require_artifact_plan_type() is plan_type
            if artifact_type is None
            or artifact_binding.require_artifact_type() is artifact_type
        )

    @classmethod
    def active_artifact_bindings(
        cls,
        module: ModuleBlock | None = None,
        *,
        invocation_key: FunctionInvocationKey | None = None,
    ) -> tuple[SettingToKeywordBinding, ...]:
        """Return artifact bindings active for one exact module invocation."""

        del module, invocation_key
        return cls.declared_artifact_bindings()

    @classmethod
    def artifact_names_for_binding(
        cls,
        module: ModuleBlock,
        binding: SettingToKeywordBinding,
    ) -> tuple[str, ...]:
        """Return artifact identities selected by one exact binding."""

        return tuple(
            name
            for value in setting_values(module, binding.setting_name)
            for name in split_symbol_names(value)
        )

    @classmethod
    def main_flow_output_specs(
        cls,
        main_flow_candidates: tuple[ArtifactSpec, ...],
    ) -> tuple[ArtifactSpec, ...]:
        """Publish every eligible image output through canonical main flow."""

        del cls
        return tuple(
            ArtifactSpecCollection(main_flow_candidates).of_artifact_type(
                ImageArtifactType
            )
        )

    @classmethod
    def advance_artifact_context(
        cls,
        step_context: ArtifactDeclarationStepContext,
        *,
        contract: CallableContract,
        invocation_key: FunctionInvocationKey,
    ) -> ArtifactDeclarationStepContext:
        """Advance declaration state using this module's main-flow semantics."""

        main_flow_artifacts = step_context.main_flow_artifacts
        published_main_flow_outputs = cls.main_flow_output_specs(
            tuple(
                spec
                for spec in contract.artifact_outputs
                if spec.participates_in_main_flow
            )
        )
        if published_main_flow_outputs:
            main_flow_artifacts = ArtifactSpecCollection(
                spec.for_plan_type(ArtifactInputPlan)
                for spec in published_main_flow_outputs
            )
        if invocation_key.group_key != DEFAULT_GROUP_KEY:
            producer_groups: tuple[str | None, ...] = (invocation_key.group_key,)
        elif (
            step_context.source_bindings.binding_declarations
            and step_context.group_by.grouping_axes()
        ):
            (grouped_component,) = step_context.group_by.grouping_axes()
            scoped_outputs = tuple(
                spec for spec in contract.artifact_outputs if spec.group_scope_sources()
            )
            producer_groups = (
                step_context.source_bindings.component_group_keys_for_artifact_specs(
                    grouped_component,
                    scoped_outputs or contract.artifact_inputs,
                    step_context.available_artifacts,
                )
                or (None,)
            )
        else:
            producer_groups = (None,)
        return step_context.advance_artifact_graph(
            ArtifactGraph(
                producers=artifact_producers_for_outputs(
                    contract.artifact_outputs,
                    groups=producer_groups,
                    invocation_keys=(invocation_key,),
                )
            ),
            main_flow_artifacts=main_flow_artifacts,
        )

    @classmethod
    def _artifact_context_for_group(
        cls,
        step_context: ArtifactDeclarationStepContext,
        *,
        group_key: str,
    ) -> ArtifactDeclarationStepContext:
        """Return the exact artifact scope represented by one invocation group."""

        del cls
        source_bindings = step_context.source_bindings
        main_flow_artifacts = step_context.main_flow_artifacts
        if group_key != DEFAULT_GROUP_KEY and source_bindings.binding_declarations:
            (grouped_component,) = step_context.group_by.grouping_axes()
            scoped_bindings = tuple(
                binding
                for binding in source_bindings.binding_declarations
                if binding.is_compatible_with_component_group(
                    grouped_component,
                    group_key,
                )
            )
            if source_bindings.primary_plane_bindings and not any(
                binding in source_bindings.primary_plane_bindings
                for binding in scoped_bindings
            ):
                raise ValueError(
                    f"No source binding declares {grouped_component.name} "
                    f"group {group_key!r}."
                )
            source_bindings = replace(
                source_bindings,
                bindings=scoped_bindings,
            )
        if group_key != DEFAULT_GROUP_KEY:
            excluded_producer_refs = frozenset(
                producer.spec.ref().for_plan_type(ArtifactInputPlan)
                for producer in step_context.available_artifact_producers
                if None not in producer.groups and group_key not in producer.groups
            )
            main_flow_artifacts = ArtifactSpecCollection(
                spec
                for spec in main_flow_artifacts.specs
                if spec.ref() not in excluded_producer_refs
            )
        scoped_context = replace(
            step_context,
            source_bindings=source_bindings,
            main_flow_artifacts=main_flow_artifacts,
        )
        if not source_bindings.binding_declarations:
            return scoped_context
        return scoped_context.with_source_declarations(
            binding.input_spec() for binding in source_bindings.primary_plane_bindings
        )

    @classmethod
    def _available_artifact_input_specs(
        cls,
        *,
        binding: SettingToKeywordBinding,
        invocation_key: FunctionInvocationKey,
        step_context: ArtifactDeclarationStepContext,
    ) -> tuple[ArtifactSpec, ...]:
        """Return exact scoped input specs in their declared flow order."""

        artifact_type = binding.require_artifact_type()
        main_flow_specs = step_context.main_flow_artifacts.of_artifact_type(
            artifact_type
        )
        producer_specs = tuple(
            producer.spec
            for producer in step_context.available_artifact_producers
            if producer.spec.artifact_type is artifact_type
            if invocation_key.group_key == DEFAULT_GROUP_KEY
            or None in producer.groups
            or invocation_key.group_key in producer.groups
        )
        return binding.for_binding_available_artifact_input_specs(
            producer_specs,
            main_flow_specs,
            step_context,
            artifact_type,
        )

    @classmethod
    def _available_artifact_producers_for_input(
        cls,
        spec: ArtifactSpec,
        *,
        step_context: ArtifactDeclarationStepContext,
    ) -> tuple[ArtifactProducer, ...]:
        """Return producers owning this exact artifact identity."""

        del cls
        input_ref = spec.ref().for_plan_type(ArtifactInputPlan)
        return tuple(
            producer
            for producer in step_context.available_artifact_producers
            if producer.spec.ref().for_plan_type(ArtifactInputPlan) == input_ref
        )

    @staticmethod
    def _normalized_record_setting_names(
        records: Iterable[ModuleSetting],
    ) -> frozenset[str]:
        return frozenset(
            normalize_cellprofiler_setting_name(record.name) for record in records
        )

    @classmethod
    def artifact_inputs_from_bindings(
        cls,
        module: ModuleBlock,
        bindings: tuple[SettingToKeywordBinding, ...],
        *,
        invocation_key: FunctionInvocationKey,
        step_context: ArtifactDeclarationStepContext,
    ) -> tuple[ArtifactSpec, ...]:
        """Resolve exact input bindings through the scoped artifact context."""

        inputs: list[ArtifactSpec] = []
        for binding in bindings:
            inputs.extend(
                cls.artifact_inputs_for_binding(
                    module,
                    binding=binding,
                    invocation_key=invocation_key,
                    step_context=step_context,
                )
            )
        return tuple(inputs)

    @classmethod
    def artifact_inputs_for_binding(
        cls,
        module: ModuleBlock,
        *,
        binding: SettingToKeywordBinding,
        invocation_key: FunctionInvocationKey,
        step_context: ArtifactDeclarationStepContext,
    ) -> tuple[ArtifactSpec, ...]:
        """Resolve one active binding through its nominal declaration owner."""

        declared_names = cls.artifact_names_for_binding(module, binding)
        if binding.repeated:
            names = declared_names
        elif not declared_names:
            names = ()
        else:
            name = declared_names[0]
            if any(declared_name != name for declared_name in declared_names[1:]):
                raise ValueError(
                    f"Module {module.name} declares one artifact role for "
                    f"{setting_names(binding.setting_name)[0]!r}, but its setting "
                    f"rows select conflicting artifacts {declared_names!r}."
                )
            names = (name,)
        return binding.for_binding_artifact_inputs_for_binding(
            names,
            step_context,
            cls,
            module,
            invocation_key,
        )

    @classmethod
    def artifact_input_occurrences_for_binding(
        cls,
        modules: Iterable[ModuleBlock],
        *,
        binding: SettingToKeywordBinding,
        invocation_key: FunctionInvocationKey,
        step_context: ArtifactDeclarationStepContext,
    ) -> tuple[tuple[ArtifactSpec, ...], ...]:
        """Resolve one binding without erasing reconstructed block occurrences."""

        return tuple(
            cls.artifact_inputs_for_binding(
                module,
                binding=binding,
                invocation_key=invocation_key,
                step_context=step_context,
            )
            for module in modules
            if binding
            in cls.active_artifact_bindings(
                module,
                invocation_key=invocation_key,
            )
        )

    @classmethod
    def artifact_input_ref_occurrences_equivalent(
        cls,
        *,
        binding: SettingToKeywordBinding,
        target: tuple[tuple[ArtifactSpecRef, ...], ...],
        candidate: tuple[tuple[ArtifactSpecRef, ...], ...],
    ) -> bool:
        """Compare exact binding occurrences using declaration-owned cardinality."""

        del cls
        if binding.preserves_artifact_input_occurrence_partitions():
            return target == candidate
        unmatched_candidates = list(candidate)
        for target_occurrence in target:
            try:
                matching_position = unmatched_candidates.index(target_occurrence)
            except ValueError:
                return False
            unmatched_candidates.pop(matching_position)
        return not unmatched_candidates

    @classmethod
    def bind_artifact_input(
        cls,
        binding: SettingToKeywordBinding,
        spec: ArtifactSpec,
    ) -> ArtifactSpec:
        """Bind one resolved artifact occurrence to its exact runtime target."""

        del cls
        return replace(
            spec.for_plan_type(ArtifactInputPlan),
            parameter_name=binding.runtime_parameter_name,
        )

    @classmethod
    def require_available_artifact_input(
        cls,
        module: ModuleBlock,
        *,
        binding: SettingToKeywordBinding,
        name: str,
        invocation_key: FunctionInvocationKey,
        step_context: ArtifactDeclarationStepContext,
    ) -> ArtifactSpec:
        """Return one exact context-owned input artifact or fail."""

        artifact_type = binding.require_artifact_type()
        input_ref = ArtifactSpec.input(name, artifact_type).ref()
        source_binding = step_context.source_bindings.binding_for_artifact_ref(
            input_ref
        )
        main_flow_spec = step_context.main_flow_artifacts.by_name_and_artifact_type(
            name,
            artifact_type,
        )
        producer_specs = tuple(
            producer.spec.for_plan_type(ArtifactInputPlan)
            for producer in cls._available_artifact_producers_for_input(
                ArtifactSpec.input(name, artifact_type),
                step_context=step_context,
            )
        )
        candidates = ArtifactSpecCollection(
            (
                *((source_binding.input_spec(),) if source_binding is not None else ()),
                *((main_flow_spec,) if main_flow_spec is not None else ()),
                *producer_specs,
            )
        ).unique(conflict_context="available artifact input")
        if len(candidates) == 1:
            return cls.bind_artifact_input(binding, candidates[0])
        if len(candidates) > 1:
            raise ValueError(
                f"Module {module.name} has conflicting context declarations for "
                f"{artifact_type.value} artifact {name!r}: {candidates!r}."
            )

        matching_available_spec = (
            step_context.available_artifacts.by_name_and_artifact_type(
                name,
                artifact_type,
            )
        )
        if matching_available_spec is not None:
            producers = cls._available_artifact_producers_for_input(
                ArtifactSpec.input(name, artifact_type),
                step_context=step_context,
            )
            raise ValueError(
                f"Module {module.name} references available "
                f"{artifact_type.value} artifact {name!r}, but no exact "
                "source binding, scoped main-flow declaration, or ArtifactProducer "
                f"owns it; candidates={producers!r}."
            )

        conflicting_types = tuple(
            dict.fromkeys(
                spec.artifact_type.value
                for spec in (
                    *step_context.available_artifacts.specs,
                    *step_context.main_flow_artifacts.specs,
                )
                if spec.name == name
            )
        )
        if conflicting_types:
            raise ValueError(
                f"Module {module.name} references {name!r} as "
                f"{artifact_type.value}, but current artifacts "
                f"declare types {conflicting_types!r}."
            )
        raise ValueError(
            f"Module {module.name} references unknown "
            f"{artifact_type.value} artifact {name!r}."
        )

    @classmethod
    def artifact_contract_inputs(
        cls,
        module: ModuleBlock,
        *,
        invocation_key: FunctionInvocationKey,
        step_context: ArtifactDeclarationStepContext,
    ) -> tuple[ArtifactSpec, ...]:
        """Construct input specs from active canonical artifact bindings."""

        return cls.artifact_inputs_from_bindings(
            module,
            cls.artifact_bindings_for(
                module,
                invocation_key=invocation_key,
                plan_type=ArtifactInputPlan,
            ),
            invocation_key=invocation_key,
            step_context=step_context,
        )

    @classmethod
    def repeated_return_slots(
        cls,
        artifact_inputs: ArtifactSpecCollection,
    ) -> tuple[int, ...]:
        """Return slots that refill an output an earlier slot declares (none)."""
        del cls, artifact_inputs
        return ()


class PlannedCellProfilerModule(CellProfilerModule):
    """CellProfiler module whose settings parse into a typed module plan."""

    @classmethod
    @abstractmethod
    def plan(cls, module: ModuleBlock) -> object:
        """Return the typed settings plan for one module block."""


