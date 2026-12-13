"""CellProfiler module class declarations.

This file owns the registered CellProfiler module catalog and discovery boundary.
"""
from __future__ import annotations


from abc import abstractmethod
import importlib
import inspect
import sys
from collections.abc import Callable, Iterable
from dataclasses import replace
from typing import (
    Any,
    ClassVar,
)

from arraypipe.axes.axis_declarations import AxisRole
from arraypipe.callable.callable_contract import CallableContract
from arraypipe.callable.callable_declarations import CallableImportIdentity
from arraypipe.callable.catalog_declarations import FunctionCatalogDeclaration
from arraypipe.callable.function_pattern_syntax import NormalizedFunctionItem
from arraypipe.config.pipeline_config import SourceBindingsConfig
from arraypipe.measurements.measurement_dialect import MeasurementDialect
from metaclass_registry import AutoRegisterMeta, LazyDiscoveryDict, RegistryConfig

from openhcs.interop.cellprofiler.module_invocation_contracts import (
    CellProfilerModuleInvocationMixin,
)
from openhcs.interop.cellprofiler.parser_models import ModuleBlock
from openhcs.interop.cellprofiler.setting_names import (
    setting_name_matches,
)
from openhcs.interop.cellprofiler_setting_normalization import (
    normalize_cellprofiler_setting_name,
)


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
    CellProfilerModuleInvocationMixin,
    metaclass=AutoRegisterMeta,
    registry_config=_CELLPROFILER_MODULE_REGISTRY_CONFIG,
):
    """Auto-registered base class for absorbed CellProfiler modules."""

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
            if module_type.__module__ == identity.module_name
            and identity.function_name in module_type.declared_function_names()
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
    ) -> Callable[..., Any]:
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
    ) -> Callable[..., Any]:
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
        implementation: Callable[..., Any],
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
        implementation: Callable[..., Any],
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


class PlannedCellProfilerModule(CellProfilerModule):
    """CellProfiler module whose settings parse into a typed module plan."""

    @classmethod
    @abstractmethod
    def plan(cls, module: ModuleBlock) -> object:
        """Return the typed settings plan for one module block."""


