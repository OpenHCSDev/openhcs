"""Nominal settings authorities for CellProfiler modules."""

from __future__ import annotations

from dataclasses import dataclass
import inspect
from collections.abc import Mapping
from enum import Enum
from types import UnionType
from typing import (
    Any,
    ClassVar,
    Union,
    get_args,
    get_origin,
    get_type_hints,
)

from arraypipe.callable.callable_contract import CallableContract
from metaclass_registry.own_declarations import OwnDeclarations

from openhcs.interop.cellprofiler.module_setting_coverage import (
    BoundModuleSettings,
    ModuleSettingCoverageRecord,
    ModuleSettingCoverageStatus,
    ModuleSettingRowRecord,
    UnmappedModuleSettingsError,
)
from openhcs.interop.cellprofiler.parser_models import ModuleBlock
from openhcs.interop.cellprofiler.setting_names import (
    SettingNameFamily,
    setting_name_matches,
    setting_names,
    setting_values,
    split_symbol_names,
)
from openhcs.interop.cellprofiler.settings_binder import (
    SettingToKeywordBinding,
    coerce_cellprofiler_enum,
)
from openhcs.interop.cellprofiler_setting_normalization import (
    normalize_cellprofiler_setting_name,
)

from openhcs.interop.cellprofiler.settings_binder import SettingsBinder
from inspect import Parameter, signature


def _enum_type_from_annotation(annotation: Any) -> type[Enum] | None:
    """Return the callable-owned Enum type declared by an annotation."""
    if isinstance(annotation, type) and issubclass(annotation, Enum):
        return annotation
    origin = get_origin(annotation)
    if origin in (Union, UnionType, tuple):
        for arg in get_args(annotation):
            enum_type = _enum_type_from_annotation(arg)
            if enum_type is not None:
                return enum_type
    return None


def _coerce_callable_enum_kwarg(value: Any, enum_type: type[Enum]) -> Any:
    """Coerce one bound kwarg value to the callable-owned Enum type."""
    if value is None:
        return None
    if isinstance(value, tuple):
        return tuple(_coerce_callable_enum_kwarg(item, enum_type) for item in value)
    if isinstance(value, enum_type):
        return value
    return coerce_cellprofiler_enum(enum_type, value)


@dataclass(frozen=True, slots=True)
class CellProfilerContractSettings:
    """Compile-time settings authority bound to one module declaration and contract."""

    module_type: type[CellProfilerModuleSettings]
    contract: CallableContract

    def compile_time_parameter_names(self) -> tuple[str, ...]:
        """Derive compile-only kwargs from the exact setting/ABI declarations."""
        signature = inspect.signature(
            self.module_type.require_callable(self.contract.function_name)
        )
        return SettingToKeywordBinding.compile_time_parameter_names(
            self.module_type.declared_setting_bindings(),
            signature.parameters,
        )

    def normalize_authoring_kwargs(
        self, kwargs: Mapping[str, object],
    ) -> dict[str, object]:
        """Keep authored choices and project defaults through declaration hooks."""
        if not any(name in kwargs for name in self.compile_time_parameter_names()):
            return dict(kwargs)
        module = self.module_type._module_block_from_setting_records(
            tuple(
                record
                for binding in self.module_type.declared_setting_bindings()
                for record in binding.records_from_kwargs(kwargs)
            )
        )
        return {
            **self.module_type.authoring_default_kwargs(
                module, authored_kwargs=kwargs
            ),
            **kwargs,
        }


class CellProfilerModuleSettings(OwnDeclarations):
    setting_bindings: ClassVar[tuple[SettingToKeywordBinding, ...]] = ()
    ignored_settings: ClassVar[tuple[str | SettingNameFamily, ...]] = ()

    @classmethod
    def authoring_default_kwargs(
        cls, module: ModuleBlock, *, authored_kwargs: Mapping[str, object],
    ) -> Mapping[str, object]:
        """Concrete declarations may derive defaults from their setting rows."""
        return {}

    @classmethod
    def declared_setting_bindings(cls) -> tuple[SettingToKeywordBinding, ...]:
        """Return explicit setting bindings composed through the module MRO."""

        bindings: list[SettingToKeywordBinding] = []
        for owner_type, declared in cls.own_declarations(
            "setting_bindings", reversed(cls.__mro__)
        ):
            for binding in declared:
                if not isinstance(binding, SettingToKeywordBinding):
                    raise TypeError(
                        f"{owner_type.__name__}.setting_bindings must contain "
                        "SettingToKeywordBinding values."
                    )
                bindings.append(binding)
        return tuple(bindings)

    @classmethod
    def normalize_setting_name(cls, setting_name: str) -> str:
        """Return the canonical lookup key for CellProfiler setting labels."""
        del cls
        return normalize_cellprofiler_setting_name(setting_name)

    @classmethod
    def _bind_declared_settings(
        cls,
        module: ModuleBlock,
        *,
        binder: SettingsBinder,
    ) -> BoundModuleSettings:
        """Bind rows using setting declarations inherited by this module class."""
        setting_bindings = cls.declared_setting_bindings()
        ignored_settings = tuple(cls.ignored_settings_for(module))
        module_binder = binder.for_module(module)
        bound_details = module_binder.bind_with_details()
        kwargs = module_binder.bind_declared(setting_bindings)
        for binding in setting_bindings:
            if not binding.repeated:
                continue
            values = tuple(
                name
                for value in setting_values(module, binding.setting_name)
                for name in split_symbol_names(value)
            )
            if values:
                kwargs[binding.require_parameter_name()] = (
                    values[0] if len(values) == 1 else values
                )
        mapped_settings = {
            normalize_cellprofiler_setting_name(setting_name)
            for binding in setting_bindings
            for setting_name in setting_names(binding.setting_name)
        }
        mapped_settings.update(
            (
                normalize_cellprofiler_setting_name(concrete_setting_name)
                for setting_name in ignored_settings
                for concrete_setting_name in setting_names(setting_name)
            )
        )
        unmapped_kwargs = {
            detail.name: detail.original_value
            for detail in bound_details
            if detail.name not in mapped_settings
        }
        return BoundModuleSettings(kwargs, unmapped_kwargs)

    @classmethod
    def _finalize_bound_settings(
        cls,
        module: ModuleBlock,
        *,
        binder: SettingsBinder,
        bound: BoundModuleSettings,
    ) -> BoundModuleSettings:
        """Validate and annotate a binding result produced by this declaration."""
        del binder
        bound = bound.with_replaced_kwargs(
            cls._coerce_kwargs_to_callable_signature(bound.kwargs)
        )
        ignored_setting_names = frozenset(
            (
                normalize_cellprofiler_setting_name(concrete_name)
                for setting_name in cls.ignored_settings_for(module)
                for concrete_name in setting_names(setting_name)
            )
        )
        unmapped_kwargs = {
            setting_name: value
            for setting_name, value in bound.unmapped_kwargs.items()
            if setting_name not in ignored_setting_names
        }
        setting_coverage: list[ModuleSettingCoverageRecord] = []
        for setting in module.iter_settings():
            normalized_name = normalize_cellprofiler_setting_name(setting.name)
            setting_coverage.append(
                ModuleSettingCoverageRecord(
                    module_name=module.name,
                    module_num=module.module_num,
                    setting_name=setting.name,
                    normalized_setting_name=normalized_name,
                    value=setting.value,
                    status=ModuleSettingCoverageStatus.for_setting(
                        normalized_name,
                        unmapped_kwargs=bound.unmapped_kwargs,
                        ignored_setting_names=ignored_setting_names,
                    ),
                )
            )
        if unmapped_kwargs:
            raise UnmappedModuleSettingsError(
                tuple(
                    (
                        ModuleSettingRowRecord(
                            module_name=module.name,
                            module_num=module.module_num,
                            setting_name=setting_name,
                            normalized_setting_name=setting_name,
                            value=value,
                        )
                        for setting_name, value in sorted(unmapped_kwargs.items())
                    )
                )
            )
        return BoundModuleSettings(
            bound.kwargs,
            unmapped_kwargs,
            tuple(setting_coverage),
        )

    @classmethod
    def _coerce_kwargs_to_callable_signature(
        cls,
        kwargs: Mapping[str, Any],
    ) -> Mapping[str, Any]:
        """Return kwargs using enum classes declared by the runtime callable."""

        if not kwargs:
            return kwargs
        absorbed_function = cls.require_callable(str(cls.function_name))
        annotations = get_type_hints(absorbed_function)
        parameters = signature(absorbed_function).parameters
        coerced: dict[str, Any] = {}
        for parameter_name, value in kwargs.items():
            parameter = parameters.get(parameter_name)
            if parameter is None:
                coerced[parameter_name] = value
                continue
            annotation = annotations.get(parameter_name)
            enum_type = (
                _enum_type_from_annotation(annotation)
                if annotation is not None
                else None
            )
            if (
                enum_type is None
                and parameter.default is not Parameter.empty
                and isinstance(parameter.default, Enum)
            ):
                enum_type = type(parameter.default)
            if enum_type is None:
                coerced[parameter_name] = value
                continue
            coerced[parameter_name] = _coerce_callable_enum_kwarg(value, enum_type)
        return coerced

    @classmethod
    def bind_settings(
        cls,
        module: ModuleBlock,
        *,
        binder: SettingsBinder,
    ) -> BoundModuleSettings:
        """Bind parsed module settings through this module declaration."""
        bound = cls._bind_declared_settings(module, binder=binder)
        return cls._finalize_bound_settings(
            module,
            binder=binder,
            bound=cls.postprocess_bound_settings(module, bound),
        )

    @classmethod
    def postprocess_bound_settings(
        cls, module: ModuleBlock, bound: BoundModuleSettings
    ) -> BoundModuleSettings:
        """Apply module-local binding semantics after declared settings bind."""
        del module
        return bound

    @classmethod
    def ignored_settings_for(
        cls, module: ModuleBlock
    ) -> tuple[str | SettingNameFamily, ...]:
        """Return settings consumed outside direct runtime kwargs."""
        del module
        return cls.ignored_settings

    @classmethod
    def setting_value(
        cls,
        module: ModuleBlock,
        setting_name: str | SettingNameFamily,
        *,
        include_blank: bool = False,
    ) -> str | None:
        """Return a module setting value through the module declaration boundary."""
        if not include_blank:
            values = setting_values(module, setting_name)
            return values[-1] if values else None
        for setting in module.iter_settings():
            if setting_name_matches(setting.name, setting_name):
                return setting.value.strip()
        for candidate_name, value in module.settings.items():
            if setting_name_matches(candidate_name, setting_name):
                return value.strip()
        return None
