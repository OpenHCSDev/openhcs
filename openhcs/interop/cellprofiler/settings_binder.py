"""Convert CellProfiler .cppipe settings to absorbed-function kwargs."""

from __future__ import annotations

import inspect
import logging
import re
from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass
from enum import Enum
from pathlib import Path
from typing import Generic, TypeVar

from arraypipe.artifacts.plans import (
    ArtifactInputPlan,
    ArtifactOutputPlan,
    ArtifactPlan,
)
from arraypipe.artifacts.sidecars import ArtifactSidecarRole
from arraypipe.artifacts.specs import ArtifactSpec, ArtifactSpecCollection
from arraypipe.array_callable.function_pattern_syntax import FunctionInvocationKey
from arraypipe.array_callable.invocation_artifacts import ArtifactDeclarationStepContext
from arraypipe.dataset_sources.source_location_schemes import resolve_source_file
from arraypipe.util.process_environment import BOOL_FALSE_STRINGS, BOOL_TRUE_STRINGS

from arraypipe.artifacts.relations import ArtifactSidecarSourceRelation
from arraypipe.artifacts.kinds import ArtifactType
from openhcs.core.boundary_coercion import coerce_sequence, coerce_sequence_or_empty
from openhcs.interop.cellprofiler.cellprofiler_literals import (
    CellProfilerLiteralEnumMixin,
    cellprofiler_setting_literal,
)
from openhcs.interop.cellprofiler.parser_models import ModuleBlock, ModuleSetting
from openhcs.interop.cellprofiler.setting_names import (
    SettingNameFamily,
    normalized_symbol_name,
    optional_setting_value,
    setting_names,
    setting_values,
)
from openhcs.interop.cellprofiler_setting_normalization import (
    normalize_cellprofiler_setting_name,
)


logger = logging.getLogger(__name__)

_EnumT = TypeVar("_EnumT", bound=Enum)
_NEGATED_ENUM_LITERALS = frozenset(("none", "no", "false", "disabled", "disable"))
_ENUM_DOMAIN_SUFFIXES = (
    "method",
    "choice",
    "option",
    "mode",
    "type",
    "style",
)

CellProfilerSettingValue = (
    bool | int | float | str | Path | tuple[int | float, ...] | list[str] | Enum
)
SettingParser = Callable[[str], CellProfilerSettingValue]


def coerce_cellprofiler_enum(
    enum_type: type[_EnumT],
    value: object,
) -> _EnumT:
    """Coerce a CellProfiler literal into a nominal enum member."""
    if isinstance(value, enum_type):
        return value
    enum_value = value.value if isinstance(value, Enum) else value
    normalized_value = _normalized_enum_literal(str(enum_value))
    for member in enum_type:
        if normalized_value in _member_literals(enum_type, member):
            return member
    prefix_matches = [
        member
        for member in enum_type
        if any(
            normalized_value.startswith(candidate)
            or candidate.startswith(normalized_value)
            for candidate in _member_literals(enum_type, member)
        )
    ]
    if len(prefix_matches) == 1:
        return prefix_matches[0]
    raise ValueError(f"{enum_type.__name__} cannot be coerced from {value!r}.")


@dataclass(frozen=True, slots=True)
class CellProfilerEnumSettingParser(Generic[_EnumT]):
    """Parser declaration carrying the exact enum type it produces."""

    enum_type: type[_EnumT]

    def __post_init__(self) -> None:
        if not isinstance(self.enum_type, type) or not issubclass(self.enum_type, Enum):
            raise TypeError(
                "CellProfilerEnumSettingParser.enum_type must be an Enum class."
            )

    def __call__(self, value: str) -> _EnumT:
        return coerce_cellprofiler_enum(self.enum_type, value)

    def values(self, value: object, field_name: str) -> tuple[_EnumT, ...]:
        """Decode a sequence with the same literals and enum identity as one value."""
        return tuple(
            coerce_cellprofiler_enum(self.enum_type, item)
            for item in coerce_sequence(value, field_name)
        )


def cellprofiler_enum_setting_parser(
    enum_type: type[_EnumT],
) -> CellProfilerEnumSettingParser[_EnumT]:
    """Return a parser declaration for one exact CellProfiler setting enum."""

    return CellProfilerEnumSettingParser(enum_type)


def parse_cellprofiler_bool(value: str) -> bool:
    """Parse a CellProfiler boolean literal."""
    normalized = value.strip().lower()
    if normalized in SettingsBinder.BOOL_TRUE:
        return True
    if normalized in SettingsBinder.BOOL_FALSE:
        return False
    raise ValueError(f"CellProfiler boolean setting must be Yes/No, got {value!r}.")


def parse_cellprofiler_float(value: str) -> float:
    """Parse a numeric CellProfiler setting as float."""
    return float(value)


def parse_cellprofiler_int(value: str) -> int:
    """Parse a numeric CellProfiler setting as int, accepting decimal spelling."""
    return int(float(value))


def _member_literals(enum_type: type[Enum], member: Enum) -> frozenset[str]:
    literals = [member.name]
    if isinstance(member.value, str):
        literals.append(member.value)
    elif isinstance(member.value, tuple):
        literals.extend(literal for literal in member.value if isinstance(literal, str))
    literals.extend(
        literal
        for literal in CellProfilerLiteralEnumMixin.literals_for(member)
        if isinstance(literal, str)
    )
    normalized_literals = {_normalized_enum_literal(literal) for literal in literals}
    if normalized_literals & _NEGATED_ENUM_LITERALS:
        domain = _enum_domain_literal(enum_type)
        normalized_literals.add(f"no_{domain}")
    return frozenset(normalized_literals)


def _enum_domain_literal(enum_type: type[Enum]) -> str:
    literal = _normalized_enum_literal(enum_type.__name__)
    for suffix in _ENUM_DOMAIN_SUFFIXES:
        suffix_literal = f"_{suffix}"
        if literal.endswith(suffix_literal):
            return literal.removesuffix(suffix_literal)
    return literal


def _normalized_enum_literal(value: str) -> str:
    words = re.sub(r"(?<=[a-z0-9])(?=[A-Z])", "_", value.strip())
    return re.sub(r"[^a-z0-9]+", "_", words.lower()).strip("_")


@dataclass(frozen=True, slots=True)
class BoundParameter:
    """A parameter with its bound value."""

    name: str
    value: CellProfilerSettingValue
    original_key: str
    original_value: str


@dataclass(frozen=True, kw_only=True)
class RepeatedRuntimeParameterBindingFields:
    """Shared repetition and runtime parameter target fields for setting bindings."""

    __slots__ = ()

    repeated: bool = False
    runtime_parameter_name: str | None = None


@dataclass(frozen=True, slots=True)
class SettingToKeywordBinding(RepeatedRuntimeParameterBindingFields):
    """Declarative mapping from one parsed setting to one function kwarg."""

    setting_name: str | SettingNameFamily
    parameter_name: str | None = None
    parse: SettingParser | None = None
    artifact_plan_type: type[ArtifactPlan] | None = None
    artifact_type: type[ArtifactType] | None = None
    sidecar_role: type[ArtifactSidecarRole] | None = None

    def __post_init__(self) -> None:
        artifact_fields = (self.artifact_plan_type, self.artifact_type)
        if (artifact_fields[0] is None) != (artifact_fields[1] is None):
            raise ValueError(
                "SettingToKeywordBinding artifact plan and payload types must be "
                "declared together."
            )
        plan_type = (
            ArtifactPlan
            if self.artifact_plan_type is None
            else ArtifactPlan.require_setting_binding_plan_type(self.artifact_plan_type)
        )
        if self.artifact_type is not None:
            object.__setattr__(
                self,
                "artifact_type",
                ArtifactType.coerce(self.artifact_type),
            )
        if self.runtime_parameter_name is not None:
            plan_type.validate_setting_runtime_parameter_name(
                self.runtime_parameter_name
            )
        if self.sidecar_role is not None:
            if not (
                isinstance(self.sidecar_role, type)
                and issubclass(self.sidecar_role, ArtifactSidecarRole)
            ):
                raise TypeError(
                    "SettingToKeywordBinding.sidecar_role must be an "
                    f"ArtifactSidecarRole class, got {self.sidecar_role!r}."
                )
            plan_type.validate_setting_sidecar_role()

    @classmethod
    def input(
        cls,
        setting_name: str | SettingNameFamily,
        artifact_type: type[ArtifactType],
        *,
        runtime_parameter_name: str | None = None,
        parse: SettingParser | None = None,
        repeated: bool = False,
        sidecar_role: type[ArtifactSidecarRole] | None = None,
    ) -> SettingToKeywordBinding:
        """Declare one setting-backed artifact input."""

        return cls(
            setting_name=setting_name,
            parse=parse,
            repeated=repeated,
            artifact_plan_type=ArtifactInputPlan,
            artifact_type=artifact_type,
            runtime_parameter_name=runtime_parameter_name,
            sidecar_role=sidecar_role,
        )

    @classmethod
    def output(
        cls,
        setting_name: str | SettingNameFamily,
        artifact_type: type[ArtifactType],
        parameter_name: str | None = None,
        parse: SettingParser | None = None,
        repeated: bool = False,
    ) -> SettingToKeywordBinding:
        """Declare one setting-backed artifact output."""

        return cls(
            setting_name=setting_name,
            parameter_name=parameter_name,
            parse=parse,
            repeated=repeated,
            artifact_plan_type=ArtifactOutputPlan,
            artifact_type=artifact_type,
        )

    def artifact_input_domain_key(
        self,
    ) -> tuple[type[ArtifactType], type[ArtifactSidecarRole] | None]:
        """Return the exact artifact domain used to reconstruct this input."""

        if self.require_artifact_plan_type() is not ArtifactInputPlan:
            raise TypeError(
                f"Setting binding {self.setting_name!r} is not an artifact input."
            )
        return (self.require_artifact_type(), self.sidecar_role)

    def preserves_artifact_input_occurrence_partitions(self) -> bool:
        """Return whether each reconstructed input occurrence stays scalar."""

        if self.require_artifact_plan_type() is not ArtifactInputPlan:
            raise TypeError(
                f"Setting binding {self.setting_name!r} is not an artifact input."
            )
        return self.runtime_parameter_name is not None

    def as_artifact_binding_tuple(self) -> tuple[SettingToKeywordBinding, ...]:
        """Return ``(self,)`` when this binding owns an artifact contract term."""
        return () if self.artifact_type is None else (self,)

    def non_artifact_parameter_names(self) -> tuple[str, ...]:
        """Return ``(parameter_name,)`` when this binding is a pure setting."""
        return (self.require_parameter_name(),) if self.artifact_type is None else ()

    @classmethod
    def compile_time_parameter_names(
        cls,
        bindings: Sequence[SettingToKeywordBinding],
        signature_parameters: Mapping[str, object],
    ) -> tuple[str, ...]:
        """Return parameter names that are artifact-bound or absent from ``signature_parameters``."""
        return tuple(
            parameter_name
            for binding in bindings
            for parameter_name in (binding.require_parameter_name(),)
            if binding.artifact_type is not None
            or parameter_name not in signature_parameters
        )

    def resolve_invocation_records(
        self,
        *,
        explicit_kwargs: Mapping[str, object],
        signature_parameters: Mapping[str, inspect.Parameter],
        module_name: str,
    ) -> tuple[tuple[ModuleSetting, ...], str | None]:
        """Resolve setting records and any consumed identity kwarg name for one invocation."""
        parameter_name = self.require_parameter_name()
        parameter = (
            None
            if self.artifact_type is not None
            else signature_parameters.get(parameter_name)
        )
        if parameter is None:
            if parameter_name not in explicit_kwargs:
                return (), None
            return self.records_from_kwargs(explicit_kwargs), parameter_name
        if parameter_name in explicit_kwargs:
            value = explicit_kwargs[parameter_name]
        elif parameter.default is not inspect.Parameter.empty:
            value = parameter.default
        else:
            raise ValueError(
                f"CellProfiler module {module_name!r} requires public "
                f"kwarg {parameter_name!r} for setting "
                f"{setting_names(self.setting_name)[0]!r}."
            )
        return self.records_from_kwargs({parameter_name: value}), None

    def require_artifact_plan_type(self) -> type[ArtifactPlan]:
        """Return this binding's exact artifact plan role."""

        if self.artifact_plan_type is None:
            raise TypeError(
                f"Setting binding {self.setting_name!r} does not declare an artifact."
            )
        return self.artifact_plan_type

    def require_artifact_type(self) -> type[ArtifactType]:
        """Return this binding's exact artifact payload type."""

        if self.artifact_type is None:
            raise TypeError(
                f"Setting binding {self.setting_name!r} does not declare an artifact."
            )
        return self.artifact_type

    def require_parameter_name(self) -> str:
        """Return the explicit or setting-derived callable keyword name."""

        if self.parameter_name is not None:
            if not self.parameter_name:
                raise ValueError(
                    "SettingToKeywordBinding.parameter_name cannot be empty."
                )
            return self.parameter_name
        return normalize_cellprofiler_setting_name(setting_names(self.setting_name)[0])

    def require_runtime_parameter_name(self) -> str:
        """Return the exact runtime special-input parameter or fail."""

        if self.runtime_parameter_name is None:
            raise TypeError(
                f"Setting binding {self.setting_name!r} does not inject a runtime "
                "parameter."
            )
        return self.runtime_parameter_name

    def parameter_help_description(self) -> str:
        """Return user help owned by this setting-to-parameter declaration."""

        setting_label = setting_names(self.setting_name)[0]
        repeated_prefix = "Repeated " if self.repeated else ""
        if self.artifact_plan_type is not None:
            return (
                f"{repeated_prefix}{self.artifact_plan_type.plan_role} "
                f"{self.require_artifact_type().description()} "
                f"{self.artifact_plan_type.setting_binding_verb} by the CellProfiler "
                f"setting {setting_label!r}."
            )
        return (
            f"{repeated_prefix}value configured by the CellProfiler setting "
            f"{setting_label!r}."
        )

    def records_from_kwargs(
        self,
        kwargs: Mapping[str, object],
    ) -> tuple[ModuleSetting, ...]:
        """Reconstruct this binding's setting row from one present kwarg."""

        parameter_name = self.require_parameter_name()
        if parameter_name not in kwargs:
            return ()
        value = kwargs[parameter_name]
        values = value if isinstance(value, (tuple, list)) else (value,)
        return tuple(
            ModuleSetting(
                setting_names(self.setting_name)[0],
                cellprofiler_setting_literal(item),
            )
            for item in values
        )

    def bind(
        self,
        module: ModuleBlock,
        kwargs: dict[str, CellProfilerSettingValue],
        binder: SettingsBinder,
    ) -> None:
        parameter_name = self.bound_parameter_name()
        if parameter_name is None:
            return
        value = optional_setting_value(module, self.setting_name)
        if value is None:
            return
        self._bind_present_value(parameter_name, value, kwargs, binder)

    def _bind_present_value(
        self,
        parameter_name: str,
        value: str,
        kwargs: dict[str, CellProfilerSettingValue],
        binder: SettingsBinder,
    ) -> None:
        setting_name = setting_names(self.setting_name)[0]
        kwargs[parameter_name] = (
            binder.parse_value(setting_name, value)
            if self.parse is None
            else self.parse(value)
        )

    def bound_parameter_name(self) -> str | None:
        """Return the runtime keyword owned by this setting declaration."""
        return self.require_parameter_name()

    def for_binding_artifact_inputs_for_binding(self, names, step_context: ArtifactDeclarationStepContext, owner, module: ModuleBlock, invocation_key: FunctionInvocationKey) -> tuple[ArtifactSpec, ...]:
        """Handle binding presence for CellProfilerModule.artifact_inputs_for_binding."""
        if self.sidecar_role is not None:
            resolved_sidecars = []
            for name in names:
                source = step_context.available_artifacts.require_by_name_and_artifact_type(name, self.require_artifact_type())
                matching_sidecars = ArtifactSpecCollection((spec for spec, relation in step_context.available_artifacts.relation_refs(ArtifactSidecarSourceRelation) if spec.sidecar_role is self.sidecar_role if relation.source == source.ref())).unique(conflict_context='artifact sidecar input')
                if len(matching_sidecars) != 1:
                    raise ValueError(f'Module {module.name} requires exactly one {self.sidecar_role.name} sidecar for {source.ref()!r}, got {tuple((spec.ref() for spec in matching_sidecars))!r}.')
                resolved_sidecars.append(owner.bind_artifact_input(self, matching_sidecars[0]))
            return tuple(resolved_sidecars)
        return tuple((owner.require_available_artifact_input(module, binding=self, name=name, invocation_key=invocation_key, step_context=step_context) for name in names))

    def for_binding_available_artifact_input_specs(self, producer_specs, main_flow_specs, step_context: ArtifactDeclarationStepContext, artifact_type) -> tuple[ArtifactSpec, ...]:
        """Handle binding presence for CellProfilerModule._available_artifact_input_specs."""
        if self.sidecar_role is None:
            candidates = producer_specs if self.runtime_parameter_name is not None else main_flow_specs
            return tuple(spec for spec in candidates if not spec.declares_sidecar())
        sidecar_specs = ArtifactSpecCollection((producer.spec for producer in step_context.available_artifact_producers if producer.spec.artifact_type is artifact_type if producer.spec.sidecar_role is self.sidecar_role)).unique(conflict_context='scoped artifact sidecar input')
        return tuple((ArtifactSpec.input(relation.source.name, relation.source.artifact_type) for spec in sidecar_specs for relation in spec.relations if isinstance(relation, ArtifactSidecarSourceRelation)))

    def for_binding_bind_settings(self, value, binder: SettingsBinder):
        """Handle binding presence for MeasureGranularityModule.bind_settings."""
        return binder.parse_value(setting_names(self.setting_name)[0], value) if self.parse is None else self.parse(value)

    def for_binding_bind_threshold_settings(self, setting_name, value, binder: SettingsBinder):
        """Handle binding presence for ThresholdSettingsModule.bind_threshold_settings."""
        return binder.parse_value(setting_name, value) if self.parse is None else self.parse(value)

    def for_binding_topology_parameter_value(self, values):
        """Handle binding presence for FilterObjectsModule.topology_parameter_value."""
        return values[0] if self.parse is None else self.parse(values[0])


@dataclass(frozen=True, slots=True)
class ModuleOnlySettingBinding(SettingToKeywordBinding):
    """Retain an inactive module row without declaring a runtime input or kwarg.

    Reconstruction and setting coverage remain owned by the original binding
    algorithms. A row for an unsupported operation must not manufacture image
    planes merely because it happens to contain an image's name.
    """

    def bound_parameter_name(self) -> None:
        return None


@dataclass(frozen=True, slots=True)
class SourceFileSettingBinding(SettingToKeywordBinding):
    """Setting binding that resolves a file relative to its pipeline source."""

    def _bind_present_value(
        self,
        parameter_name: str,
        value: str,
        kwargs: dict[str, CellProfilerSettingValue],
        binder: SettingsBinder,
    ) -> None:
        kwargs[parameter_name] = binder.resolve_source_file(value)


@dataclass(frozen=True, slots=True)
class MeasurementFeatureSettingBinding(SettingToKeywordBinding):
    """Setting binding that owns a prior-measurement feature reference."""

    def feature_names(self, module: ModuleBlock) -> tuple[str, ...]:
        """Return the ordered measurement features selected by this binding."""

        return tuple(
            normalized
            for value in setting_values(module, self.setting_name)
            if (normalized := normalized_symbol_name(value)) is not None
        )

    def runtime_feature_names(self, kwargs: Mapping[str, object]) -> tuple[str, ...]:
        """Read this binding's runtime feature sequence at its decoding boundary."""
        parameter_name = self.require_parameter_name()
        return tuple(
            str(value)
            for value in coerce_sequence_or_empty(kwargs.get(parameter_name), parameter_name)
        )

    def _bind_present_value(
        self,
        parameter_name: str,
        value: str,
        kwargs: dict[str, CellProfilerSettingValue],
        binder: SettingsBinder,
    ) -> None:
        """Bind only a genuine measurement feature, not CP blank sentinels."""

        del binder
        normalized = normalized_symbol_name(value)
        if normalized is not None:
            kwargs[parameter_name] = normalized


class SettingsBinder:
    """Bind parsed .cppipe setting strings to typed Python kwargs."""

    BOOL_TRUE = BOOL_TRUE_STRINGS
    BOOL_FALSE = BOOL_FALSE_STRINGS
    GENERIC_BOOL_TRUE = BOOL_TRUE_STRINGS - {"1"}
    GENERIC_BOOL_FALSE = BOOL_FALSE_STRINGS - {"0"}

    def __init__(
        self,
        enum_mappings: Mapping[str, type[Enum]] | None = None,
        *,
        source_root: str | Path | None = None,
    ) -> None:
        self.enum_mappings = dict(enum_mappings or {})
        self.source_root = None if source_root is None else Path(source_root)

    def resolve_source_file(self, location: str) -> Path:
        """Resolve one declared file through the generic source-path authority."""

        if self.source_root is None:
            raise ValueError(
                "CellProfiler external resource resolution requires a source root."
            )
        return resolve_source_file(location, self.source_root)

    def bind_declared(
        self,
        module: ModuleBlock,
        bindings: tuple[SettingToKeywordBinding, ...],
    ) -> dict[str, CellProfilerSettingValue]:
        """Bind an explicit setting-to-kwarg declaration for ``module``."""
        if not isinstance(module, ModuleBlock):
            raise TypeError(
                f"SettingsBinder requires a ModuleBlock, got {type(module).__name__}."
            )
        kwargs: dict[str, CellProfilerSettingValue] = {}
        for binding in bindings:
            binding.bind(module, kwargs, self)
        return kwargs

    def bind_with_details(self, module: ModuleBlock) -> list[BoundParameter]:
        """Bind parser-owned settings and preserve source-row provenance."""
        if not isinstance(module, ModuleBlock):
            raise TypeError(
                f"SettingsBinder requires a ModuleBlock, got {type(module).__name__}."
            )
        return [
            BoundParameter(
                name=normalize_cellprofiler_setting_name(key),
                value=self.parse_value(key, value),
                original_key=key,
                original_value=value,
            )
            for key, value in module.settings.items()
        ]

    def parse_value(self, key: str, value: str) -> CellProfilerSettingValue:
        """Parse one CellProfiler setting value into a Python value."""
        value = value.strip()

        if value.lower() in self.GENERIC_BOOL_TRUE:
            return True
        if value.lower() in self.GENERIC_BOOL_FALSE:
            return False

        normalized_key = normalize_cellprofiler_setting_name(key)
        if normalized_key in self.enum_mappings:
            enum_type = self.enum_mappings[normalized_key]
            try:
                return enum_type[value.upper().replace(" ", "_")]
            except KeyError:
                logger.warning(f"Unknown enum value '{value}' for {normalized_key}")
                return value

        if "," in value:
            return _parse_cellprofiler_csv_value(value)

        try:
            if "." in value:
                return float(value)
            return int(value)
        except ValueError:
            return value


def _parse_cellprofiler_csv_value(value: str) -> tuple[int | float, ...] | list[str]:
    parts = [part.strip() for part in value.split(",")]
    try:
        return tuple(float(part) if "." in part else int(part) for part in parts)
    except ValueError:
        return parts
