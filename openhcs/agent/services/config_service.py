"""Config reflection and draft storage for OpenHCS agent integrations."""

from __future__ import annotations

from dataclasses import is_dataclass
from itertools import count

from arraypipe.agent.dto.common import SCHEMA_VERSION, RenderedSource
from arraypipe.agent.dto.config import (
    ConfigFieldSchema,
    ConfigPatch,
    ConfigRef,
    ConfigSchema,
    ConfigSchemaRequest,
    ConfigTypeSchema,
    ConfigValidationResult,
)
from arraypipe.agent.exceptions import AgentFacingErrorMixin
from arraypipe.config.config_document import ConfigDocumentCodec

from openhcs.agent.services.config_declarations import (
    AgentConfig,
    agent_config_class_from_request,
    agent_config_declaration_from_request,
)
from openhcs.agent.services.config_patch_coercion import (
    _validate_config_patch_authoring_shape,
    coerce_dataclass_patch_values,
)
from openhcs.agent.services.config_schema_inspection import _field_schema
from formbridge.services.parameter_help_service import class_docstring_text

from formbridge.contracts import AgentError
from openhcs.agent.services.config_schema_types import (
    _config_registry_schemas,
    _type_repr,
)


class ConfigService:
    """Reflect and create OpenHCS config objects without PyQt dependencies."""

    def __init__(self) -> None:
        self._configs: dict[str, AgentConfig] = {}
        self._counter = count(1)

    def describe_schema(
        self,
        config_type: str,
        path_prefix: str | None = None,
    ) -> ConfigSchema:
        declaration = agent_config_declaration_from_request(config_type)
        normalized_prefix = (
            None
            if path_prefix is None
            else _normalized_schema_path_prefix(path_prefix)
        )
        reflected_fields = declaration.reflected_fields()
        selected_fields = (
            _root_schema_fields(reflected_fields)
            if normalized_prefix is None
            else _selected_schema_fields(reflected_fields, normalized_prefix)
        )
        return ConfigSchema(
            schema_version=SCHEMA_VERSION,
            config_type=declaration.display_name(),
            fields=selected_fields,
            path_prefix=normalized_prefix,
            authoring_path=declaration.authoring_path,
            registries=tuple(_config_registry_schemas(selected_fields)),
            types=_selected_config_type_schemas(
                declaration.reflected_types(),
                selected_fields,
            ),
        )

    def describe_schema_request(self, request: ConfigSchemaRequest) -> ConfigSchema:
        return self.describe_schema(request.config_type, request.path_prefix)

    def create(
        self,
        config_type: str,
        patch: ConfigPatch,
    ) -> ConfigRef:
        cls = self._config_class(config_type)
        return self._store_instance(cls, cls(**_patch_values(cls, patch)))

    def create_default(self, config_type: str) -> ConfigRef:
        cls = self._config_class(config_type)
        return self._store_instance(cls, cls())

    def _store_instance(
        self,
        cls: type[AgentConfig],
        instance: AgentConfig,
    ) -> ConfigRef:
        config_id = f"config-{next(self._counter)}"
        self._configs[config_id] = instance
        return ConfigRef(
            config_id=config_id,
            config_type=cls.__name__,
            uri=f"openhcs://configs/{config_id}",
        )

    def validate_patch(
        self,
        config_type: str,
        patch: ConfigPatch,
    ) -> ConfigValidationResult:
        try:
            config_ref = self.create(config_type, patch)
        except AgentFacingErrorMixin as exc:
            return ConfigValidationResult(
                schema_version=SCHEMA_VERSION,
                valid=False,
                errors=(exc.to_agent_error(),),
            )
        except (LookupError, OSError, RuntimeError, TypeError, ValueError) as exc:
            return ConfigValidationResult(
                schema_version=SCHEMA_VERSION,
                valid=False,
                errors=(AgentError.from_exception("config_patch_invalid", exc),),
            )
        return ConfigValidationResult(
            schema_version=SCHEMA_VERSION,
            valid=True,
            config_ref=config_ref,
        )

    def resolve_ref(self, config_ref: ConfigRef | str) -> AgentConfig:
        config_id = (
            config_ref.config_id if isinstance(config_ref, ConfigRef) else config_ref
        )
        try:
            return self._configs[config_id]
        except KeyError as exc:
            raise KeyError(f"Unknown OpenHCS config_id: {config_id}") from exc

    def render_source(
        self,
        config_ref: ConfigRef | str,
        *,
        clean: bool = True,
    ) -> RenderedSource:
        instance = self.resolve_ref(config_ref)
        return RenderedSource(
            schema_version=SCHEMA_VERSION,
            title=f"{type(instance).__name__} source",
            source=ConfigDocumentCodec.render(
                instance,
                expected_config_type=type(instance),
                clean_mode=clean,
            ),
        )

    def _config_class(self, config_type: str) -> type[AgentConfig]:
        return agent_config_class_from_request(config_type)


def _patch_values(
    cls: type[AgentConfig],
    patch: ConfigPatch,
) -> dict[str, object]:
    if not is_dataclass(cls):
        return dict(patch.values)
    authoring_path = f"{ConfigPatch.__name__}.{ConfigPatch.values.__name__}"
    _validate_config_patch_authoring_shape(
        patch.values,
        schema_fields=_field_schema(cls),
        config_type=cls.__name__,
        authoring_path=authoring_path,
    )
    return coerce_dataclass_patch_values(cls, patch.values)


def _normalized_schema_path_prefix(path_prefix: str) -> str | None:
    return path_prefix.strip().strip(".") or None


def _root_schema_fields(
    reflected_fields: tuple[ConfigFieldSchema, ...],
) -> tuple[ConfigFieldSchema, ...]:
    return tuple(
        field
        for field in reflected_fields
        if "." not in field.path and "[]" not in field.path
    )


def _selected_schema_fields(
    reflected_fields: tuple[ConfigFieldSchema, ...],
    path_prefix: str,
) -> tuple[ConfigFieldSchema, ...]:
    selected = tuple(
        field
        for field in reflected_fields
        if field.path == path_prefix
        or field.path.startswith(f"{path_prefix}.")
        or field.path.startswith(f"{path_prefix}[]")
    )
    if not selected:
        raise ValueError(f"Unknown config schema path_prefix: {path_prefix!r}")
    return selected


def _selected_config_type_schemas(
    schema_types: tuple[type, ...],
    selected_fields: tuple[ConfigFieldSchema, ...],
) -> tuple[ConfigTypeSchema, ...]:
    selected_type_names = {
        type_name
        for field in selected_fields
        for type_name in (field.declaring_type, field.value_type_repr)
        if type_name is not None
    }
    return tuple(
        ConfigTypeSchema(
            type_repr=_type_repr(schema_type),
            description=class_docstring_text(schema_type),
            base_types=tuple(
                _type_repr(base_type)
                for base_type in schema_type.__bases__
                if base_type is not object
            ),
        )
        for schema_type in schema_types
        if _type_repr(schema_type) in selected_type_names
    )
