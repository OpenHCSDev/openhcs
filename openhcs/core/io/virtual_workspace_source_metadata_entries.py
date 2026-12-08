"""Metadata entries and execution-scope mapping for virtual workspaces."""

from __future__ import annotations

from collections.abc import Mapping, Sequence
from dataclasses import dataclass
from types import MappingProxyType

from openhcs.core.axes.axis_declarations import AxisFamily
from openhcs.core.axes.component_group_scope import RuntimeExecutionAxisScope
from openhcs.core.io.virtual_workspace_metadata_schema import (
    FIELDS,
    JsonValue,
    OpenHCSSubdirectoryPayload,
)
from openhcs.core.source.source_metadata import SourceMetadataMapping
from openhcs.core.source.source_metadata_records import DurableSourceMetadata


@dataclass(frozen=True)
class _ExecutionScopeMapping:
    fixed_component_values: Sequence[object] = ()
    component: str | None = None
    value: str | None = None

    @classmethod
    def from_mapping(cls, value: Mapping[str, JsonValue]) -> _ExecutionScopeMapping:
        return cls(
            fixed_component_values=value.get("fixed_component_values", ()),
            component=value.get("component"),
            value=value.get("value"),
        )

    def to_runtime_scope(self, axis_id: str) -> RuntimeExecutionAxisScope:
        fixed_components = tuple(self.parsed_fixed_components())
        if self.component is None and self.value is None:
            return RuntimeExecutionAxisScope.unscoped(
                axis_id,
                fixed_component_values=fixed_components,
            )
        if self.component is None or self.value is None:
            raise ValueError(
                "RuntimeExecutionAxisScope component and value must be declared "
                "together."
            )
        return RuntimeExecutionAxisScope.from_raw(
            axis_id,
            component=AxisFamily.active().named(str(self.component)),
            value=str(self.value),
            fixed_component_values=fixed_components,
        )

    def parsed_fixed_components(self) -> list[tuple[str, str]]:
        fixed_value = self.fixed_component_values
        if not isinstance(fixed_value, Sequence) or isinstance(
            fixed_value, (str, bytes)
        ):
            raise RuntimeError(
                "virtual_workspace source_projection execution_scope fixed "
                "components must be a sequence."
            )
        fixed_components: list[tuple[str, str]] = []
        for item in fixed_value:
            if (
                not isinstance(item, Sequence)
                or isinstance(item, (str, bytes))
                or len(item) != 2
            ):
                raise RuntimeError(
                    "virtual_workspace source_projection execution_scope fixed "
                    "components must be two-item sequences."
                )
            fixed_components.append(
                (AxisFamily.active().named(str(item[0])), str(item[1]))
            )
        return fixed_components


@dataclass(frozen=True)
class VirtualWorkspaceSourceMetadataEntries:
    """Validated source metadata entries for one virtual-workspace subdirectory."""

    entries: Mapping[str, SourceMetadataMapping]

    @classmethod
    def from_subdirectory(
        cls,
        subdirectory: OpenHCSSubdirectoryPayload,
    ) -> VirtualWorkspaceSourceMetadataEntries:
        source_metadata = subdirectory.get(FIELDS.SOURCE_METADATA)
        if source_metadata is None:
            return cls(MappingProxyType({}))
        if not isinstance(source_metadata, Mapping):
            raise RuntimeError(
                "virtual_workspace source metadata must be a path-keyed mapping."
            )
        return cls(
            MappingProxyType(
                {
                    str(virtual_path): cls.normalize_metadata_fields(metadata_fields)
                    for virtual_path, metadata_fields in source_metadata.items()
                }
            )
        )

    @staticmethod
    def normalize_metadata_fields(metadata_fields: JsonValue) -> SourceMetadataMapping:
        if not isinstance(metadata_fields, Mapping):
            raise RuntimeError(
                "virtual_workspace source metadata values must be mappings."
            )
        return DurableSourceMetadata.from_mapping(metadata_fields)

    def metadata_for(self, virtual_path: str) -> SourceMetadataMapping:
        metadata = self.entries.get(virtual_path)
        if metadata is None:
            return MappingProxyType({})
        return metadata
