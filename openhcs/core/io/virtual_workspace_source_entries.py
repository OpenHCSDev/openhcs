from __future__ import annotations

from collections.abc import Iterable, Mapping, Sequence
from dataclasses import dataclass
from pathlib import Path
from types import MappingProxyType
from typing import Any

from polystore.virtual_workspace import SourcePixelRef
from python_introspect import registered_class_from_key

from openhcs.core.axes.axis_declarations import AxisFamily
from openhcs.core.axes.component_group_scope import RuntimeExecutionAxisScope
from openhcs.core.io.virtual_workspace_metadata_schema import (
    FIELDS,
    JsonValue,
    MetadataWriteError,
    OpenHCSSubdirectoryPayload,
)
from openhcs.core.payload.runtime_image_values import ImagePayloadMetadata
from openhcs.core.source.open_hcs_plane_address import OpenHCSPlaneAddress
from openhcs.core.source.source_bindings import SourceProjectionRole
from openhcs.core.source.source_metadata import (
    DurableSourceMetadata,
    SourceMetadataMapping,
)
from openhcs.core.source.source_projection import (
    SourcePlaneProjection,
    SourceProjection,
    SourceProjectionMetadataSerializer,
    SourceProjectionSet,
)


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
class VirtualWorkspaceSourceProjectionEntries:
    """Validated nominal source projections keyed by canonical virtual path."""

    entries: Mapping[str, SourceProjection]

    @property
    def is_empty(self) -> bool:
        """Whether this admitted update contains any source projections."""
        return not self.entries

    @property
    def projection_paths(self) -> tuple[tuple[SourceProjection, str], ...]:
        """Expose serialization order directly from the admitted path owner."""
        return tuple((projection, path) for path, projection in self.entries.items())

    @classmethod
    def combine(
        cls, observations: Iterable[VirtualWorkspaceSourceProjectionEntries]
    ) -> VirtualWorkspaceSourceProjectionEntries:
        """Combine exact producer paths in execution order, retaining typed facts."""
        entries = {}
        for observation in observations:
            entries.update(observation.entries)
        if not entries:
            return cls(MappingProxyType({}))
        return cls.from_projection_paths(
            tuple((projection, path) for path, projection in entries.items())
        )

    @classmethod
    def from_projection_paths(
        cls,
        projection_paths: Sequence[tuple[SourceProjection, str]],
    ) -> VirtualWorkspaceSourceProjectionEntries:
        """Admit a producer's typed updates in persisted path order."""
        SourceProjectionSet(
            tuple(projection for projection, _path in projection_paths)
        )
        return cls(
            MappingProxyType(
                {path: projection for projection, path in projection_paths}
            )
        )

    @staticmethod
    def _records_by_path(
        subdirectory: OpenHCSSubdirectoryPayload,
    ) -> dict[str, JsonValue]:
        for key in (FIELDS.WORKSPACE_MAPPING, FIELDS.SOURCE_METADATA):
            if not isinstance(subdirectory.get(key, {}), Mapping):
                raise TypeError(f"virtual_workspace {key} must be a mapping.")
        # Transactions have always replaced duplicate paths before admitting
        # records. In particular, a new producer can repair an invalid old record.
        return {
            record["virtual_path"]: record
            for record in subdirectory.get(FIELDS.SOURCE_PROJECTION, [])
        }

    def merged_with_subdirectory(
        self,
        subdirectory: OpenHCSSubdirectoryPayload,
    ) -> VirtualWorkspaceSourceProjectionEntries:
        """Admit current durable records, retaining the actual typed replacements."""
        records = self._records_by_path(subdirectory)
        return self._accept_retained_records(records)

    def _accept_retained_records(
        self,
        records: Mapping[str, JsonValue],
    ) -> VirtualWorkspaceSourceProjectionEntries:
        entries: dict[str, SourceProjection] = {}
        for path, record in records.items():
            virtual_path, projection = (
                (path, self.entries[path])
                if path in self.entries else self._projection_record(record)
            )
            if virtual_path in entries:
                raise RuntimeError(
                    "virtual_workspace source_projection contains duplicate path "
                    f"{virtual_path!r}."
                )
            entries[virtual_path] = projection
        for path, projection in self.entries.items():
            if path not in records:
                if path in entries:
                    raise RuntimeError(
                        "virtual_workspace source_projection contains duplicate path "
                        f"{path!r}."
                    )
                entries[path] = projection
        return type(self)(MappingProxyType(entries))

    def merge_into_subdirectory(
        self,
        subdirectory: dict[str, Any],
    ) -> VirtualWorkspaceSourceProjectionEntries:
        """Merge producer fields without normalizing opaque retained wire fields."""
        records = self._records_by_path(subdirectory)
        admitted = self._accept_retained_records(records)
        fields = SourceProjectionMetadataSerializer.projection_fields(
            self.projection_paths
        )
        for key in (FIELDS.WORKSPACE_MAPPING, FIELDS.SOURCE_METADATA):
            subdirectory[key] = {**subdirectory.get(key, {}), **fields[key]}
        records.update(
            (record["virtual_path"], record)
            for record in fields[FIELDS.SOURCE_PROJECTION]
        )
        subdirectory[FIELDS.SOURCE_PROJECTION] = list(records.values())
        return admitted

    def publish_into_subdirectory(
        self,
        subdirectory: dict[str, Any],
        *,
        saved_image_paths: Sequence[str],
        reconcile_directory: str | None = None,
        accepted_entries: VirtualWorkspaceSourceProjectionEntries | None = None,
    ) -> VirtualWorkspaceSourceProjectionEntries:
        """Publish current path views while retaining admitted durable records.

        Step snapshots cannot prune another axis's publication. Only completed
        directory reconciliation requires complete inventory and removes deleted
        paths. Retained records keep their original wire annotations; the two
        workspace maps are independently derived normalized views.
        """
        records = self._records_by_path(subdirectory)
        admitted = (
            self._accept_retained_records(records)
            if accepted_entries is None else accepted_entries
        )
        saved_set = frozenset(saved_image_paths)
        missing = saved_set.difference(admitted.entries)
        if missing and reconcile_directory is not None:
            raise MetadataWriteError(
                f"Saved images lack typed produced addresses: {sorted(missing)!r}."
            )
        retained = type(self)(
            MappingProxyType(
                {
                    path: projection
                    for path, projection in admitted.entries.items()
                    if reconcile_directory is None
                    or path in saved_set
                    or Path(path).parent != Path(reconcile_directory)
                }
            )
        )
        workspace_fields = SourceProjectionMetadataSerializer.workspace_fields(
            retained.projection_paths
        )
        retained_records = {}
        for path, record in records.items():
            if path in self.entries:
                continue  # Replacements can repair an invalid durable record.
            normalized_path = self._required_text(record, "virtual_path")
            if normalized_path in retained.entries:
                retained_records[normalized_path] = (
                    record if path == normalized_path
                    else {**record, "virtual_path": normalized_path}
                )
        retained_records.update(
            (record["virtual_path"], record)
            for record in SourceProjectionMetadataSerializer.projection_records(
                tuple(
                    (projection, path)
                    for path, projection in self.entries.items()
                    if path in retained.entries
                )
            )
        )
        subdirectory.update(workspace_fields)
        subdirectory[FIELDS.SOURCE_PROJECTION] = [
            retained_records[path] for path in retained.entries
        ]
        return retained

    @classmethod
    def from_subdirectory(
        cls,
        subdirectory: OpenHCSSubdirectoryPayload,
    ) -> VirtualWorkspaceSourceProjectionEntries:
        records = subdirectory.get("source_projection")
        if records is None:
            return cls(MappingProxyType({}))
        if not isinstance(records, Sequence) or isinstance(records, str):
            raise RuntimeError("virtual_workspace source_projection must be a list.")
        entries: dict[str, SourceProjection] = {}
        for record in records:
            virtual_path, projection = cls._projection_record(record)
            if virtual_path in entries:
                raise RuntimeError(
                    "virtual_workspace source_projection contains duplicate path "
                    f"{virtual_path!r}."
                )
            entries[virtual_path] = projection
        return cls(MappingProxyType(entries))

    @classmethod
    def _projection_record(
        cls,
        record: JsonValue,
    ) -> tuple[str, SourceProjection]:
        if not isinstance(record, Mapping):
            raise RuntimeError(
                "virtual_workspace source_projection records must be mappings."
            )
        virtual_path = cls._required_text(record, "virtual_path")
        try:
            projection_role = registered_class_from_key(
                SourceProjectionRole, cls._required_text(record, "projection_role")
            )
        except ValueError as exc:
            raise RuntimeError(
                "virtual_workspace source_projection has an unknown projection_role."
            ) from exc
        ref_value = record.get("ref")
        ref = SourcePixelRef.from_workspace_mapping(ref_value)
        source_metadata = cls._optional_metadata(record, "source_metadata")
        component_labels = cls._optional_component_labels(record)
        image_metadata_value = record.get(SourcePlaneProjection.image_metadata_wire_field())
        if image_metadata_value is not None and not isinstance(image_metadata_value, Mapping):
            raise TypeError("Persisted image metadata must be a mapping.")
        image_metadata = (
            None if image_metadata_value is None else
            ImagePayloadMetadata.from_mapping(image_metadata_value)
        )
        projection = SourceProjection.for_role(projection_role).from_workspace_record(
            record=record,
            ref=ref,
            source_metadata=source_metadata,
            component_labels=component_labels,
            image_metadata=image_metadata,
            decoder=cls,
        )
        return virtual_path, projection

    @classmethod
    def _optional_address(
        cls,
        record: Mapping[str, JsonValue],
    ) -> OpenHCSPlaneAddress | None:
        address_value = record.get("address")
        if address_value is None:
            return None
        if isinstance(address_value, Mapping):
            return OpenHCSPlaneAddress(
                (axis, cls._required_text(address_value, axis.name))
                for axis in AxisFamily.active().axes
            )
        raise RuntimeError(
            "virtual_workspace source_projection address must be a mapping or null."
        )

    @classmethod
    def _required_address(
        cls,
        record: Mapping[str, JsonValue],
    ) -> OpenHCSPlaneAddress:
        address = cls._optional_address(record)
        if address is None:
            raise RuntimeError(
                "Primary source projections require a complete plane address."
            )
        return address

    @classmethod
    def _optional_execution_scope(
        cls,
        record: Mapping[str, JsonValue],
    ) -> RuntimeExecutionAxisScope | None:
        value = record.get("execution_scope")
        if value is None:
            return None
        if not isinstance(value, Mapping):
            raise RuntimeError(
                "virtual_workspace source_projection execution_scope must be a "
                "mapping."
            )
        return _ExecutionScopeMapping.from_mapping(value).to_runtime_scope(
            cls._required_text(value, "axis_id")
        )

    @staticmethod
    def _required_text(record: Mapping[str, JsonValue], field: str) -> str:
        value = record.get(field)
        if not isinstance(value, (str, int)) or isinstance(value, bool):
            raise RuntimeError(
                f"virtual_workspace source_projection field {field!r} must be text."
            )
        text = str(value).strip()
        if not text:
            raise RuntimeError(
                f"virtual_workspace source_projection field {field!r} cannot be empty."
            )
        return text

    @classmethod
    def _optional_text(
        cls,
        record: Mapping[str, JsonValue],
        field: str,
    ) -> str | None:
        if field not in record:
            return None
        return cls._required_text(record, field)

    @staticmethod
    def _optional_metadata(
        record: Mapping[str, JsonValue],
        field: str,
    ) -> SourceMetadataMapping:
        if field not in record:
            return MappingProxyType({})
        return VirtualWorkspaceSourceMetadataEntries.normalize_metadata_fields(
            record[field]
        )

    @classmethod
    def _optional_component_labels(
        cls,
        record: Mapping[str, JsonValue],
    ) -> Mapping[str, str | None]:
        labels = record.get("component_labels")
        if labels is None:
            return MappingProxyType({})
        if not isinstance(labels, Mapping):
            raise RuntimeError(
                "virtual_workspace source_projection component_labels must be a mapping."
            )
        normalized: dict[str, str | None] = {}
        for key, value in labels.items():
            if value is not None and not isinstance(value, str):
                raise RuntimeError(
                    "virtual_workspace source_projection component label values "
                    "must be text or null."
                )
            normalized[str(key)] = value
        return MappingProxyType(normalized)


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
