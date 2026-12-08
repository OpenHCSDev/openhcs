from __future__ import annotations

import json
import os
from collections.abc import Mapping, Sequence
from dataclasses import dataclass, field
from pathlib import Path
from types import MappingProxyType
from typing import TypeAlias

from polystore.metadata_writer import MetadataConfig
from polystore.virtual_workspace import SourcePixelRef

from openhcs.core.axes.axis_declarations import AxisFamily, ColourAxis
from openhcs.core.source.source_projection_set import SourceProjectionMetadataSerializer


@dataclass(frozen=True)
class OpenHCSMetadataConfig(MetadataConfig):
    """Configuration owned by the OpenHCS metadata file contract."""

    METADATA_FILENAME: str = field(
        default_factory=lambda: os.getenv(
            "OPENHCS_METADATA_FILENAME", "openhcs_metadata.json"
        )
    )


METADATA_CONFIG = OpenHCSMetadataConfig()


class MetadataWriteError(Exception):
    """Raised when an OpenHCS metadata transaction fails."""


def get_metadata_path(dataset_root: str | Path) -> Path:
    """Return the canonical metadata path for one OpenHCS plate root."""

    return METADATA_CONFIG.metadata_path(dataset_root)


@dataclass(frozen=True)
class OpenHCSMetadataFields:
    """Field identities declared by the OpenHCS metadata contract.

    Shared keys derive from the source-projection serializer declarations so
    the persisted contract has exactly one spelling per field.
    """

    SUBDIRECTORIES: str = METADATA_CONFIG.SUBDIRECTORIES_KEY
    IMAGE_FILES: str = SourceProjectionMetadataSerializer.IMAGE_FILES_FIELD
    AVAILABLE_BACKENDS: str = (
        SourceProjectionMetadataSerializer.AVAILABLE_BACKENDS_FIELD
    )
    SOURCE_METADATA: str = SourceProjectionMetadataSerializer.SOURCE_METADATA_FIELD
    SOURCE_PROJECTION: str = SourceProjectionMetadataSerializer.SOURCE_PROJECTION_FIELD
    SOURCE_DIAGNOSTICS: str = (
        SourceProjectionMetadataSerializer.SOURCE_DIAGNOSTICS_FIELD
    )
    SOURCE_BINDINGS_DECLARATION_IDENTITY: str = "source_bindings_declaration_identity"
    WORKSPACE_MAPPING: str = SourceProjectionMetadataSerializer.WORKSPACE_MAPPING_FIELD
    GRID_DIMENSIONS: str = SourceProjectionMetadataSerializer.GRID_DIMENSIONS_FIELD
    PIXEL_SIZE: str = SourceProjectionMetadataSerializer.PIXEL_SIZE_FIELD
    SOURCE_FILENAME_PARSER_NAME: str = (
        SourceProjectionMetadataSerializer.SOURCE_FILENAME_PARSER_NAME_FIELD
    )
    MICROSCOPE_HANDLER_NAME: str = (
        SourceProjectionMetadataSerializer.MICROSCOPE_HANDLER_NAME_FIELD
    )
    # Per-axis collection fields derive from axis.metadata_collection_field.
    # Collection fields owned by no axis; readers consume them from persisted plates.
    OBJECTIVES: str = "objectives"
    ACQUISITION_DATETIME: str = "acquisition_datetime"
    PLATE_NAME: str = "plate_name"
    DEFAULT_SUBDIRECTORY: str = "."
    MICROSCOPE_TYPE: str = "openhcsdata"


FIELDS = OpenHCSMetadataFields()


JsonScalar: TypeAlias = str | int | float | bool | None


JsonValue: TypeAlias = JsonScalar | Mapping[str, "JsonValue"] | Sequence["JsonValue"]


OpenHCSMetadataPayload: TypeAlias = Mapping[str, JsonValue]


OpenHCSSubdirectoryPayload: TypeAlias = Mapping[str, JsonValue]


@dataclass(frozen=True)
class OpenHCSMetadataSubdirectories:
    """Typed view over OpenHCS metadata subdirectory payloads."""

    metadata: OpenHCSMetadataPayload

    @classmethod
    def from_path(cls, path: Path) -> OpenHCSMetadataSubdirectories:
        """Load the durable projection document for completed-plate reconciliation."""
        if not path.is_file():
            return cls({})
        with path.open(encoding="utf-8") as stream:
            return cls(json.load(stream))

    def items(self) -> tuple[tuple[str, OpenHCSSubdirectoryPayload], ...]:
        subdirectories = self.metadata.get(FIELDS.SUBDIRECTORIES)
        if subdirectories is None:
            return ()
        if not isinstance(subdirectories, Mapping):
            raise RuntimeError("OpenHCS metadata subdirectories must be a mapping.")
        items: list[tuple[str, OpenHCSSubdirectoryPayload]] = []
        for name, subdirectory in subdirectories.items():
            if not isinstance(subdirectory, Mapping):
                raise RuntimeError(
                    f"OpenHCS metadata subdirectory {name!r} must be a mapping."
                )
            items.append((str(name), subdirectory))
        return tuple(items)

    def values(self) -> tuple[OpenHCSSubdirectoryPayload, ...]:
        return tuple(subdirectory for _, subdirectory in self.items())

    def has_workspace_mapping(self) -> bool:
        return any(
            VirtualWorkspaceMapping.from_subdirectory(subdirectory).has_entries
            for subdirectory in self.values()
        )


@dataclass(frozen=True)
class VirtualWorkspaceMapping:
    """Validated virtual-workspace mapping entries for one subdirectory."""

    entries: Mapping[str, SourcePixelRef]

    @classmethod
    def from_subdirectory(
        cls,
        subdirectory: OpenHCSSubdirectoryPayload,
    ) -> VirtualWorkspaceMapping:
        mapping = subdirectory.get(FIELDS.WORKSPACE_MAPPING)
        if mapping is None:
            return cls(MappingProxyType({}))
        if not isinstance(mapping, Mapping):
            raise RuntimeError("virtual_workspace workspace_mapping must be a mapping.")
        return cls(
            MappingProxyType(
                {
                    str(key): SourcePixelRef.from_workspace_mapping(value)
                    for key, value in mapping.items()
                }
            )
        )

    @property
    def has_entries(self) -> bool:
        return bool(self.entries)

    def source_ref_for(self, virtual_path: str) -> SourcePixelRef | None:
        return self.entries.get(virtual_path)

    def require_source_ref(self, virtual_path: str) -> SourcePixelRef:
        source_ref = self.source_ref_for(virtual_path)
        if source_ref is None:
            raise ValueError(
                "OpenHCS workspace metadata is missing a source mapping for "
                f"{virtual_path!r}."
            )
        return source_ref


@dataclass(frozen=True)
class VirtualWorkspaceChannelLabels:
    """Validated colour-axis labels for one virtual-workspace subdirectory."""

    entries: Mapping[str, str]

    @classmethod
    def from_subdirectory(
        cls,
        subdirectory: OpenHCSSubdirectoryPayload,
    ) -> VirtualWorkspaceChannelLabels:
        entries: dict[str, str] = {}
        for colour_axis in AxisFamily.active().with_role(ColourAxis):
            labels = subdirectory.get(colour_axis.metadata_collection_field)
            if labels is None:
                continue
            if not isinstance(labels, Mapping):
                raise RuntimeError(
                    f"virtual_workspace {colour_axis.name} labels must be a mapping."
                )
            entries.update({str(key): str(value) for key, value in labels.items()})
        return cls(MappingProxyType(entries))


    def label_for(self, channel_value: SourceMetadataScalar) -> str | None:
        return self.entries.get(str(channel_value))
