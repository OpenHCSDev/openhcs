from __future__ import annotations

from abc import ABC, abstractmethod
from dataclasses import dataclass, replace
from pathlib import Path
from typing import ClassVar

from metaclass_registry import AutoRegisterMeta

from openhcs.core.artifacts.kinds import ArtifactType, ImageArtifactType
from openhcs.core.source.source_location_schemes import resolve_source_file


class SourceSetRole(ABC, metaclass=AutoRegisterMeta):
    """How one source binding takes part in source-set assembly."""

    __registry_key__ = "name"
    __skip_if_no_key__ = True
    __registry__: ClassVar[dict[str, type[SourceSetRole]]] = {}

    name: ClassVar[str | None] = None
    """Spelling in forms and on the wire."""

    @classmethod
    def expand_unaddressed_candidate(cls, candidate, binding, owner, filemanager, source_root):
        """Expand an unaddressed source candidate along declared source stack axes."""
        return candidate._expand_source_stack_axes(binding, owner, filemanager, source_root)


class MatchedSource(SourceSetRole):
    """The alias determines which source sets exist and how many."""

    name = "matched"


class BroadcastSource(SourceSetRole):
    """The alias is appended to every assembled source set."""

    name = "broadcast"

    @classmethod
    def expand_unaddressed_candidate(cls, candidate, binding, owner, filemanager, source_root):
        del binding, owner, filemanager, source_root
        return (candidate,)


class SourceProjectionRole(ABC, metaclass=AutoRegisterMeta):
    """How one source binding is represented in a materialized workspace."""

    __registry_key__ = "name"
    __skip_if_no_key__ = True
    __registry__: ClassVar[dict[str, type[SourceProjectionRole]]] = {}

    name: ClassVar[str | None] = None
    """Spelling in forms and on the wire."""

    @classmethod
    def check_artifact_kind(cls, artifact_kind: type[ArtifactType]) -> None:
        """Reject an artifact kind this projection cannot carry."""

    requires_current_pixels: ClassVar[bool] = False

    @classmethod
    @abstractmethod
    def record_workspace_mapping(
        cls,
        path: str,
        mapping: object,
        *,
        plane_mappings: dict[str, object],
        artifact_mappings: dict[str, object],
    ) -> None:
        """Store one materialized projection mapping in its role's table."""


class PrimaryPlaneRole(SourceProjectionRole):
    """The source becomes a primary image plane of the step's stack."""

    name = "primary_plane"
    requires_current_pixels = True

    @classmethod
    def check_artifact_kind(cls, artifact_kind: type[ArtifactType]) -> None:
        if not issubclass(artifact_kind, ImageArtifactType):
            raise ValueError(
                "NamedSourceBinding primary-plane projections require an image "
                f"artifact kind, got {artifact_kind.__name__}."
            )

    @classmethod
    def record_workspace_mapping(
        cls,
        path: str,
        mapping: object,
        *,
        plane_mappings: dict[str, object],
        artifact_mappings: dict[str, object],
    ) -> None:
        del artifact_mappings
        plane_mappings[path] = mapping


class SourceArtifactRole(SourceProjectionRole):
    """The source is handed to functions as a named artifact."""

    name = "source_artifact"

    @classmethod
    def record_workspace_mapping(
        cls,
        path: str,
        mapping: object,
        *,
        plane_mappings: dict[str, object],
        artifact_mappings: dict[str, object],
    ) -> None:
        del plane_mappings
        artifact_mappings[path] = mapping


@dataclass(frozen=True)
class ImagePlaneSource:
    """One explicit image-plane source URI declared by a source config."""

    uri: str
    """Local path or supported URI identifying the source image file."""

    series: str | None = None
    """Optional format-specific image-series identifier within the source file."""

    index: str | None = None
    """Optional format-specific plane or image index within the selected series."""

    colour_sample: str | None = None
    """Optional colour-sample identifier within the selected image or plane."""

    def __post_init__(self) -> None:
        normalized_uri = self.uri.strip()
        if not normalized_uri:
            raise ValueError("ImagePlaneSource.uri cannot be empty.")
        object.__setattr__(self, "uri", normalized_uri)
        for field_name in ("series", "index", "colour_sample"):
            raw_value = getattr(self, field_name)
            object.__setattr__(
                self,
                field_name,
                None if raw_value is None else str(raw_value).strip() or None,
            )

    def resolved(self, source_root: Path) -> ImagePlaneSource:
        """Return this source with its URI resolved to one verified local file."""

        return replace(self, uri=str(resolve_source_file(self.uri, source_root)))
