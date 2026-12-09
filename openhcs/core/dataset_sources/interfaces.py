"""Filename parsing and metadata reading: the parts a dataset source composes."""

from __future__ import annotations

from abc import ABC, abstractmethod
from collections.abc import Iterable
from pathlib import Path
from typing import ClassVar, Dict, Mapping, Optional, Tuple, Union
from openhcs.constants.constants import Backend
from metaclass_registry import AutoRegisterMeta
from polystore.streaming.viewer_transport import ViewerMetadataHandlerABC
from polystore.filemanager import FileManager
from openhcs.core.axes.axis_declarations import AxisFamily
from openhcs.core.dataset_sources.filename_parser import FilenameParser
from openhcs.core.dataset_sources.metadata_component_values import (
    AnalysisResultDirectory,
    MetadataComponentValueSet,
    list_relative_disk_image_files,
)
from openhcs.core.source.source_metadata_records import source_metadata_dict
from openhcs.core.source.source_voxel_spacing import SourceVoxelSpacing


class MetadataArtifactProvider(ABC, metaclass=AutoRegisterMeta):
    """Metadata artifact a dataset's metadata handler can resolve."""

    __registry_key__ = "artifact_name"
    __skip_if_no_key__ = True

    artifact_name: ClassVar[str | None] = None
    description: ClassVar[str] = ""

    @classmethod
    def require_artifact_name(cls) -> str:
        artifact_name = cls.artifact_name
        if artifact_name is None:
            raise ValueError(f"{cls.__name__} must declare artifact_name.")
        return artifact_name

    @classmethod
    def registered_provider_types(cls) -> tuple[type[MetadataArtifactProvider], ...]:
        return tuple(cls.__registry__.values())

    @classmethod
    def provider_type_for_handler(
        cls,
        artifact_name: str,
        handler: MetadataHandler,
    ) -> type[MetadataArtifactProvider] | None:
        for provider_type in cls.registered_provider_types():
            if (
                provider_type.require_artifact_name() == artifact_name
                and provider_type.supports_handler(handler)
            ):
                return provider_type
        return None

    @classmethod
    def supports_handler(cls, handler: MetadataHandler) -> bool:
        """Return whether this provider can resolve artifacts for a handler."""
        del handler
        return True

    @abstractmethod
    def resolve(
        self,
        handler: MetadataHandler,
        dataset_root: Union[str, Path],
    ) -> object:
        """Return this metadata artifact for a plate."""


class GridDimensionsMetadataArtifactProvider(MetadataArtifactProvider):
    """Provide tile grid dimensions from dataset metadata."""

    artifact_name = "grid_dimensions"
    description = "Grid dimensions (num_rows, num_cols) for position generation."

    def resolve(
        self,
        handler: MetadataHandler,
        dataset_root: Union[str, Path],
    ) -> tuple[int, int]:
        return handler.get_grid_dimensions(dataset_root)


class PixelSizeMetadataArtifactProvider(MetadataArtifactProvider):
    """Provide plate pixel size for physical-unit analysis backends."""

    artifact_name = "pixel_size"
    description = "Pixel size in micrometers per pixel for physical-unit analysis."

    def resolve(
        self,
        handler: MetadataHandler,
        dataset_root: Union[str, Path],
    ) -> float:
        return handler.get_pixel_size(dataset_root)


class MetadataHandler(ViewerMetadataHandlerABC):
    """
    Abstract base class for reading a dataset's metadata.

    All metadata methods require str or Path objects for file paths.

    Subclasses must return required metadata from their declared metadata source
    or raise an exception explaining why the contract cannot be satisfied.
    """

    def source_workspace_root(self, dataset_root: Union[str, Path]) -> Path:
        """Return the storage anchor for this owner's workspace-relative addresses."""
        return Path(dataset_root)

    def source_workspace_metadata_document(
        self,
        dataset_root: Union[str, Path],
    ) -> Mapping[str, object] | None:
        """Return source-workspace metadata for handlers that own virtual mappings."""

        return None

    def source_dataset(
        self,
        dataset_root: Union[str, Path],
    ) -> SourcePlaneDataset | None:
        """Return exact store-emitted source planes when the metadata owner has them."""

        del dataset_root
        return None

    def physical_source_paths(
        self,
        dataset_root: Union[str, Path],
    ) -> tuple[Path, ...]:
        """Return physical source files for format-recognition diagnostics."""

        root = Path(dataset_root)
        return tuple(
            path if path.is_absolute() else root / path
            for value in self.get_image_files(dataset_root, all_subdirs=True)
            for path in (Path(value),)
        )

    def source_diagnostics(
        self,
        dataset_root: Union[str, Path],
    ) -> tuple[Mapping[str, object], ...]:
        """Return structured source-level diagnostics owned by this handler."""

        del dataset_root
        return ()

    def can_resolve_metadata_artifact(self, artifact_name: str) -> bool:
        """Return whether this handler can provide a declared metadata artifact."""
        return (
            MetadataArtifactProvider.provider_type_for_handler(
                artifact_name,
                self,
            )
            is not None
        )

    def resolve_metadata_artifact(
        self,
        artifact_name: str,
        dataset_root: Union[str, Path],
    ) -> object:
        """Resolve a declared metadata artifact for this plate."""
        provider_type = MetadataArtifactProvider.provider_type_for_handler(
            artifact_name,
            self,
        )
        if provider_type is None:
            raise ValueError(f"No metadata artifact provider for {artifact_name!r}.")
        return provider_type().resolve(self, dataset_root)

    @abstractmethod
    def find_metadata_file(self, dataset_root: Union[str, Path]) -> Path:
        """
        Find the metadata file for a plate.

        Args:
            dataset_root: Path to the plate folder (str or Path)

        Returns:
            Path to the metadata file

        Raises:
            TypeError: If dataset_root is not a valid path type
            FileNotFoundError: If no metadata file is found
        """

    @abstractmethod
    def get_grid_dimensions(self, dataset_root: Union[str, Path]) -> Tuple[int, int]:
        """
        Get grid dimensions for stitching from metadata.

        Args:
            dataset_root: Path to the plate folder (str or Path)

        Returns:
            Tuple of (grid_size_x, grid_size_y)

        Raises:
            TypeError: If dataset_root is not a valid path type
            FileNotFoundError: If no metadata file is found
            ValueError: If grid dimensions cannot be determined
        """

    def get_metadata_grid_dimensions(self, dataset_root: Union[str, Path]) -> list[int]:
        """Serialization view: an empty list preserves genuinely unknown layout.

        Grid-consuming artifacts must still use strict ``get_grid_dimensions``.
        Metadata presentation and ordinary output writing do not establish or
        require a rectangular acquisition layout.
        """
        return list(self.get_grid_dimensions(dataset_root))

    def get_metadata_pixel_size(self, dataset_root: Union[str, Path]) -> float:
        """Numeric serialization view, including a format's legacy unit default.

        This is not a request for physical calibration. Formats carrying relative
        or anisotropic source coordinates can preserve their numeric compatibility
        view without supplying the physical scalar artifact.
        """
        return self.get_pixel_size(dataset_root)

    def source_voxel_spacing(self, dataset_root: Union[str, Path]) -> SourceVoxelSpacing:
        """Project this acquisition's physical calibration into source coordinates."""

        pixel_size = self.get_pixel_size(dataset_root)
        return SourceVoxelSpacing((pixel_size, pixel_size))

    def source_metadata_by_path(
        self,
        dataset_root: Union[str, Path],
        parser: FilenameParser,
        source_paths: Iterable[str],
    ) -> dict[str, dict[str, SourceMetadataValue]]:
        """Publish parsed source identities with acquisition-owned calibration.

        The filename parser owns component interpretation; this metadata owner
        supplies physical coordinates. Explicit source spacing takes precedence.
        """

        acquisition_spacing = self.source_voxel_spacing(dataset_root)
        sources = {}
        for path in source_paths:
            parsed = parser.parse_filename(Path(path).name)
            if parsed is None:
                continue
            values = source_metadata_dict(parsed.wire_mapping())
            SourceVoxelSpacing.from_source_metadata(values).with_missing_from(
                acquisition_spacing
            ).merge_into(values, path=path)
            sources[path] = values
        return sources

    @abstractmethod
    def get_pixel_size(self, dataset_root: Union[str, Path]) -> float:
        """
        Get the pixel size from metadata.

        Args:
            dataset_root: Path to the plate folder (str or Path)

        Returns:
            Pixel size in micrometers

        Raises:
            TypeError: If dataset_root is not a valid path type
            FileNotFoundError: If no metadata file is found
            ValueError: If pixel size cannot be determined
        """

    @abstractmethod
    def component_value_set(
        self,
        dataset_root: Union[str, Path],
    ) -> MetadataComponentValueSet:
        """Return value labels for every declared axis."""


    def get_component_values(
        self,
        dataset_root: Union[str, Path],
        component_name: str,
    ) -> Optional[Dict[str, Optional[str]]]:
        """Project display values at the viewer's string-keyed boundary."""

        values = self.component_value_set(dataset_root)._component_values.value_for(AxisFamily.active().named(component_name))
        return None if values is None else dict(values)

    @abstractmethod
    def get_image_files(
        self, dataset_root: Union[str, Path], all_subdirs: bool = False
    ) -> list[str]:
        """
        Get image files exposed by this metadata handler.

        Subclasses list their format's files; the base class
        must not infer another source's workspace metadata layout.
        """

    def analysis_result_directories(
        self,
        dataset_root: Union[str, Path],
    ) -> tuple[AnalysisResultDirectory, ...]:
        """Return analysis-result directories declared by this metadata source."""
        return ()

    def parse_metadata(
        self, dataset_root: Union[str, Path]
    ) -> Dict[str, Dict[str, Optional[str]]]:
        """Serialize available nominal component metadata.

        Args:
            dataset_root: Path to the plate folder (str or Path)

        Returns:
            Dict mapping component names to their key→name mappings
            Example: {"channel": {"1": "HOECHST 33342", "2": "Calcein"}}
        """
        result = {}
        component_values = self.component_value_set(dataset_root)
        for component, values in component_values.component_values():
            if values:
                result[component.name] = dict(values)
        return result

    _workspace_metadata_handler_type: ClassVar[type[MetadataHandler] | None] = None

    @classmethod
    def register_workspace_metadata_handler_type(
        cls, handler_type: type[MetadataHandler]
    ) -> None:
        """Register the metadata handler class that reads OpenHCS workspace overlays."""
        MetadataHandler._workspace_metadata_handler_type = handler_type

    def workspace_metadata_handlers(
        self,
        dataset_root: Path,
        filemanager,
        cached_workspace_handler: MetadataHandler | None,
    ) -> tuple[tuple[MetadataHandler, ...], MetadataHandler | None]:
        """Return active metadata handlers for ``dataset_root`` plus updated overlay cache."""
        handler_type = MetadataHandler._workspace_metadata_handler_type
        if handler_type is None:
            return (self,), cached_workspace_handler
        metadata_path = dataset_root / handler_type.METADATA_FILENAME
        if not filemanager.exists(str(metadata_path), Backend.DISK.value):
            return (self,), cached_workspace_handler
        workspace_handler = cached_workspace_handler
        if workspace_handler is None:
            workspace_handler = handler_type(filemanager)
        workspace_handler.invalidate_metadata_cache()
        return (self, workspace_handler), workspace_handler


class GetPixelSizeMetadataHandler(MetadataHandler):
    """Shared get_pixel_size override beneath MetadataHandler."""

    def source_voxel_spacing(self, dataset_root: Union[str, Path]) -> SourceVoxelSpacing:
        return SourceVoxelSpacing.common(self._source_voxel_spacings(dataset_root))

    def get_pixel_size(self, dataset_root: Union[str, Path]) -> float:
        return SourceVoxelSpacing.require_physical_pixel_size(
            self._source_voxel_spacings(dataset_root)
        )


class DiskImageFileListingMetadataHandler(MetadataHandler):
    """Metadata handler mixin for formats whose images are disk files under the plate root."""

    filemanager: FileManager

    def get_image_files(
        self, dataset_root: Union[str, Path], all_subdirs: bool = False
    ) -> list[str]:
        return list_relative_disk_image_files(
            self.filemanager,
            dataset_root,
            recursive=True,
        )
