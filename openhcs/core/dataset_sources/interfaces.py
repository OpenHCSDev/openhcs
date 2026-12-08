"""Filename parsing and metadata reading: the parts a dataset source composes."""

from __future__ import annotations

from abc import ABC, abstractmethod
from collections.abc import Hashable, Iterable, Iterator
from dataclasses import dataclass
from pathlib import Path
import re
from typing import ClassVar, Dict, Mapping, Optional, Tuple, Union
from openhcs.constants.constants import Backend
from openhcs.core.components.parser_metaprogramming import GenericFilenameParser
from openhcs.core.components.component_values import AxisValues
from metaclass_registry import AutoRegisterMeta
from polystore.streaming.viewer_transport import (
    ViewerFilenameParserABC,
    ViewerMetadataHandlerABC,
    ViewerMicroscopeHandlerABC,
)
from polystore.filemanager import FileManager
from polystore.virtual_workspace import SourcePixelRef
from openhcs.core.axes.axis_declarations import Axis, AxisFamily
from openhcs.core.source.source_metadata_records import source_metadata_dict
from openhcs.core.source.source_voxel_spacing import SourceVoxelSpacing
from openhcs.core.source.workspace_path_lookup import VirtualWorkspacePathLookup


@dataclass(frozen=True, slots=True, init=False, eq=False)
class MetadataComponentValues(Mapping[str, str | None]):
    """Immutable display labels for the values of one image component."""

    _entries: tuple[tuple[str, str | None], ...]

    def __init__(self, values: Mapping[object, object | None]) -> None:
        object.__setattr__(
            self,
            "_entries",
            tuple(
                (
                    str(key),
                    None if label is None else str(label),
                )
                for key, label in values.items()
            ),
        )

    def __getitem__(self, key: str) -> str | None:
        for declared_key, label in self._entries:
            if declared_key == key:
                return label
        raise KeyError(key)

    def __iter__(self) -> Iterator[str]:
        return (key for key, _ in self._entries)

    def __len__(self) -> int:
        return len(self._entries)

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, Mapping):
            return NotImplemented
        return dict(self.items()) == dict(other.items())


MetadataComponentValuesInput = Mapping[object, object | None]


class MetadataComponentValueSet:
    """Complete immutable metadata keyed by declared axis."""

    __slots__ = ("_component_values",)

    def __init__(
        self,
        component_values: Iterable[
            tuple[type[Axis], MetadataComponentValuesInput | None]
        ],
    ) -> None:
        self._component_values = AxisValues(
            (
                (
                    component,
                    None if values is None else MetadataComponentValues(values),
                )
                for component, values in component_values
            )
        )

    @classmethod
    def from_partial(
        cls,
        component_values: Iterable[
            tuple[type[Axis], MetadataComponentValuesInput | None]
        ],
    ) -> MetadataComponentValueSet:
        """Fill undeclared metadata axes with an explicit unavailable value."""

        partial = AxisValues.from_partial(
            component_values,
            missing_value=None,
        )
        return cls(partial.declared_values())

    def component_values(
        self,
    ) -> tuple[tuple[type[Axis], MetadataComponentValues | None], ...]:
        """Return component metadata in the order declared by OpenHCS axes."""
        return self._component_values.declared_values()


@dataclass(frozen=True)
class AnalysisResultDirectory:
    """Named analysis-results directory declared by dataset metadata."""

    subdirectory_name: str
    path: Path
    source_projection: VirtualWorkspaceSourceProjection | None = None

    @classmethod
    def from_declared_path(
        cls,
        subdirectory_name: str,
        path: Path,
        source_projection: VirtualWorkspaceSourceProjection | None = None,
    ) -> AnalysisResultDirectory | None:
        """Keep declared directories that exist, without inventing missing results."""
        if not path.exists():
            return None
        if not path.is_dir():
            raise NotADirectoryError(
                f"Analysis metadata subdirectory {subdirectory_name!r} "
                f"declares a non-directory results path: {path}"
            )
        return cls(subdirectory_name, path, source_projection)

    def source_binding_for(
        self, virtual_path: str, full_path: str
    ) -> SourceProjection | None:
        """Resolve a file through the source bindings this directory's metadata declares."""
        if self.source_projection is None:
            return None
        return self.source_projection.source_projection_for(
            VirtualWorkspacePathLookup.from_paths(virtual_path, full_path)
        )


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


@dataclass(frozen=True)
class MetadataViewEntry:
    """One metadata object projected for UI/document consumers."""

    name: str
    object_instance: OpenHCSMetadata
    summary: str | None = None


@dataclass(frozen=True)
class MetadataViewDocument:
    """UI-neutral metadata document projection."""

    title: str
    entries: tuple[MetadataViewEntry, ...]
    selector_label: str = "Entry:"

    def __post_init__(self) -> None:
        if not self.entries:
            raise ValueError("MetadataViewDocument requires at least one entry.")


def list_relative_disk_image_files(
    filemanager: FileManager,
    dataset_root: Union[str, Path],
    *,
    recursive: bool,
) -> list[str]:
    """List disk-backed image files relative to a declared plate root."""
    root_path = Path(dataset_root)
    image_paths = filemanager.list_image_files(
        root_path,
        Backend.DISK.value,
        recursive=recursive,
    )
    relative_paths: list[str] = []
    for image_path in image_paths:
        path = Path(image_path)
        if path.is_absolute():
            relative_paths.append(path.relative_to(root_path).as_posix())
        else:
            relative_paths.append(path.as_posix())
    return sorted(relative_paths)


class FilenameParser(
    ViewerFilenameParserABC,
    GenericFilenameParser,
    metaclass=AutoRegisterMeta,
):
    """
    Abstract base class for parsing microscopy image filenames.

    Parsers bind filename values to the axes of the active axis family.
    """

    # Registry configuration for AutoRegisterMeta
    __registry_key__ = "__name__"  # Use class name as registration key
    __registry_name__ = "filename parser"  # Human-readable name for logging

    def __init__(self):
        """Initialize the parser over the active axis family."""
        self.pattern_format: str | None = None
        super().__init__()

    def semantic_identity(self) -> tuple[Hashable, ...]:
        """Return the parser semantics that affect filename parsing."""
        parser_type = type(self)
        return (
            parser_type.__module__,
            parser_type.__qualname__,
            self.pattern_format,
        )

    @classmethod
    @abstractmethod
    def can_parse(cls, filename: str) -> bool:
        """
        Check if this parser can parse the given filename.

        Args:
            filename (str): Filename to check

        Returns:
            bool: True if this parser can parse the filename, False otherwise
        """

    @abstractmethod
    def parse_filename(self, filename: str) -> Optional[FilenameParseResult]:
        """
        Parse a microscopy image filename to extract all components.

        Args:
            filename (str): Filename to parse

        Returns:
            A complete nominal component result, or ``None`` when parsing fails.
        """

    @abstractmethod
    def extract_component_coordinates(self, component_value: str) -> Tuple[str, str]:
        """
        Extract coordinates from component identifier (typically well).

        Args:
            component_value (str): Component identifier (e.g., 'A01', 'R03C04', 'C04')

        Returns:
            Tuple[str, str]: (row, column) where row is like 'A', 'B' and column is like '01', '04'

        Raises:
            ValueError: If component format is invalid for this parser
        """

    @abstractmethod
    def construct_filename(self, components: FilenameParseResult) -> str:
        """Construct a filename from one complete nominal component result."""


class FilenameParserCapability(ABC):
    """Optional filename-parser capability of a dataset source.

    Independent folder capabilities cooperate through ``image_path_components``;
    consumers never need to know which acquisition layout supplies an axis.
    """

    parser: FilenameParser | None

    def parse_filename(self, filename: str) -> FilenameParseResult | None:
        """Delegate to the declared filename parser, when available."""
        return None if self.parser is None else self.parser.parse_filename(filename)

    def construct_filename(self, components: FilenameParseResult) -> str:
        """Delegate nominal filename construction to the parser."""
        return self.require_filename_parser(
            "Filename construction requires a filename parser"
        ).construct_filename(components)

    def require_filename_parser(self, absence_message: str) -> FilenameParser:
        """Require this owner's optional parser with the caller's operation context."""
        if self.parser is None:
            raise ValueError(absence_message)
        return self.parser

    def parse_image_path(self, relative_path: str) -> FilenameParseResult | None:
        """Decode once, then compose nominal coordinates from the relative path."""
        path = Path(relative_path)
        parsed = self.parse_filename(path.name)
        return (
            None
            if parsed is None
            else parsed.with_values(self.image_path_components(path))
        )

    @classmethod
    def indexed_folder_axis_patterns(
        cls,
    ) -> tuple[tuple[type[Axis], re.Pattern[str]], ...]:
        """Cooperative acquisition-coordinate folder patterns declared by capabilities."""
        return ()

    def image_path_components(
        self, path: Path
    ) -> tuple[tuple[type[Axis], int], ...]:
        """Extract all acquisition-coordinate components declared by folder capabilities."""
        components: list[tuple[type[Axis], int]] = []
        for axis, pattern in self.indexed_folder_axis_patterns():
            components.extend(self.indexed_folder_components(path, axis, pattern))
        return tuple(components)

    @staticmethod
    def indexed_folder_components(
        path: Path,
        component: type[Axis],
        pattern: re.Pattern[str],
    ) -> tuple[tuple[type[Axis], int], ...]:
        """Project a declared folder grammar onto an existing nominal component."""
        return tuple(
            (component, int(match.group(1)))
            for part in path.parent.parts
            if (match := pattern.search(part)) is not None
        )

    def acquisition_workspace_mapping(
        self,
        image_paths: Iterable[str],
        *,
        backend: str,
    ) -> dict[str, SourcePixelRef]:
        """Collect the same interpreted acquisition identities for initialization."""
        mapping: dict[str, SourcePixelRef] = {}
        for relative_path in image_paths:
            parsed = self.parse_image_path(relative_path)
            if parsed is None:
                continue
            virtual_path = self.construct_filename(parsed)
            source_ref = SourcePixelRef(backend=backend, backend_address=relative_path)
            if virtual_path in mapping and mapping[virtual_path] != source_ref:
                raise ValueError(f"Acquisition paths collide at {virtual_path!r}")
            mapping[virtual_path] = source_ref
        return mapping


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


# ============================================================================
# Parser Registry Export
# ============================================================================
# Reference to the auto-created registry from FilenameParser metaclass
# The AutoRegisterMeta metaclass creates FilenameParser.__registry__ automatically
FILENAME_PARSERS = FilenameParser.__registry__
