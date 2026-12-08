"""OpenHCS metadata model, file handler, generator, and metadata view builder."""

from __future__ import annotations

import json
import logging
from abc import ABC
from dataclasses import asdict, dataclass, field, fields
from pathlib import Path
from typing import Any, Dict, List, Mapping, Optional, Tuple, Union, cast

from metaclass_registry import AutoRegisterMeta
from polystore.exceptions import MetadataNotFoundError
from polystore.filemanager import FileManager
from polystore.streaming.viewer_transport import ViewerMicroscopeHandlerABC

from openhcs.constants.constants import Backend
from openhcs.core.axes.axis_declarations import AxisFamily
from openhcs.core.context.processing_context import ExecutingContext
from openhcs.core.dataset_sources.interfaces import (
    AnalysisResultDirectory,
    GetPixelSizeMetadataHandler,
    MetadataComponentValueSet,
    MetadataHandler,
    MetadataViewDocument,
    MetadataViewEntry,
)
from openhcs.core.io.virtual_workspace_metadata import (
    FIELDS,
    METADATA_CONFIG,
    AtomicMetadataWriter,
    MetadataWriteError,
    OpenHCSMetadataSubdirectories,
    VirtualWorkspaceMapping,
    VirtualWorkspaceSourceProjectionEntries,
    get_metadata_path,
)
from openhcs.core.source.source_voxel_spacing import SourceVoxelSpacing
from openhcs.core.source.source_workspace_projection import (
    VirtualWorkspaceSourceProjection,
    VirtualWorkspaceSourceProjectionBuilder,
)


class OpenHCSMetadataBase(ABC, metaclass=AutoRegisterMeta):
    """Shared OpenHCS metadata reading and writing."""

    __registry_key__ = "__name__"
    __skip_if_no_key__ = True

    def __init__(self, filemanager: FileManager):
        self.filemanager = filemanager
        self.atomic_writer = AtomicMetadataWriter()
        self.logger = logging.getLogger(self.__class__.__module__)


class OpenHCSMetadataHandler(GetPixelSizeMetadataHandler, OpenHCSMetadataBase):
    """
    Metadata handler for the OpenHCS pre-processed format.

    This handler reads metadata from an 'openhcs_metadata.json' file
    located in the root of the plate folder.
    """

    METADATA_FILENAME = METADATA_CONFIG.METADATA_FILENAME

    def __init__(self, filemanager: FileManager):
        """Bind the file owner and initialize derived metadata views."""
        MetadataHandler.__init__(self)
        OpenHCSMetadataBase.__init__(self, filemanager)
        self.invalidate_metadata_cache()

    def invalidate_metadata_cache(self) -> None:
        """Release derived metadata views before a new source observation."""
        self._metadata_dict_cache: Optional[Dict[str, Any]] = None
        self._metadata_dict_dataset_root_cache: Optional[Path] = None

    def _metadata_field(
        self, dataset_root: Union[str, Path], field: str, *, merge: bool = False,
    ) -> Any:
        """Resolve only the requested fact within the declared projection scope.

        An explicit child or main projection owns its own facts. With neither,
        readers can share an equal scalar or compatible mapping, but cannot
        silently choose one projection's geometry or execution input.
        """
        subdirectories = self._metadata_subdirectories(
            self.load_metadata_document(dataset_root), dataset_root,
        )
        try:
            selected = self._main_subdirectory_name(subdirectories, dataset_root)
        except MetadataNotFoundError:
            values = {name: data.get(field) for name, data in subdirectories.items()}
            resolver = (
                self._merge_subdirectory_mapping if merge
                else self._consistent_subdirectory_value
            )
            return resolver(values, dataset_root, field)
        return subdirectories[selected].get(field)

    def determine_main_subdirectory(self, dataset_root: Union[str, Path]) -> str:
        """Determine main input subdirectory from metadata."""
        metadata_dict = self._load_metadata_dict(dataset_root)
        subdirs = self._metadata_subdirectories(metadata_dict, dataset_root)
        return self._main_subdirectory_name(subdirs, dataset_root)

    def _load_metadata_dict(self, dataset_root: Union[str, Path]) -> Dict[str, Any]:
        """Load and parse metadata JSON, fail-loud on errors."""
        current_path = self._resolve_dataset_root(dataset_root)
        if (
            self._metadata_dict_cache is not None
            and self._metadata_dict_dataset_root_cache == current_path
        ):
            return self._metadata_dict_cache

        metadata_file_path = self.find_metadata_file(current_path)
        if not self.filemanager.exists(str(metadata_file_path), Backend.DISK.value):
            raise MetadataNotFoundError(
                f"Metadata file '{self.METADATA_FILENAME}' not found in {dataset_root}"
            )

        try:
            content = self.filemanager.load(str(metadata_file_path), Backend.DISK.value)
            # Backend may return already-parsed dict (disk backend auto-parses JSON)
            if isinstance(content, dict):
                metadata_dict = content
            else:
                # Otherwise parse raw bytes/string
                metadata_dict = json.loads(
                    content.decode("utf-8") if isinstance(content, bytes) else content
                )
            self._metadata_dict_cache = metadata_dict
            self._metadata_dict_dataset_root_cache = current_path
            return metadata_dict
        except json.JSONDecodeError as e:
            raise MetadataNotFoundError(
                f"Error decoding JSON from '{metadata_file_path}': {e}"
            ) from e

    def load_metadata_document(self, dataset_root: Union[str, Path]) -> Dict[str, Any]:
        """Load the full subdirectory-keyed OpenHCS metadata document."""
        return self._load_metadata_dict(dataset_root)

    def source_workspace_metadata_document(
        self,
        dataset_root: Union[str, Path],
    ) -> Dict[str, Any]:
        """Return OpenHCS virtual source-workspace metadata."""

        document = self.load_metadata_document(dataset_root)
        subdirectories = self._metadata_subdirectories(document, dataset_root)
        if subdirectories is document[FIELDS.SUBDIRECTORIES]:
            return document
        return {**document, FIELDS.SUBDIRECTORIES: subdirectories}

    def source_workspace_root(self, dataset_root: Union[str, Path]) -> Path:
        """Keep projection selection separate from plate-relative storage addresses."""
        return self._resolve_dataset_root(dataset_root)

    def source_diagnostics(
        self,
        dataset_root: Union[str, Path],
    ) -> tuple[Mapping[str, object], ...]:
        """Return source diagnostics retained by all declared subdirectories."""

        metadata_document = self.load_metadata_document(dataset_root)
        subdirectories = self._metadata_subdirectories(
            metadata_document,
            dataset_root,
        )
        return tuple(
            diagnostic
            for subdirectory_name, subdirectory_data in subdirectories.items()
            for diagnostic in _source_diagnostics_from_subdirectory(
                subdirectory_name,
                subdirectory_data,
            )
        )

    def workspace_mapping_metadata(
        self,
        dataset_root: Union[str, Path],
    ) -> Mapping[str, Any] | None:
        """Return the metadata-owned mapping for input or read-only output."""

        metadata_document = self.source_workspace_metadata_document(dataset_root)
        subdirectories = self._metadata_subdirectories(
            metadata_document,
            dataset_root,
        )
        mapped_subdirectories = {
            subdirectory_name: subdirectory_metadata
            for subdirectory_name, subdirectory_metadata in subdirectories.items()
            if subdirectory_metadata.get(FIELDS.WORKSPACE_MAPPING)
        }
        if not mapped_subdirectories:
            return None
        if len(mapped_subdirectories) == 1:
            return next(iter(mapped_subdirectories.values()))

        projected_metadata = self._metadata_projection(subdirectories, dataset_root)
        if not projected_metadata.get(FIELDS.WORKSPACE_MAPPING):
            raise ValueError(
                f"OpenHCS selected metadata for {dataset_root} "
                "does not own one of the declared workspace mappings."
            )
        return projected_metadata

    def build_metadata_view_document(
        self,
        dataset_root: Union[str, Path],
        microscope_handler: ViewerMicroscopeHandlerABC,
    ) -> MetadataViewDocument:
        """Project subdirectory-keyed OpenHCS metadata into the standard UI document."""
        metadata_document = self.load_metadata_document(dataset_root)
        subdirectories = self._metadata_subdirectories(metadata_document, dataset_root)

        entries = tuple(
            _openhcs_metadata_view_entry(
                subdirectory_name,
                subdirectory_data,
            )
            for subdirectory_name, subdirectory_data in subdirectories.items()
        )
        title = (
            f"Metadata - {entries[0].name}"
            if len(entries) == 1
            else f"Metadata - {len(entries)} subdirectories"
        )
        return MetadataViewDocument(
            title=title,
            entries=entries,
            selector_label="Subdirectory:",
        )

    def find_metadata_file(self, dataset_root: Union[str, Path]) -> Path:
        """Find the OpenHCS JSON metadata file."""
        resolved_root = self._resolve_dataset_root(dataset_root)
        if not self.filemanager.is_dir(str(resolved_root), Backend.DISK.value):
            raise MetadataNotFoundError(
                f"OpenHCS plate path is not a directory: {resolved_root}"
            )

        expected_file = resolved_root / self.METADATA_FILENAME
        if self.filemanager.exists(str(expected_file), Backend.DISK.value):
            return expected_file

        raise MetadataNotFoundError(
            f"OpenHCS metadata file '{self.METADATA_FILENAME}' not found at {expected_file}"
        )

    def get_grid_dimensions(self, dataset_root: Union[str, Path]) -> Tuple[int, int]:
        """Get grid dimensions from OpenHCS metadata."""
        dims = self._metadata_field(dataset_root, FIELDS.GRID_DIMENSIONS)
        if not (
            isinstance(dims, list)
            and len(dims) == 2
            and all(isinstance(d, int) for d in dims)
        ):
            raise ValueError(
                f"'{FIELDS.GRID_DIMENSIONS}' must be a list of two integers in {self.METADATA_FILENAME}"
            )
        return tuple(dims)

    def get_metadata_grid_dimensions(self, dataset_root: Union[str, Path]) -> list[int]:
        """Preserve explicitly unknown source layout without inventing a grid."""
        dims = self._metadata_field(dataset_root, FIELDS.GRID_DIMENSIONS)
        if dims == []:
            return []
        return list(self.get_grid_dimensions(dataset_root))

    def _source_voxel_spacings(
        self, dataset_root: Union[str, Path]
    ) -> tuple[SourceVoxelSpacing, ...]:
        """Decode source declarations once for scalar and coordinate projections."""
        return tuple(
            SourceVoxelSpacing.from_source_metadata(source)
            for source in (
                self._metadata_field(dataset_root, FIELDS.SOURCE_METADATA, merge=True) or {}
            ).values()
        )

    def get_metadata_pixel_size(self, dataset_root: Union[str, Path]) -> float:
        """Read the serialized numeric view without asserting coordinate units."""
        pixel_size = self._metadata_field(dataset_root, FIELDS.PIXEL_SIZE)
        if not isinstance(pixel_size, (float, int)):
            raise ValueError(
                f"'{FIELDS.PIXEL_SIZE}' must be a number in {self.METADATA_FILENAME}"
            )
        return float(pixel_size)

    def get_source_filename_parser_name(self, dataset_root: Union[str, Path]) -> str:
        """Get source filename parser name from OpenHCS metadata."""
        parser_name = self._metadata_field(dataset_root, FIELDS.SOURCE_FILENAME_PARSER_NAME)
        if not (isinstance(parser_name, str) and parser_name):
            raise ValueError(
                f"'{FIELDS.SOURCE_FILENAME_PARSER_NAME}' must be a non-empty string in {self.METADATA_FILENAME}"
            )
        return parser_name

    def get_image_files(
        self, dataset_root: Union[str, Path], all_subdirs: bool = False
    ) -> list[str]:
        """Return image files declared by OpenHCS subdirectory metadata."""
        metadata_document = self.load_metadata_document(dataset_root)
        subdirectories = self._metadata_subdirectories(metadata_document, dataset_root)

        if all_subdirs:
            return [
                image_file
                for subdirectory_name, subdirectory_data in subdirectories.items()
                for image_file in self._image_files(
                    subdirectory_name,
                    subdirectory_data,
                )
            ]

        main_subdirectory_name = self._main_subdirectory_name(
            subdirectories, dataset_root
        )
        return list(
            self._image_files(
                main_subdirectory_name,
                subdirectories[main_subdirectory_name],
            )
        )

    def analysis_result_directories(
        self,
        dataset_root: Union[str, Path],
    ) -> tuple[AnalysisResultDirectory, ...]:
        """Return OpenHCS analysis results directories declared by metadata."""
        workspace_root = self.source_workspace_root(dataset_root)
        metadata_document = self.source_workspace_metadata_document(dataset_root)
        subdirectories = self._metadata_subdirectories(metadata_document, dataset_root)
        source_projection = (
            VirtualWorkspaceSourceProjection.from_openhcs_metadata_if_available(
                workspace_root, metadata_document
            )
        )
        return self._analysis_result_directories(
            workspace_root, subdirectories, source_projection
        )

    def reconciliation_directories(
        self, dataset_root: Union[str, Path], backend: str
    ) -> tuple[Path, ...]:
        """Derive artifact and result destinations from one accepted document.

        Projection records are read before workspace fields, as required by
        completed-plate reconciliation. The same records then populate the
        result directories' source bindings; they are not decoded a second time.
        """
        dataset_root = Path(dataset_root)
        metadata_path = METADATA_CONFIG.metadata_path(dataset_root)
        if not metadata_path.is_file():
            return tuple(
                directory.path
                for directory in self.analysis_result_directories(dataset_root)
            )
        document = OpenHCSMetadataSubdirectories.from_path(metadata_path)
        accepted_entries = {
            name: VirtualWorkspaceSourceProjectionEntries.from_subdirectory(subdirectory)
            for name, subdirectory in document.items()
        }
        return self.reconciliation_directories_from_document(
            dataset_root, backend, document, accepted_entries
        )

    def reconciliation_directories_from_document(
        self,
        dataset_root: Union[str, Path],
        backend: str,
        document: OpenHCSMetadataSubdirectories,
        accepted_entries: Mapping[str, VirtualWorkspaceSourceProjectionEntries],
    ) -> tuple[Path, ...]:
        """Select destinations from the current transaction's accepted entries."""
        dataset_root = Path(dataset_root)
        accepted = tuple(
            (
                subdirectory,
                accepted_entries[name],
            )
            for name, subdirectory in document.items()
        )
        directories = tuple(
            dataset_root / directory
            for _subdirectory, entries in accepted
            for path, projection in entries.entries.items()
            if (directory := projection.artifact_result_directory(path, backend))
            is not None
        )
        subdirectories = self._metadata_subdirectories(
            document.metadata, dataset_root, workspace_root=dataset_root,
        )
        source_projection = None
        if document.has_workspace_mapping():
            builder = VirtualWorkspaceSourceProjectionBuilder(dataset_root)
            for subdirectory, entries in accepted:
                builder.ingest_workspace_mapping(
                    VirtualWorkspaceMapping.from_subdirectory(subdirectory)
                )
                builder.ingest_accepted_subdirectory(subdirectory, entries)
            source_projection = builder.projection()
        results = self._analysis_result_directories(
            dataset_root, subdirectories, source_projection
        )
        return tuple(
            dict.fromkeys((*directories, *(directory.path for directory in results)))
        )

    def _analysis_result_directories(
        self,
        dataset_root: Path,
        subdirectories: Mapping[str, Mapping[str, Any]],
        source_projection: VirtualWorkspaceSourceProjection | None,
    ) -> tuple[AnalysisResultDirectory, ...]:
        """Keep declared result paths that their document's sources cover."""
        result_directories = []
        for subdirectory_name, subdirectory_data in subdirectories.items():
            result_dir_name = _optional_metadata_field(subdirectory_data, "results_dir")
            if result_dir_name is None:
                continue
            if not isinstance(result_dir_name, str) or not result_dir_name:
                raise ValueError(
                    f"OpenHCS metadata subdirectory {subdirectory_name!r} "
                    "results_dir must be a non-empty string when declared."
                )
            result_directory = AnalysisResultDirectory.from_declared_path(
                subdirectory_name=subdirectory_name,
                path=dataset_root / result_dir_name,
                source_projection=source_projection,
            )
            if result_directory is not None:
                result_directories.append(result_directory)
        return tuple(result_directories)

    def _metadata_projection(
        self,
        subdirectories: Mapping[str, Mapping[str, Any]],
        dataset_root: Union[str, Path],
    ) -> Dict[str, Any]:
        try:
            main_subdirectory_name = self._main_subdirectory_name(
                subdirectories,
                dataset_root,
            )
        except MetadataNotFoundError:
            return self._aggregate_subdirectory_metadata(subdirectories, dataset_root)
        return dict(subdirectories[main_subdirectory_name])

    def _aggregate_subdirectory_metadata(
        self,
        subdirectories: Mapping[str, Mapping[str, Any]],
        dataset_root: Union[str, Path],
    ) -> Dict[str, Any]:
        """Merge no-main output metadata when every subdirectory agrees."""
        metadata_by_subdirectory = {
            subdirectory_name: _openhcs_metadata_from_subdirectory(
                subdirectory_name,
                subdirectory_data,
            )
            for subdirectory_name, subdirectory_data in subdirectories.items()
        }

        return {
            **{
                field_name: self._consistent_subdirectory_value(
                    {
                        subdirectory_name: getattr(metadata, field_name)
                        for subdirectory_name, metadata in metadata_by_subdirectory.items()
                    },
                    dataset_root,
                    field_name,
                )
                for field_name in OpenHCSMetadata.consistent_subdirectory_fields()
            },
            **{
                field_name: self._merge_subdirectory_mapping(
                    {
                        subdirectory_name: metadata.axis_value_labels[field_name]
                        for subdirectory_name, metadata in metadata_by_subdirectory.items()
                    },
                    dataset_root,
                    field_name,
                )
                for field_name in OpenHCSMetadata.collection_fields()
            },
            **{
                field_name: self._merge_subdirectory_mapping(
                    {
                        subdirectory_name: getattr(metadata, field_name)
                        for subdirectory_name, metadata in metadata_by_subdirectory.items()
                    },
                    dataset_root,
                    field_name,
                )
                for field_name in OpenHCSMetadata.merged_subdirectory_fields()
            },
        }

    @staticmethod
    def _consistent_subdirectory_value(
        values_by_subdirectory: Mapping[str, Any],
        dataset_root: Union[str, Path],
        field_name: str,
    ) -> Any:
        values = tuple(values_by_subdirectory.items())
        if not values:
            raise MetadataNotFoundError(
                f"No OpenHCS metadata subdirectories found for {dataset_root}."
            )
        first_value = values[0][1]
        conflicting_subdirectories = tuple(
            subdirectory_name
            for subdirectory_name, value in values
            if value != first_value
        )
        if conflicting_subdirectories:
            raise ValueError(
                f"OpenHCS metadata subdirectories for {dataset_root} disagree on "
                f"{field_name!r}: {conflicting_subdirectories}"
            )
        return first_value

    @staticmethod
    def _merge_subdirectory_mapping(
        values_by_subdirectory: Mapping[str, Mapping[str, Any] | None],
        dataset_root: Union[str, Path],
        field_name: str,
    ) -> Dict[str, Any] | None:
        merged: Dict[str, Any] = {}
        observed = False
        for subdirectory_name, values in values_by_subdirectory.items():
            if values is None:
                continue
            observed = True
            if not isinstance(values, Mapping):
                raise ValueError(
                    f"OpenHCS metadata subdirectory {subdirectory_name!r} field "
                    f"{field_name!r} must be a mapping in {dataset_root}."
                )
            for key, value in values.items():
                normalized_key = str(key)
                if normalized_key in merged and merged[normalized_key] != value:
                    raise ValueError(
                        f"OpenHCS metadata subdirectories for {dataset_root} "
                        f"disagree on {field_name!r}[{normalized_key!r}]."
                    )
                merged[normalized_key] = value
        return merged if observed else None

    def _metadata_subdirectories(
        self,
        metadata_document: Mapping[str, Any],
        dataset_root: Union[str, Path],
        *,
        workspace_root: Path | None = None,
    ) -> Mapping[str, Mapping[str, Any]]:
        if FIELDS.SUBDIRECTORIES not in metadata_document:
            raise MetadataNotFoundError(
                f"No subdirectories found in metadata for {dataset_root}"
            )

        subdirectories = metadata_document[FIELDS.SUBDIRECTORIES]
        if not isinstance(subdirectories, Mapping) or not subdirectories:
            raise MetadataNotFoundError(
                f"No subdirectories found in metadata for {dataset_root}"
            )

        for subdirectory_name, subdirectory_data in subdirectories.items():
            if not isinstance(subdirectory_name, str):
                raise ValueError(
                    "OpenHCS metadata subdirectory key must be a string: "
                    f"{subdirectory_name!r}"
                )
            if not isinstance(subdirectory_data, Mapping):
                raise ValueError(
                    f"OpenHCS metadata subdirectory {subdirectory_name!r} "
                    "must be a mapping."
                )

        root = (
            self.source_workspace_root(dataset_root)
            if workspace_root is None else workspace_root
        ).absolute()
        requested = Path(dataset_root).absolute()
        if requested != root:
            matches = tuple(
                name for name in subdirectories
                if requested.is_relative_to(root / name)
            )
            if not matches:
                raise MetadataNotFoundError(
                    f"No declared OpenHCS projection contains {dataset_root}."
                )
            selected = max(matches, key=lambda name: len(Path(name).parts))
            return {selected: subdirectories[selected]}
        return cast(Mapping[str, Mapping[str, Any]], subdirectories)

    def _main_subdirectory_name(
        self,
        subdirectories: Mapping[str, Mapping[str, Any]],
        dataset_root: Union[str, Path],
    ) -> str:
        if len(subdirectories) == 1:
            return next(iter(subdirectories))

        main_subdirectories = tuple(
            subdirectory_name
            for subdirectory_name, subdirectory_data in subdirectories.items()
            if _optional_metadata_field(subdirectory_data, "main") is True
        )
        if len(main_subdirectories) == 1:
            return main_subdirectories[0]
        if not main_subdirectories:
            raise MetadataNotFoundError(
                f"Multiple OpenHCS metadata subdirectories exist for {dataset_root}, "
                "but none is marked main."
            )
        raise ValueError(
            f"Multiple OpenHCS metadata subdirectories are marked main for {dataset_root}: "
            f"{main_subdirectories}"
        )

    def _image_files(
        self,
        subdirectory_name: str,
        subdirectory_data: Mapping[str, Any],
    ) -> tuple[str, ...]:
        if FIELDS.IMAGE_FILES not in subdirectory_data:
            raise ValueError(
                f"OpenHCS metadata subdirectory {subdirectory_name!r} is missing "
                f"required field {FIELDS.IMAGE_FILES!r}."
            )
        image_files = subdirectory_data[FIELDS.IMAGE_FILES]
        if not isinstance(image_files, list):
            raise ValueError(
                f"OpenHCS metadata subdirectory {subdirectory_name!r} field "
                f"{FIELDS.IMAGE_FILES!r} must be a list."
            )
        return tuple(str(image_file) for image_file in image_files)

    # Optional metadata getters
    def _get_optional_metadata_dict(
        self, dataset_root: Union[str, Path], key: str
    ) -> Optional[Dict[str, Optional[str]]]:
        """Helper to get optional dictionary metadata."""
        value = self._metadata_field(dataset_root, key, merge=True)
        return (
            {
                str(item_key): None if item_value is None else str(item_value)
                for item_key, item_value in value.items()
            }
            if isinstance(value, dict)
            else None
        )

    def component_value_set(
        self,
        dataset_root: Union[str, Path],
    ) -> MetadataComponentValueSet:
        """Read every declared axis's value labels from the persisted record."""

        return MetadataComponentValueSet(
            (
                (
                    component,
                    self._get_optional_metadata_dict(
                        dataset_root,
                        component.metadata_collection_field,
                    ),
                )
                for component in AxisFamily.active().axes
            )
        )

    def get_objective_values(
        self, dataset_root: Union[str, Path]
    ) -> Optional[Dict[str, str]]:
        """Get objective lens information if available."""
        return self._get_optional_metadata_dict(dataset_root, FIELDS.OBJECTIVES)

    def get_plate_acquisition_datetime(
        self, dataset_root: Union[str, Path]
    ) -> Optional[str]:
        """Get plate acquisition datetime if available."""
        return self._get_optional_metadata_str(dataset_root, FIELDS.ACQUISITION_DATETIME)

    def get_plate_name(self, dataset_root: Union[str, Path]) -> Optional[str]:
        """Get plate name if available."""
        return self._get_optional_metadata_str(dataset_root, FIELDS.PLATE_NAME)

    def _get_optional_metadata_str(
        self, dataset_root: Union[str, Path], field: str
    ) -> Optional[str]:
        """Helper to get optional string metadata field."""
        value = self._metadata_field(dataset_root, field)
        return value if isinstance(value, str) and value else None

    def backend_availability(self, input_dir: Union[str, Path]) -> Dict[str, bool]:
        """
        Get available storage backends for the input directory.

        This method resolves the plate root from the input directory,
        loads the OpenHCS metadata, and returns the available backends.

        Args:
            input_dir: Path to the input directory (may be plate root or subdirectory)

        Returns:
            Dictionary mapping backend names to availability (e.g., {"disk": True, "zarr": False})

        Raises:
            MetadataNotFoundError: If metadata file cannot be found or parsed
        """
        available_backends = self._metadata_field(
            input_dir, FIELDS.AVAILABLE_BACKENDS, merge=True,
        ) or {}

        if not isinstance(available_backends, dict):
            self.logger.warning(
                f"Invalid available_backends format in metadata: {available_backends}"
            )
            return {}

        return available_backends

    def _resolve_dataset_root(self, input_dir: Union[str, Path]) -> Path:
        """
        Resolve the plate root directory from an input directory.

        The input directory may be the plate root itself or a subdirectory.
        This method walks up the directory tree to find the directory containing
        the OpenHCS metadata file.

        Args:
            input_dir: Path to resolve

        Returns:
            Path to the plate root directory

        Raises:
            MetadataNotFoundError: If no metadata file is found
        """
        current_path = Path(input_dir)

        # Walk up the directory tree looking for metadata file
        for path in [current_path] + list(current_path.parents):
            metadata_file = path / self.METADATA_FILENAME
            if self.filemanager.exists(str(metadata_file), Backend.DISK.value):
                return path

        # If not found, raise an error
        raise MetadataNotFoundError(
            f"Could not find {self.METADATA_FILENAME} in {input_dir} or any parent directory"
        )

    def update_available_backends(
        self, dataset_root: Union[str, Path], available_backends: Dict[str, bool]
    ) -> None:
        """Update available storage backends in metadata and save to disk."""
        metadata_file_path = get_metadata_path(dataset_root)

        try:
            self.atomic_writer.update_available_backends(
                metadata_file_path, available_backends
            )
            self.invalidate_metadata_cache()
            self.logger.info(
                f"Updated available backends to {available_backends} in {metadata_file_path}"
            )
        except MetadataWriteError as e:
            raise ValueError(f"Failed to update available backends: {e}") from e

    def workspace_metadata_handlers(
        self,
        dataset_root: Path,
        filemanager,
        cached_workspace_handler: MetadataHandler | None,
    ) -> tuple[tuple[MetadataHandler, ...], MetadataHandler | None]:
        """An OpenHCS handler already reads the workspace metadata document directly."""
        del dataset_root, filemanager
        return (self,), cached_workspace_handler


@dataclass(frozen=True)
class OpenHCSMetadata:
    """
    Declarative OpenHCS metadata structure.

    Fail-loud: All fields are required, no defaults, no fallbacks.
    """

    microscope_handler_name: str = field(
        metadata={"subdirectory_aggregation": "consistent"}
    )
    source_filename_parser_name: str = field(
        metadata={"subdirectory_aggregation": "consistent"}
    )
    grid_dimensions: List[int]
    pixel_size: float
    image_files: List[str]
    axis_value_labels: Dict[str, Optional[Dict[str, Optional[str]]]]
    """Value labels per declared axis, keyed by its ``metadata_collection_field``."""
    available_backends: Dict[str, bool] = field(
        metadata={"subdirectory_aggregation": "merge_mapping"}
    )
    workspace_mapping: Optional[Dict[str, Any]] = field(
        default=None,
        metadata={"subdirectory_aggregation": "merge_mapping"},
    )  # Virtual path -> path string or structured backend ref
    source_metadata: Optional[Dict[str, Dict[str, str]]] = (
        None  # Virtual or real path → source metadata fields
    )
    source_projection: Optional[List[Dict[str, Any]]] = (
        None  # Typed source-plane projection records
    )
    source_diagnostics: Optional[List[Dict[str, Any]]] = (
        None  # Source-level exclusions and warnings
    )
    main: Optional[bool] = (
        None  # Indicates if this subdirectory is the primary/input subdirectory
    )
    results_dir: Optional[str] = (
        None  # Sibling directory containing analysis results for this subdirectory
    )

    @classmethod
    def consistent_subdirectory_fields(cls) -> tuple[str, ...]:
        """Fields that must agree across every subdirectory of a dataset."""
        return tuple(
            f.name
            for f in fields(cls)
            if f.metadata.get("subdirectory_aggregation") == "consistent"
        )

    @classmethod
    def merged_subdirectory_fields(cls) -> tuple[str, ...]:
        """Mapping fields merged across subdirectories of a dataset."""
        return tuple(
            f.name
            for f in fields(cls)
            if f.metadata.get("subdirectory_aggregation") == "merge_mapping"
        )

    @staticmethod
    def collection_fields() -> tuple[str, ...]:
        """Persisted value-label keys, one per declared axis."""

        return tuple(axis.metadata_collection_field for axis in AxisFamily.active().axes)

    @staticmethod
    def labels_by_field(
        values_by_axis: Mapping[type[Axis], Any],
    ) -> Dict[str, Any]:
        """Key one axis-keyed mapping by persisted collection field."""

        return {
            axis.metadata_collection_field: values_by_axis[axis]
            for axis in AxisFamily.active().axes
        }

    def labels_for(self, axis: type[Axis]) -> Optional[Dict[str, Optional[str]]]:
        return self.axis_value_labels[axis.metadata_collection_field]

    def to_document(self) -> Dict[str, Any]:
        """The persisted subdirectory record: value labels sit at top level."""

        document = asdict(self)
        document.update(document.pop("axis_value_labels"))
        return document

    @classmethod
    def from_component_value_set(
        cls,
        *,
        component_values: MetadataComponentValueSet,
        microscope_handler_name: str,
        source_filename_parser_name: str,
        grid_dimensions: List[int],
        pixel_size: float,
        image_files: List[str],
        available_backends: Dict[str, bool],
        source_diagnostics: Optional[List[Dict[str, Any]]] = None,
        main: Optional[bool] = None,
    ) -> OpenHCSMetadata:
        """Construct persisted metadata from per-axis value labels."""

        def serialized_values(
            component: type[Axis],
        ) -> Optional[Dict[str, str | None]]:
            values = component_values._component_values.value_for(component)
            return None if values is None else dict(values)

        return cls(
            microscope_handler_name=microscope_handler_name,
            source_filename_parser_name=source_filename_parser_name,
            grid_dimensions=grid_dimensions,
            pixel_size=pixel_size,
            image_files=image_files,
            axis_value_labels=cls.labels_by_field(
                {component: serialized_values(component) for component in AxisFamily.active().axes}
            ),
            available_backends=available_backends,
            source_diagnostics=source_diagnostics,
            main=main,
        )


_OPENHCS_METADATA_REQUIRED_FIELDS = (
    FIELDS.MICROSCOPE_HANDLER_NAME,
    FIELDS.SOURCE_FILENAME_PARSER_NAME,
    FIELDS.GRID_DIMENSIONS,
    FIELDS.PIXEL_SIZE,
    FIELDS.IMAGE_FILES,
    FIELDS.AVAILABLE_BACKENDS,
)


def _openhcs_metadata_from_subdirectory(
    subdirectory_name: str,
    subdirectory_data: Mapping[str, Any],
) -> OpenHCSMetadata:
    missing_fields = tuple(
        field
        for field in (*_OPENHCS_METADATA_REQUIRED_FIELDS, *OpenHCSMetadata.collection_fields())
        if field not in subdirectory_data
    )
    if missing_fields:
        raise ValueError(
            f"OpenHCS metadata subdirectory {subdirectory_name!r} is missing "
            f"required fields: {missing_fields}"
        )

    return OpenHCSMetadata(
        microscope_handler_name=str(subdirectory_data[FIELDS.MICROSCOPE_HANDLER_NAME]),
        source_filename_parser_name=str(
            subdirectory_data[FIELDS.SOURCE_FILENAME_PARSER_NAME]
        ),
        grid_dimensions=list(subdirectory_data[FIELDS.GRID_DIMENSIONS]),
        pixel_size=float(subdirectory_data[FIELDS.PIXEL_SIZE]),
        image_files=list(subdirectory_data[FIELDS.IMAGE_FILES]),
        axis_value_labels={
            field: subdirectory_data[field]
            for field in OpenHCSMetadata.collection_fields()
        },
        available_backends=dict(subdirectory_data[FIELDS.AVAILABLE_BACKENDS]),
        workspace_mapping=_optional_metadata_field(
            subdirectory_data, FIELDS.WORKSPACE_MAPPING
        ),
        source_metadata=_optional_metadata_field(
            subdirectory_data, FIELDS.SOURCE_METADATA
        ),
        source_projection=_optional_metadata_field(
            subdirectory_data, "source_projection"
        ),
        source_diagnostics=list(
            _source_diagnostics_from_subdirectory(
                subdirectory_name,
                subdirectory_data,
            )
        )
        or None,
        main=_optional_metadata_field(subdirectory_data, "main"),
        results_dir=_optional_metadata_field(subdirectory_data, "results_dir"),
    )


def _openhcs_metadata_view_entry(
    subdirectory_name: str,
    subdirectory_data: Mapping[str, Any],
) -> MetadataViewEntry:
    """Build one read-only OpenHCS metadata entry and concise summary."""

    metadata = _openhcs_metadata_from_subdirectory(
        subdirectory_name,
        subdirectory_data,
    )
    diagnostic_summary = (
        f"; source diagnostics: {len(metadata.source_diagnostics)}"
        if metadata.source_diagnostics
        else ""
    )
    return MetadataViewEntry(
        name=subdirectory_name,
        object_instance=metadata,
        summary=(
            f"Image files: {len(metadata.image_files)} (hidden)" f"{diagnostic_summary}"
        ),
    )


def _source_diagnostics_from_subdirectory(
    subdirectory_name: str,
    subdirectory_data: Mapping[str, Any],
) -> tuple[Dict[str, Any], ...]:
    """Validate and project optional structured source diagnostics."""

    if FIELDS.SOURCE_DIAGNOSTICS not in subdirectory_data:
        return ()
    diagnostics = subdirectory_data[FIELDS.SOURCE_DIAGNOSTICS]
    if not isinstance(diagnostics, list):
        raise TypeError(
            f"OpenHCS metadata subdirectory {subdirectory_name!r} field "
            f"{FIELDS.SOURCE_DIAGNOSTICS!r} must be a list."
        )
    projected: list[Dict[str, Any]] = []
    for diagnostic_index, diagnostic in enumerate(diagnostics):
        if not isinstance(diagnostic, Mapping):
            raise TypeError(
                f"OpenHCS metadata subdirectory {subdirectory_name!r} source "
                f"diagnostic {diagnostic_index} must be an object."
            )
        projected.append(dict(diagnostic))
    return tuple(projected)


def _optional_metadata_field(
    metadata: Mapping[str, Any],
    field: str,
) -> Any | None:
    if field in metadata:
        return metadata[field]
    return None


@dataclass(frozen=True)
class OpenHCSMetadataGenerationRequest:
    """Request for writing one OpenHCS metadata subdirectory."""

    context: ExecutingContext
    output_dir: str
    write_backend: str
    is_main: bool
    sub_dir: str
    results_dir: Optional[str] = None
    grid_dimensions: tuple[int, int] | None = None
    pixel_size: float | None = None

    def for_request_extract_metadata_from_disk_state(self, context, handler):
        """Handle request presence for OpenHCSMetadataGenerator._extract_metadata_from_disk_state."""
        if self.grid_dimensions is None:
            grid_dimensions = handler.metadata_handler.get_metadata_grid_dimensions(context.input_dir)
            pixel_size = handler.metadata_handler.get_metadata_pixel_size(context.input_dir)
        else:
            grid_dimensions = self.grid_dimensions
            pixel_size = self.pixel_size
        return (grid_dimensions, pixel_size)


class OpenHCSMetadataGenerator(OpenHCSMetadataBase):
    """
    Generator for OpenHCS metadata files.

    Handles creation of openhcs_metadata.json files for processed plates,
    extracting information from processing context and output directories.

    Design principle: Generate metadata that accurately reflects what exists on disk
    after processing, not what was originally intended or what the source contained.
    """

    def __init__(self, filemanager: FileManager):
        """
        Initialize the metadata generator.

        Args:
            filemanager: FileManager instance for file operations
        """
        super().__init__(filemanager)

    def create_metadata(
        self,
        context: ExecutingContext,
        output_dir: str,
        write_backend: str,
        is_main: bool = False,
        dataset_root: str = None,
        sub_dir: str = None,
        results_dir: str = None,
        skip_if_complete: bool = False,
        allow_none_override: bool = False,
        grid_dimensions: tuple[int, int] | None = None,
        pixel_size: float | None = None,
    ) -> None:
        """Create or update subdirectory-keyed OpenHCS metadata file.

        Args:
            skip_if_complete: If True, skip update if the record already has every axis's value labels
            allow_none_override: If True, None values override existing fields;
                               if False (default), None values are filtered out to preserve existing fields
        """
        dataset_root_path = Path(dataset_root)
        metadata_path = get_metadata_path(dataset_root_path)
        if (grid_dimensions is None) != (pixel_size is None):
            raise ValueError(
                "Explicit metadata generation requires both grid_dimensions "
                "and pixel_size."
            )

        # Check if metadata already complete (if requested)
        if skip_if_complete and metadata_path.exists():
            import json

            with open(metadata_path, "r") as f:
                existing = json.load(f)

            subdir_data = existing.get(FIELDS.SUBDIRECTORIES, {}).get(sub_dir, {})
            if all(
                field in subdir_data for field in OpenHCSMetadata.collection_fields()
            ):
                self.logger.debug(f"Metadata for {sub_dir} already complete, skipping")
                return

        # Extract metadata from current state
        current_metadata = self._extract_metadata_from_disk_state(
            OpenHCSMetadataGenerationRequest(
                context=context,
                output_dir=output_dir,
                write_backend=write_backend,
                is_main=is_main,
                sub_dir=sub_dir,
                results_dir=results_dir,
                grid_dimensions=grid_dimensions,
                pixel_size=pixel_size,
            )
        )
        metadata_dict = current_metadata.to_document()

        # Filter None values unless override allowed
        if not allow_none_override:
            metadata_dict = {k: v for k, v in metadata_dict.items() if v is not None}

        self.atomic_writer.merge_subdirectory_metadata(
            metadata_path, {sub_dir: metadata_dict}
        )

    def _extract_metadata_from_disk_state(
        self,
        request: OpenHCSMetadataGenerationRequest,
    ) -> OpenHCSMetadata:
        """Extract metadata reflecting current disk state after processing.

        CRITICAL: Extracts axis value labels
        by parsing actual filenames in output_dir, NOT from the original input metadata cache.
        This ensures metadata accurately reflects what was actually written, not what was in the input.

        For example, if processing filters to only channels 1-2, the metadata will show only those channels.
        """
        context = request.context
        handler = context.microscope_handler

        context.require_metadata_cache()

        actual_files = self.filemanager.list_image_files(
            request.output_dir,
            request.write_backend,
        )
        relative_files = [f"{request.sub_dir}/{Path(f).name}" for f in actual_files]

        # Calculate relative results directory path (relative to plate root)
        # Example: "images_results" for images subdirectory
        relative_results_dir = None
        if request.results_dir:
            results_path = Path(request.results_dir)
            relative_results_dir = (
                results_path.name
            )  # Just the directory name, not full path

        grid_dimensions, pixel_size = request.for_request_extract_metadata_from_disk_state(context, handler)

        # CRITICAL: Extract component metadata from actual output files by parsing filenames
        # This ensures metadata reflects what was actually written, not the original input
        component_metadata = self._extract_component_metadata_from_files(
            actual_files, handler.parser
        )

        # Merge extracted component keys with display names from original metadata cache
        # This preserves display names (e.g., "tl-20") while using actual output components
        merged_metadata = self._merge_component_metadata(
            component_metadata, context.metadata_cache
        )

        return OpenHCSMetadata(
            microscope_handler_name=handler.source_name,
            source_filename_parser_name=handler.parser.__class__.__name__,
            grid_dimensions=grid_dimensions,
            pixel_size=pixel_size,
            image_files=relative_files,
            axis_value_labels=OpenHCSMetadata.labels_by_field(merged_metadata),
            available_backends={request.write_backend: True},
            workspace_mapping=None,  # Preserve existing - filtered out by create_metadata()
            main=request.is_main if request.is_main else None,
            results_dir=relative_results_dir,
        )

    def _extract_component_metadata_from_files(
        self, file_paths: list, parser
    ) -> Dict[type[Axis], Optional[Dict[str, Optional[str]]]]:
        """
        Extract component metadata by parsing actual filenames.

        Args:
            file_paths: List of image file paths (guaranteed properly formed)
            parser: FilenameParser instance

        Returns:
            Dict mapping each axis to its component metadata (key -> display_name)

        """
        result = {component: {} for component in AxisFamily.active().axes}

        for file_path in file_paths:
            filename = Path(file_path).name
            parsed = parser.parse_filename(filename)
            if parsed is None:
                continue

            # Extract each component from the parsed filename
            for component in AxisFamily.active().axes:
                parsed_value = parsed.value_for(component)
                if parsed_value is not None:
                    component_value = str(parsed_value)
                    # Store with None as display name (will be merged with original metadata display names)
                    if component_value not in result[component]:
                        result[component][component_value] = None

        # Convert empty dicts to None (no metadata for that component)
        return {
            component: metadata_dict if metadata_dict else None
            for component, metadata_dict in result.items()
        }

    def _merge_component_metadata(
        self,
        extracted: Dict[type[Axis], Optional[Dict[str, Optional[str]]]],
        cache: Dict[type[Axis], Optional[Dict[str, Optional[str]]]],
    ) -> Dict[type[Axis], Optional[Dict[str, Optional[str]]]]:
        """
        Merge extracted component keys with display names from original metadata cache.

        For each component:
        - Use extracted keys (what actually exists in output)
        - Preserve display names from cache (e.g., "tl-20" for channel "1")
        - If no display name in cache, use None

        Args:
            extracted: Component metadata extracted from output filenames
            cache: Original metadata cache with display names

        Returns:
            Merged metadata with actual components and preserved display names
        """
        result = {}
        for component in AxisFamily.active().axes:
            extracted_dict = extracted.get(component)
            cache_dict = cache.get(component)

            if extracted_dict is None:
                result[component] = None
            else:
                # For each extracted key, get display name from cache if available
                merged = {}
                for key in extracted_dict.keys():
                    display_name = cache_dict.get(key) if cache_dict else None
                    merged[key] = display_name

                result[component] = merged if merged else None

        return result


def build_metadata_view_document(
    handler: MetadataHandler,
    dataset_root: object,
    microscope_handler: object,
) -> MetadataViewDocument:
    """Build a metadata view document from a handler and microscope handler."""

    component_values = handler.component_value_set(dataset_root)
    grid_dims = handler.get_metadata_grid_dimensions(dataset_root)
    pixel_size = handler.get_metadata_pixel_size(dataset_root)
    image_files = handler.get_image_files(dataset_root)

    parser = microscope_handler.parser
    if parser is None:
        raise ValueError(
            f"{microscope_handler.__class__.__name__} cannot build metadata view without a parser."
        )

    metadata = OpenHCSMetadata.from_component_value_set(
        component_values=component_values,
        microscope_handler_name=microscope_handler.source_name,
        source_filename_parser_name=parser.__class__.__name__,
        grid_dimensions=list(grid_dims),
        pixel_size=pixel_size,
        image_files=image_files,
        available_backends={"disk": True},
        source_diagnostics=[
            dict(diagnostic) for diagnostic in handler.source_diagnostics(dataset_root)
        ]
        or None,
        main=None,
    )
    title = f"Metadata - {microscope_handler.source_name}"
    return MetadataViewDocument(
        title=title,
        entries=(
            MetadataViewEntry(
                name=microscope_handler.source_name,
                object_instance=metadata,
                summary=f"Image files: {len(metadata.image_files)} (hidden)",
            ),
        ),
    )
