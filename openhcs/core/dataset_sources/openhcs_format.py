"""
The openhcsdata format: the kernel's own dataset source, reader and writer.

This module provides the OpenHCSDatasetSource, which reads datasets
that have been pre-processed and standardized into the OpenHCS format.
The metadata for such plates is defined in an 'openhcs_metadata.json' file.
"""
from __future__ import annotations


import logging
from pathlib import Path
from typing import (
    List,
    Mapping,
    Optional,
    Union,
)

from openhcs.constants.constants import Backend
from openhcs.core.dataset_sources.openhcs_metadata import OpenHCSMetadataHandler
from polystore.filemanager import FileManager
from openhcs.core.io.virtual_workspace_metadata import AtomicMetadataWriter
from openhcs.core.dataset_sources.interfaces import MetadataHandler
from openhcs.core.io.virtual_workspace_metadata_schema import (
    FIELDS,
    OpenHCSMetadataSubdirectories,
    get_metadata_path,
)
from openhcs.core.io.virtual_workspace_source_entries import VirtualWorkspaceSourceProjectionEntries


logger = logging.getLogger(__name__)


def _get_available_filename_parsers():
    """Return registered source filename parsers keyed by nominal class name."""

    return {
        parser_type.__name__: parser_type
        for parser_type in FilenameParser.__registry__.values()
    }


MetadataHandler.register_workspace_metadata_handler_type(OpenHCSMetadataHandler)


from openhcs.core.dataset_sources.source import (
    DatasetSource,
    PreparedWorkspaceSource,
)
from openhcs.core.dataset_sources.interfaces import FilenameParser
from openhcs.core.config.pipeline_config import source_bindings_defaults_to_base
from openhcs.core.source.source_workspace_projection_cache import WorkspaceSourceProjections
from dataclasses import replace
from pathlib import PurePosixPath
from openhcs.core.source.source_projection import SourceProjectionMetadataSerializer, SourceProjectionSet
from openhcs.core.context.processing_context import ExecutingContext


class OpenHCSDatasetSource(PreparedWorkspaceSource, DatasetSource):
    """
    DatasetSource for OpenHCS pre-processed format.

    This handler reads plates that have been standardized, with metadata
    provided in an 'openhcs_metadata.json' file. It dynamically loads the
    appropriate FilenameParser based on the metadata.
    """

    # Class attributes for automatic registration
    source_name = "openhcsdata"
    metadata_handler_class = OpenHCSMetadataHandler

    @classmethod
    def create(
        cls, *, filemanager: FileManager, pattern_format: Optional[str] = None,
        source_bindings_config=None,
    ) -> OpenHCSDatasetSource:
        """Keep the prepared source while applying the declared source bindings."""

        handler = super().create(
            filemanager=filemanager, pattern_format=pattern_format,
            source_bindings_config=source_bindings_config,
        )
        handler._source_bindings_config = (
            None if source_bindings_config is None
            else source_bindings_defaults_to_base(source_bindings_config)
        )
        return handler

    def source_bindings_still_required(self):
        """Expose the original prepared-workspace declaration to runtime readers."""
        return self._source_bindings_config


    @classmethod
    def source_selection_guidance(cls) -> str:
        """Explain when OpenHCS workspace metadata describes the dataset."""

        return (
            "Use for a workspace already prepared by OpenHCS and carrying its "
            "metadata document. The recorded workspace metadata, not raw vendor "
            "filename resemblance, owns parser and backend selection."
        )

    def __init__(self, filemanager: FileManager, pattern_format: Optional[str] = None):
        """
        Initialize the OpenHCSDatasetSource.

        Args:
            filemanager: FileManager instance for file operations.
            pattern_format: Optional pattern format string, passed to dynamically loaded parser.
        """
        self.filemanager = filemanager
        self.metadata_handler = OpenHCSMetadataHandler(filemanager)
        self._parser: Optional[FilenameParser] = None
        self.dataset_root: Optional[Path] = (
            None  # Will be set by factory or post_workspace
        )
        self.pattern_format = pattern_format  # Store for parser instantiation
        self._source_bindings_config = None

        # Initialize super with a None parser. The actual parser is loaded dynamically.
        # The `parser` property will handle on-demand loading.
        super().__init__(parser=None, metadata_handler=self.metadata_handler)

    def _load_and_get_parser(self) -> FilenameParser:
        """
        Ensures the dynamic filename parser is loaded based on metadata from dataset_root.
        This method requires self.dataset_root to be set.
        """
        if self._parser is None:
            if self.dataset_root is None:
                raise RuntimeError(
                    "OpenHCSHandler: dataset_root not set. Cannot determine and load the source filename parser."
                )

            parser_name = self.metadata_handler.get_source_filename_parser_name(
                self.dataset_root
            )
            available_parsers = _get_available_filename_parsers()
            ParserClass = available_parsers.get(parser_name)

            if not ParserClass:
                raise ValueError(
                    f"Unknown or unsupported filename parser '{parser_name}' specified in "
                    f"{OpenHCSMetadataHandler.METADATA_FILENAME} for plate {self.dataset_root}. "
                    f"Available parsers: {list(available_parsers.keys())}"
                )

            try:
                # Attempt to instantiate with filemanager and pattern_format
                self._parser = ParserClass(
                    filemanager=self.filemanager, pattern_format=self.pattern_format
                )
                logger.info(
                    f"OpenHCSHandler for plate {self.dataset_root} loaded source filename parser: {parser_name} with filemanager and pattern_format."
                )
            except TypeError:
                try:
                    # Attempt with filemanager only
                    self._parser = ParserClass(filemanager=self.filemanager)
                    logger.info(
                        f"OpenHCSHandler for plate {self.dataset_root} loaded source filename parser: {parser_name} with filemanager."
                    )
                except TypeError:
                    # Attempt with default constructor
                    self._parser = ParserClass()
                    logger.info(
                        f"OpenHCSHandler for plate {self.dataset_root} loaded source filename parser: {parser_name} with default constructor."
                    )

        return self._parser

    @property
    def parser(self) -> FilenameParser:
        """
        Provides the dynamically loaded FilenameParser.
        The actual parser is determined from the 'openhcs_metadata.json' file.
        Requires `self.dataset_root` to be set prior to first access.
        """
        # If dataset_root is not set here, it means it wasn't set by the factory
        # nor by a method like post_workspace before parser access.
        if self.dataset_root is None:
            # This situation should ideally be avoided by ensuring dataset_root is set appropriately.
            raise RuntimeError(
                "OpenHCSHandler: dataset_root must be set before accessing the parser property."
            )

        return self._load_and_get_parser()

    @parser.setter
    def parser(self, value: Optional[FilenameParser]):
        """
        Allows setting the parser instance. Used by base class __init__ if it attempts to set it,
        though our dynamic loading means we primarily manage it internally.
        """
        # If the base class __init__ tries to set it (e.g. to None as we passed),
        # this setter will be called. We want our dynamic loading to take precedence.
        # If an actual parser is passed, we could use it, but it would override dynamic logic.
        # For now, if None is passed (from our super call), _parser remains None until dynamically loaded.
        # If a specific parser is passed, it will be set.
        logger.debug(
            "OpenHCSDatasetSource.parser set to: %s",
            type(value).__name__,
        )
        self._parser = value

    @property
    def root_dir(self) -> str:
        """
        Root directory for OpenHCS is determined from metadata.

        OpenHCS plates can have multiple subdirectories (e.g., "zarr", "images", ".").
        The root_dir is determined dynamically from the main subdirectory in metadata.
        This property returns a placeholder - actual root_dir is determined at runtime.
        """
        # This is determined dynamically from metadata in initialize_workspace
        # Return empty string as placeholder (not used for virtual workspace)
        return ""


    @property
    def compatible_backends(self) -> List[Backend]:
        """
        OpenHCS is compatible with ZARR (preferred) and DISK (fallback) backends.

        ZARR: Advanced chunked storage for large datasets (preferred)
        DISK: Standard file operations for compatibility (fallback)
        """
        return [Backend.ZARR, Backend.DISK]

    def available_backends(self, dataset_root: Union[str, Path]) -> List[Backend]:
        """
        Get available storage backends for OpenHCS plates.

        OpenHCS plates can support multiple backends based on what actually exists on disk.
        This method checks the metadata to see what backends are actually available.
        """
        try:
            # Get available backends from metadata as Dict[str, bool]
            available_backends_dict = self.metadata_handler.backend_availability(
                dataset_root
            )

            # Convert to List[Backend] by filtering compatible backends that are available
            available_backends = []
            for backend_enum in self.compatible_backends:
                backend_name = backend_enum.value
                if available_backends_dict.get(backend_name, False):
                    available_backends.append(backend_enum)

            # If no backends are available from metadata, fall back to compatible backends
            # This handles cases where metadata might not have the available_backends field
            if not available_backends:
                logger.warning(
                    f"No available backends found in metadata for {dataset_root}, using all compatible backends"
                )
                return self.compatible_backends

            return available_backends

        except (OSError, LookupError, RuntimeError, TypeError, ValueError) as e:
            logger.warning(
                f"Failed to get available backends from metadata for {dataset_root}: {e}"
            )
            # Fall back to all compatible backends if metadata reading fails
            return self.compatible_backends

    def get_primary_backend(
        self, dataset_root: Union[str, Path], filemanager: FileManager
    ) -> str:
        """
        Get the primary backend name for OpenHCS plates.

        Uses metadata-based detection to determine the primary backend.
        Preference hierarchy: zarr > virtual_workspace > disk
        Registers virtual_workspace backend if needed.

        Args:
            dataset_root: Input directory (may be subdirectory like zarr/)
            filemanager: FileManager instance for backend registration
        """
        # dataset_root must be set before calling this method
        if self.dataset_root is None:
            raise RuntimeError(
                "OpenHCSHandler.determine_backend_preference: dataset_root not set. "
                "Call determine_input_dir() or post_workspace() first."
            )

        available_backends_dict = self.metadata_handler.backend_availability(
            self.dataset_root
        )

        # Preference hierarchy: zarr > virtual_workspace > disk
        # 1. Prefer zarr if available (best performance for large datasets)
        if "zarr" in available_backends_dict and available_backends_dict["zarr"]:
            return "zarr"

        # 2. A declared workspace mapping means the virtual workspace serves reads.
        subdir_metadata = self.metadata_handler.workspace_mapping_metadata(
            self.dataset_root
        )
        if subdir_metadata is not None:
            self._register_declared_workspace_backends(
                self.dataset_root,
                subdir_metadata,
                filemanager,
            )
            return Backend.VIRTUAL_WORKSPACE.value

        # 3. Fall back to first available backend (usually disk)
        return next(iter(available_backends_dict.keys()))

    def initialize_workspace(self, dataset_root: Path, filemanager: FileManager) -> Path:
        """
        OpenHCS format doesn't need workspace - determines the correct input subdirectory from metadata.

        Args:
            dataset_root: Path to the original plate directory
            filemanager: FileManager instance for file operations

        Returns:
            Path to the main subdirectory containing input images (e.g., dataset_root/images)
        """
        logger.info(
            "OpenHCS format: Determining input subdirectory from metadata in %s",
            dataset_root,
        )

        metadata_root = self.metadata_handler._resolve_dataset_root(dataset_root)

        # The caller's declared projection selects facts; storage stays root-relative.
        self.dataset_root = dataset_root
        if self._source_bindings_config is not None:

            projection = WorkspaceSourceProjections.from_dataset_metadata(
                dataset_root=dataset_root,
                metadata_handler=self.metadata_handler,
                filemanager=filemanager,
                source_bindings=self._source_bindings_config,
            ).projection_if_available()
            if projection is None and self._source_bindings_config.source_filter_declarations:
                raise ValueError("Prepared source filtering requires a typed workspace projection.")
        logger.debug("OpenHCSHandler: dataset_root set to %s", self.dataset_root)

        # Determine the main subdirectory from metadata - fail-loud on errors
        main_subdir = self.metadata_handler.determine_main_subdirectory(dataset_root)
        input_dir = metadata_root / main_subdir

        # Check if workspace_mapping exists in metadata - if so, register virtual workspace backend
        subdir_metadata = self._main_subdirectory_metadata(dataset_root)

        if subdir_metadata.get("workspace_mapping"):
            self._register_declared_workspace_backends(
                metadata_root,
                subdir_metadata,
                filemanager,
            )

        # Verify the subdirectory exists - fail-loud if missing
        if not filemanager.is_dir(str(input_dir), Backend.DISK.value):
            raise FileNotFoundError(
                f"Main subdirectory '{main_subdir}' does not exist at {input_dir}. "
                f"Expected directory structure: {metadata_root}/{main_subdir}/"
            )

        logger.info(
            f"OpenHCS input directory determined: {input_dir} "
            f"(subdirectory: {main_subdir})"
        )
        return input_dir

    def _main_subdirectory_metadata(
        self,
        dataset_root: Path,
    ) -> Mapping[str, object]:
        metadata = self.metadata_handler.source_workspace_metadata_document(dataset_root)
        if not isinstance(metadata, Mapping):
            raise ValueError("OpenHCS source-workspace metadata must be a mapping.")
        subdirectories = metadata.get(FIELDS.SUBDIRECTORIES)
        if not isinstance(subdirectories, Mapping):
            raise ValueError(
                f"OpenHCS metadata missing required {FIELDS.SUBDIRECTORIES!r} mapping."
            )
        main_subdir = self.metadata_handler.determine_main_subdirectory(dataset_root)
        subdir_metadata = subdirectories.get(main_subdir)
        if not isinstance(subdir_metadata, Mapping):
            raise ValueError(
                f"OpenHCS metadata missing required subdirectory {main_subdir!r}."
            )
        return subdir_metadata

    def _register_declared_workspace_backends(
        self,
        dataset_root: Path,
        subdir_metadata: Mapping[str, object],
        filemanager: FileManager,
    ) -> None:
        source_handler_name = str(subdir_metadata[FIELDS.MICROSCOPE_HANDLER_NAME])
        source_handler_type = DatasetSource.__registry__.get(source_handler_name)
        if source_handler_type is None:
            raise ValueError(
                "OpenHCS metadata declares unknown workspace handler "
                f"{source_handler_name!r}."
            )
        source_handler_type.register_workspace_backends(
            self.metadata_handler.source_workspace_root(dataset_root),
            filemanager,
        )

    @classmethod
    def register_workspace_backends(
        cls, dataset_root: Union[str, Path], filemanager: FileManager,
    ) -> None:
        """Register storage at its metadata root, not the selected projection child."""
        workspace_root = OpenHCSMetadataHandler(filemanager).source_workspace_root(dataset_root)
        super().register_workspace_backends(workspace_root, filemanager)

    def post_workspace(
        self,
        dataset_root: Union[str, Path],
        filemanager: FileManager,
        skip_preparation: bool = False,
    ) -> Path:
        """
        Hook called after virtual workspace mapping creation.
        For OpenHCS, this ensures the dataset_root is set (if not already) which allows
        the parser to be loaded using this dataset_root. It then calls the base
        implementation which handles filename normalization using the loaded parser.
        """
        current_dataset_root = Path(dataset_root)
        if self.dataset_root is None:
            logger.info(
                f"OpenHCSHandler.post_workspace: Setting dataset_root to {current_dataset_root}."
            )
            self.dataset_root = current_dataset_root
            self._parser = None  # Reset parser if dataset_root changes or is set for the first time
        elif self.dataset_root != current_dataset_root:
            logger.warning(
                f"OpenHCSHandler.post_workspace: dataset_root was {self.dataset_root}, "
                f"now processing {current_dataset_root}. Re-initializing parser."
            )
            self.dataset_root = current_dataset_root
            self._parser = None  # Force re-initialization for the new path

        # Accessing self.parser here will trigger _load_and_get_parser() if not already loaded
        _ = self.parser

        logger.info(
            f"OpenHCSHandler (plate: {self.dataset_root}): Files are expected to be pre-normalized. "
            "Superclass post_workspace will run with the dynamically loaded parser."
        )
        return super().post_workspace(dataset_root, filemanager, skip_preparation)

    # The following methods from DatasetSource delegate to `self.parser`.
    # The `parser` property will ensure the correct, dynamically loaded parser is used.
    # No explicit override is needed for them unless special behavior for OpenHCS is required
    # beyond what the dynamically loaded original parser provides.
    # - parse_filename(self, filename: str)
    # - construct_filename(self, well: str, ...)
    # - auto_detect_patterns(self, folder_path: Union[str, Path], ...)
    # - path_list_from_pattern(self, directory: Union[str, Path], ...)

    # Metadata handling methods are delegated to `self.metadata_handler` by the base class.
    # - find_metadata_file(self, dataset_root: Union[str, Path])
    # - get_grid_dimensions(self, dataset_root: Union[str, Path])
    # - get_pixel_size(self, dataset_root: Union[str, Path])
    # These will use our OpenHCSMetadataHandler correctly.

def update_metadata_for_zarr_conversion(
    dataset_root: Path,
    original_subdir: str,
    zarr_subdir: str | None,
    context: ExecutingContext,
) -> None:
    """Update OpenHCS metadata after a Zarr input conversion."""
    from openhcs.core.dataset_sources.openhcs_format import (
        OpenHCSMetadataGenerator,
        OpenHCSMetadataHandler,
    )

    metadata_path = get_metadata_path(dataset_root)
    writer = AtomicMetadataWriter()

    if zarr_subdir:
        zarr_dir = dataset_root / zarr_subdir
        metadata_handler = OpenHCSMetadataHandler(context.filemanager)
        metadata_document = metadata_handler.load_metadata_document(dataset_root)
        subdirectories = dict(OpenHCSMetadataSubdirectories(metadata_document).items())
        if original_subdir not in subdirectories:
            raise ValueError(
                "Zarr conversion metadata is missing original subdirectory "
                f"{original_subdir!r}."
            )
        source_dir = dataset_root / original_subdir
        grid_dimensions = metadata_handler.get_metadata_grid_dimensions(source_dir)
        pixel_size = metadata_handler.get_metadata_pixel_size(source_dir)
        source_projections = VirtualWorkspaceSourceProjectionEntries.from_subdirectory(
            subdirectories[original_subdir]
        )
        if source_projections.entries:
            from polystore.virtual_workspace import SourcePixelRef


            materialized_projections = []
            for output_path in context.filemanager.list_image_files(
                str(zarr_dir), Backend.ZARR.value
            ):
                try:
                    store_path = PurePosixPath(
                        Path(output_path).relative_to(zarr_dir).as_posix()
                    )
                except ValueError as exc:
                    raise ValueError(
                        "Zarr conversion output lies outside its declared store: "
                        f"{output_path!r}."
                    ) from exc
                # Conversion mirrors the source subdirectory's layout inside the
                # store, while virtual paths are plate-relative.
                source_virtual_text = str(PurePosixPath(original_subdir) / store_path)
                if source_virtual_text not in source_projections.entries:
                    raise ValueError(
                        "Zarr conversion output has no declared source projection: "
                        f"{source_virtual_text!r}."
                    )
                materialized_path = str(PurePosixPath(zarr_subdir) / store_path)
                materialized_projections.append(
                    replace(
                        source_projections.entries[source_virtual_text],
                        ref=SourcePixelRef(
                            backend=Backend.ZARR.value,
                            backend_address=materialized_path,
                        ),
                    )
                )
            if not materialized_projections:
                raise ValueError(
                    f"Zarr conversion produced no image planes in {zarr_dir}."
                )
            zarr_metadata = SourceProjectionMetadataSerializer(
                parser=context.microscope_handler.parser,
                path_prefix=zarr_subdir,
            ).metadata_dict(
                SourceProjectionSet(tuple(materialized_projections)),
                microscope_handler_name=context.microscope_handler.source_name,
                source_filename_parser_name=type(
                    context.microscope_handler.parser
                ).__name__,
                grid_dimensions=list(grid_dimensions),
                pixel_size=pixel_size,
                available_backends={Backend.ZARR.value: True},
                main=True,
            )
            writer.merge_subdirectory_metadata(
                metadata_path,
                {
                    zarr_subdir: zarr_metadata,
                    original_subdir: {"main": False},
                },
            )
        else:
            OpenHCSMetadataGenerator(context.filemanager).create_metadata(
                context,
                str(zarr_dir),
                Backend.ZARR.value,
                is_main=True,
                dataset_root=str(dataset_root),
                sub_dir=zarr_subdir,
                grid_dimensions=grid_dimensions,
                pixel_size=pixel_size,
            )
            writer.merge_subdirectory_metadata(
                metadata_path, {original_subdir: {"main": False}}
            )
        logger.info(
            "Ensured complete metadata for %s, set %s main=false",
            zarr_subdir,
            original_subdir,
        )
        return

    writer.merge_subdirectory_metadata(
        metadata_path,
        {original_subdir: {"available_backends": {Backend.ZARR.value: True}}},
    )
    logger.info("Updated metadata: %s now has zarr backend", original_subdir)



