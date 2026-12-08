"""Typed OpenHCS virtual-workspace metadata carriers."""

from __future__ import annotations

import json
import logging
from collections.abc import Iterable, Mapping, Sequence
from pathlib import Path
from types import MappingProxyType
from typing import Any, Callable

from polystore.atomic import (
    LOCK_CONFIG,
    FileLockError,
    atomic_update_json,
    atomic_write_json,
    file_lock,
)

from openhcs.core.io.virtual_workspace_metadata_schema import (
    FIELDS,
    METADATA_CONFIG,
    MetadataWriteError,
    OpenHCSMetadataSubdirectories,
)
from openhcs.core.io.virtual_workspace_source_entries import VirtualWorkspaceSourceProjectionEntries
from openhcs.core.source.source_projection_set import (
    SourceProjectionMetadataSerializer,
    SourceProjectionSet,
)
from openhcs.core.source.source_tile_geometry import SourceTileLayout
from openhcs.core.source.source_projection import SourceProjection
from openhcs.core.source.source_voxel_spacing import SourceVoxelSpacing


class AtomicMetadataWriter:
    """Atomically update subdirectory-keyed OpenHCS metadata."""

    def __init__(self, timeout: float = METADATA_CONFIG.DEFAULT_TIMEOUT):
        self.timeout = timeout
        self.logger = logging.getLogger(__name__)

    def update_available_backends(
        self,
        metadata_path: str | Path,
        available_backends: dict[str, bool],
    ) -> None:
        file_path = Path(metadata_path)
        try:
            with file_lock(LOCK_CONFIG.lock_path(file_path), timeout=self.timeout):
                if not file_path.exists():
                    raise MetadataWriteError(
                        "Cannot update backends: metadata file does not exist"
                    )
                data = json.loads(file_path.read_text(encoding="utf-8"))
                data[METADATA_CONFIG.AVAILABLE_BACKENDS_KEY] = available_backends
                atomic_write_json(file_path, data)
        except FileLockError as exc:
            raise MetadataWriteError(f"Failed to update metadata: {exc}") from exc

    def merge_subdirectory_metadata(
        self,
        metadata_path: str | Path,
        subdirectory_updates: dict[str, dict[str, Any]],
    ) -> None:
        def update(data: dict[str, Any] | None) -> dict[str, Any]:
            data = self._ensure_subdirectories_structure(data)
            subdirectories = data[METADATA_CONFIG.SUBDIRECTORIES_KEY]
            for subdirectory_name, fields in subdirectory_updates.items():
                subdirectory = subdirectories.setdefault(subdirectory_name, {})
                for key, value in fields.items():
                    if key == METADATA_CONFIG.AVAILABLE_BACKENDS_KEY and isinstance(
                        value, dict
                    ):
                        subdirectory[key] = {
                            **subdirectory.get(key, {}),
                            **value,
                        }
                    else:
                        subdirectory[key] = value
                self._update_projection_geometry(
                    subdirectory,
                    VirtualWorkspaceSourceProjectionEntries.from_subdirectory(
                        subdirectory
                    ).entries.values(),
                )
            return data

        self._execute_update(
            metadata_path,
            update,
            {METADATA_CONFIG.SUBDIRECTORIES_KEY: {}},
        )

    def replace_subdirectory_metadata(
        self,
        metadata_path: str | Path,
        subdirectory_name: str,
        subdirectory_metadata: dict[str, Any],
    ) -> None:
        def update(data: dict[str, Any] | None) -> dict[str, Any]:
            data = self._ensure_subdirectories_structure(data)
            data[METADATA_CONFIG.SUBDIRECTORIES_KEY][subdirectory_name] = dict(
                subdirectory_metadata
            )
            return data

        self._execute_update(
            metadata_path,
            update,
            {METADATA_CONFIG.SUBDIRECTORIES_KEY: {}},
        )

    def publish_source_projection_metadata(
        self,
        metadata_path: str | Path,
        subdirectory_name: str,
        projection_entries: VirtualWorkspaceSourceProjectionEntries | None,
        *,
        serializer: SourceProjectionMetadataSerializer,
        saved_image_paths: Sequence[str],
        microscope_handler_name: str,
        source_filename_parser_name: str,
        component_labels: Mapping[type[Axis], Mapping[str, str | None] | None],
        backend: str,
        is_main: bool,
        results_dir: str | None,
        metadata_document: dict[str, Any] | None = None,
        accepted_entries: VirtualWorkspaceSourceProjectionEntries | None = None,
    ) -> VirtualWorkspaceSourceProjectionEntries:
        """Publish saved inventory from retained addresses, never generated names.

        Final reconciliation uses the same durable typed projections after step
        memory has been released. Missing producer records fail rather than
        inventing coordinates from filenames or the input label cache.
        """
        saved_paths = tuple(saved_image_paths)
        published_entries = None

        def update(data):
            nonlocal published_entries
            data = self._ensure_subdirectories_structure(data)
            subdirectory = data[METADATA_CONFIG.SUBDIRECTORIES_KEY].setdefault(
                subdirectory_name, {}
            )
            published_entries = (
                VirtualWorkspaceSourceProjectionEntries(MappingProxyType({}))
                if projection_entries is None else projection_entries
            ).publish_into_subdirectory(
                subdirectory,
                saved_image_paths=saved_paths,
                reconcile_directory=(
                    subdirectory_name if projection_entries is None else None
                ),
                accepted_entries=accepted_entries,
            )
            entries = published_entries.entries
            # Concurrent axes may persist their pixels before publishing their
            # own producer records. A step publishes known saved addresses only;
            # completed-plate reconciliation requires the entire saved inventory.
            published_paths = tuple(path for path in saved_paths if path in entries)
            if published_paths:
                projections = SourceProjectionSet(
                    tuple(entries[path] for path in published_paths)
                )
                subdirectory.update(
                    serializer.component_metadata(projections, labels=component_labels)
                )
            subdirectory[FIELDS.IMAGE_FILES] = list(published_paths)
            subdirectory[FIELDS.MICROSCOPE_HANDLER_NAME] = microscope_handler_name
            subdirectory[FIELDS.SOURCE_FILENAME_PARSER_NAME] = (
                source_filename_parser_name
            )
            subdirectory[FIELDS.AVAILABLE_BACKENDS] = {
                **subdirectory.get(FIELDS.AVAILABLE_BACKENDS, {}),
                backend: True,
            }
            if is_main:
                subdirectory[serializer.MAIN_FIELD] = True
            if results_dir is not None:
                subdirectory[serializer.RESULTS_DIR_FIELD] = results_dir
            self._update_projection_geometry(
                subdirectory,
                entries.values(),
            )
            return data

        if metadata_document is None:
            self._execute_update(
                metadata_path,
                update,
                {METADATA_CONFIG.SUBDIRECTORIES_KEY: {}},
            )
        else:
            update(metadata_document)
        return published_entries

    def reconcile_completed_dataset(
        self,
        metadata_path: str | Path,
        target_contexts: Mapping[OpenHCSMetadataTarget, ExecutingContext],
        *,
        produced_entries_by_target: Mapping[
            OpenHCSMetadataTarget, VirtualWorkspaceSourceProjectionEntries
        ] = MappingProxyType({}),
    ) -> None:
        """Admit and reconcile all targets from one locked plate document."""
        if not produced_entries_by_target and not Path(metadata_path).is_file() and not any(
            target.contains_outputs(context)
            for target, context in target_contexts.items()
        ):
            return

        def update(data):
            data = self._ensure_subdirectories_structure(data)
            subdirectories = data[METADATA_CONFIG.SUBDIRECTORIES_KEY]
            updates_by_directory: dict[str, list[VirtualWorkspaceSourceProjectionEntries]] = {}
            for target, entries in produced_entries_by_target.items():
                updates_by_directory.setdefault(target.sub_dir, []).append(entries)
            admitted = {}
            for name, updates in updates_by_directory.items():
                subdirectory = subdirectories.setdefault(name, {})
                admitted[name] = VirtualWorkspaceSourceProjectionEntries.combine(
                    updates
                ).merge_into_subdirectory(subdirectory)
            document = OpenHCSMetadataSubdirectories(data)
            for name, subdirectory in document.items():
                if name not in admitted:
                    admitted[name] = VirtualWorkspaceSourceProjectionEntries.from_subdirectory(subdirectory)
            for name in updates_by_directory:
                self._update_projection_geometry(
                    subdirectories[name], admitted[name].entries.values()
                )
            reconciliation_contexts = {}
            for owner, context in target_contexts.items():
                for target in owner.reconciliation_targets(
                    context, document=document, accepted_entries=admitted
                ):
                    reconciliation_contexts.setdefault(target, context)
            for target, context in reconciliation_contexts.items():
                if target.contains_outputs(context):
                    admitted[target.sub_dir] = target.write(
                        context,
                        metadata_writer=self,
                        metadata_document=data,
                        accepted_entries=admitted.get(
                            target.sub_dir,
                            VirtualWorkspaceSourceProjectionEntries(MappingProxyType({})),
                        ),
                    )
            return data

        self._execute_update(
            metadata_path,
            update,
            {METADATA_CONFIG.SUBDIRECTORIES_KEY: {}},
        )

    @staticmethod
    def _update_projection_geometry(
        subdirectory: dict[str, Any],
        source_projections: Iterable[SourceProjection],
    ) -> None:
        """Derive geometry from the transaction's current nominal projections."""
        unique_projections: dict[tuple[object, ...], SourceProjection] = {}
        for projection in source_projections:
            unique_projections.setdefault(projection.identity_key, projection)
        if not unique_projections:
            return
        projections = SourceProjectionSet(tuple(unique_projections.values()))
        subdirectory[FIELDS.GRID_DIMENSIONS] = (
            SourceTileLayout.metadata_grid_dimensions(projections)
        )
        subdirectory[FIELDS.PIXEL_SIZE] = SourceVoxelSpacing.metadata_pixel_size(
            SourceVoxelSpacing.from_source_metadata(projection.source_metadata)
            for projection in projections.execution_anchor_projections
        )

    def _execute_update(
        self,
        metadata_path: str | Path,
        update: Callable[[dict[str, Any] | None], dict[str, Any]],
        default_data: dict[str, Any] | None = None,
    ) -> None:
        try:
            atomic_update_json(metadata_path, update, self.timeout, default_data)
        except FileLockError as exc:
            raise MetadataWriteError(f"Failed to update metadata: {exc}") from exc

    @staticmethod
    def _ensure_subdirectories_structure(
        data: dict[str, Any],
    ) -> dict[str, Any]:
        data.setdefault(METADATA_CONFIG.SUBDIRECTORIES_KEY, {})
        return data
