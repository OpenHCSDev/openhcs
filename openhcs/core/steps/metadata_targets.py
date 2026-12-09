from __future__ import annotations

from abc import ABC, abstractmethod
from collections.abc import Iterable, Mapping
from dataclasses import dataclass, field, replace
from pathlib import Path
from types import MappingProxyType
from typing import Any, ClassVar

from arraypipe.execution.step_plan_components import OutputDirBackendMixin
from arraypipe.payload.image_mask_domain import image_intensity_scale_for_dtype
from arraypipe.source.plane_address import PlaneAddress
from arraypipe.source.source_projection import (
    SourceArtifactProjection,
    SourcePlaneProjection,
)
from arraypipe.source.source_projection_set import SourceProjectionMetadataSerializer
from metaclass_registry import (
    AutoRegisterMeta,
    RegistryFamily,
    extract_key_from_class_name,
)
from polystore.backend_registry import STORAGE_BACKENDS
from polystore.base import VirtualBackend
from polystore.virtual_workspace import SourcePixelRef

from polystore.constants import Backend
from openhcs.core.dataset_sources.workspace_metadata import WorkspaceMetadataHandler
from openhcs.core.execution.compiled_step_plan import CompiledStepPlan
from openhcs.core.io.virtual_workspace_metadata import AtomicMetadataWriter
from openhcs.core.io.virtual_workspace_metadata_schema import METADATA_CONFIG
from openhcs.core.io.virtual_workspace_source_entries import VirtualWorkspaceSourceProjectionEntries
from openhcs.core.payload.image_file_serialization import (
    ImageFileFormat,
    ImageFileSourceMetadata,
)
from openhcs.core.steps.function_artifact_materialization import MaterializedRuntimeArtifact
from openhcs.core.steps.function_output_manifest import step_output_manifest
from arraypipe.artifacts.kinds import ArtifactType


@dataclass(frozen=True, kw_only=True)
class WorkspaceMetadataTarget(OutputDirBackendMixin, ABC, metaclass=AutoRegisterMeta):
    """One compiled output location projected into OpenHCS metadata."""

    __registry_family__ = RegistryFamily("declaration_key")
    __key_extractor__ = staticmethod(extract_key_from_class_name)
    declaration_key: ClassVar[str | None] = None
    is_main: ClassVar[bool] = False
    create_workspace_metadata: bool = field(default=True, kw_only=True)

    results_dir: str | None
    artifact_materializations: tuple[MaterializedRuntimeArtifact, ...] = field(
        default=(), compare=False, hash=False, repr=False
    )

    @classmethod
    def from_plan(cls, plan: CompiledStepPlan) -> WorkspaceMetadataTarget | None:
        """Resolve this declaration's independently compiled storage target."""
        backend = cls._plan_backend(plan)
        if backend is None or not cls.hosts_metadata_document(backend):
            return None
        return cls._build_for_plan(plan, backend)

    @classmethod
    @abstractmethod
    def _plan_backend(cls, plan: CompiledStepPlan) -> str | None:
        """Return the compiled storage backend for ``plan``, or None when inactive."""

    @classmethod
    @abstractmethod
    def _build_for_plan(
        cls, plan: CompiledStepPlan, backend: str
    ) -> WorkspaceMetadataTarget:
        """Build this target for a verified metadata-hosting ``backend``."""

    @staticmethod
    def hosts_metadata_document(backend: str) -> bool:
        """The metadata document lives in the output root's local directory.

        A virtual backend (for example OMERO) declares that its paths name
        remote objects, so its output root has no directory to hold it.
        """
        return not issubclass(STORAGE_BACKENDS[backend], VirtualBackend)

    @classmethod
    def for_plan(cls, plan: CompiledStepPlan) -> tuple[WorkspaceMetadataTarget, ...]:
        """Derive targets from their declarations, without a consumer roster."""
        return tuple(
            target
            for declaration in cls.__registry__.values()
            if (target := declaration.from_plan(plan)) is not None
        )

    @classmethod
    def from_execution(
        cls, context: ExecutingContext, plan: CompiledStepPlan
    ) -> WorkspaceMetadataTarget | None:
        """Resolve the target participating in this step's publication."""
        return cls.from_plan(plan)

    @classmethod
    def for_execution(
        cls,
        context: ExecutingContext,
        plan: CompiledStepPlan,
        *,
        artifact_materializations: tuple[MaterializedRuntimeArtifact, ...] = (),
    ) -> tuple[WorkspaceMetadataTarget, ...]:
        return tuple(
            target
            for declaration in cls.__registry__.values()
            if (owner := declaration.from_execution(context, plan)) is not None
            for target in replace(
                owner, artifact_materializations=artifact_materializations,
                create_workspace_metadata=plan.create_workspace_metadata,
            ).production_targets(context, plan)
        )

    def production_targets(
        self,
        context: ExecutingContext,
        plan: CompiledStepPlan,
    ) -> tuple[WorkspaceMetadataTarget, ...]:
        """Project this declaration's exact storage destinations for the step."""
        return (self,)

    def reconciliation_targets(
        self,
        context: ExecutingContext,
        *,
        document: WorkspaceMetadataSubdirectories | None = None,
        accepted_entries: Mapping[str, VirtualWorkspaceSourceProjectionEntries] | None = None,
    ) -> tuple[WorkspaceMetadataTarget, ...]:
        """Resolve destinations after runtime values have been released."""
        return (self,)

    def produced_records(
        self, context: ExecutingContext, plan: CompiledStepPlan
    ) -> tuple[ProducedOutputSemantics, ...]:
        """Targets without main-flow image storage have no produced records."""
        return ()

    def runtime_artifact_projection_paths(
        self,
        context: ExecutingContext,
        plan: CompiledStepPlan,
        *,
        produced_projections: Mapping[
            Path, tuple[ProducedOutputSemantics, SourceProjection]
        ] = MappingProxyType({}),
    ) -> tuple[tuple[SourceArtifactProjection, str], ...]:
        """Publish artifacts persisted in this declared storage target."""
        materialization = plan.runtime_artifact_materialization
        if materialization.persists_to_backend(self.backend):
            return self.project_runtime_artifacts(
                context, plan, produced_projections=produced_projections
            )
        return ()

    def stored_output_paths(self, context: ExecutingContext) -> tuple[str, ...]:
        """Return this declaration's outputs eligible for publication."""
        return tuple(
            context.filemanager.list_image_files(self.output_dir, self.backend)
        )

    def contains_outputs(self, context: ExecutingContext) -> bool:
        """Return whether this declared destination has publishable outputs."""

        filemanager = context.require_filemanager()
        if not filemanager.is_dir(self.output_dir, self.backend):
            return False
        return bool(self.stored_output_paths(context))

    def write(
        self,
        context: ExecutingContext,
        *,
        produced_plan: CompiledStepPlan | None = None,
        metadata_writer: AtomicMetadataWriter | None = None,
        metadata_document: dict[str, Any] | None = None,
        accepted_entries: VirtualWorkspaceSourceProjectionEntries | None = None,
    ) -> VirtualWorkspaceSourceProjectionEntries:
        """Project the target's current storage state into dataset metadata."""

        filemanager = context.require_filemanager()
        metadata_cache = context.require_metadata_cache()
        projection_entries = (
            None
            if produced_plan is None
            else self.produced_projection_entries(context, produced_plan)
        )
        handler = context.source_handler
        parser = handler.parser
        source_handler_name = handler.source_name
        saved_image_paths = tuple(
            str(Path(path).relative_to(self.dataset_root))
            for path in filemanager.list_image_files(
                str(self.output_dir), self.backend
            )
        )
        return (metadata_writer or AtomicMetadataWriter()).publish_source_projection_metadata(
            METADATA_CONFIG.metadata_path(self.dataset_root),
            self.sub_dir,
            projection_entries,
            serializer=SourceProjectionMetadataSerializer(parser),
            saved_image_paths=saved_image_paths,
            source_handler_name=source_handler_name,
            source_filename_parser_name=parser.__class__.__name__,
            component_labels=metadata_cache,
            backend=self.backend,
            is_main=self.is_main,
            results_dir=(
                str(Path(self.results_dir).relative_to(self.dataset_root))
                if self.results_dir is not None
                else None
            ),
            metadata_document=metadata_document,
            accepted_entries=accepted_entries,
        )

    def produced_projection_entries(
        self,
        context: ExecutingContext,
        plan: CompiledStepPlan,
    ) -> VirtualWorkspaceSourceProjectionEntries:
        """Project this step's update, including an empty non-image update.

        Only write's absent step plan selects completed-directory reconciliation;
        an empty step must not reconcile other producers' in-flight images.
        """
        filemanager = context.require_filemanager()
        target = type(self).from_plan(plan)
        if target is None or self not in replace(
            target, artifact_materializations=self.artifact_materializations,
            create_workspace_metadata=self.create_workspace_metadata,
        ).production_targets(context, plan):
            raise ValueError("Produced metadata plan does not own this output target.")
        records = self.produced_records(context, plan)
        payloads = (
            filemanager.load_batch(
                [record.memory_path(plan) for record in records],
                Backend.MEMORY.value,
            )
            if records
            else ()
        )
        projection_paths = []
        produced_projections = {}
        declared_addresses: set[PlaneAddress] = set()
        for record, payload in zip(records, payloads, strict=True):
            destination = record.path_under(self.output_dir)
            virtual_path = str(Path(destination).relative_to(self.dataset_root))
            metadata = self.persisted_image_metadata(
                context,
                destination=destination,
                payload=payload,
            )
            source_metadata = record.source_metadata_for_projection(
                metadata, destination
            )
            address = (
                None
                if metadata.persists_whole_image() or source_metadata is None
                else PlaneAddress.from_complete_source_metadata(
                    source_metadata
                )
            )
            if address is None:
                projection_paths.append(
                    (
                        SourceArtifactProjection(
                            address=None,
                            ref=SourcePixelRef(self.backend, virtual_path),
                            source_alias=record.producer_identity.output_key,
                            artifact_kind=ArtifactType.default_primary_plane_type(),
                            source_metadata=source_metadata,
                            image_metadata=metadata,
                            execution_scope=record.execution_scope(plan),
                        ),
                        virtual_path,
                    )
                )
                produced_projections[Path(destination)] = (
                    record,
                    projection_paths[-1][0],
                )
                continue
            if address not in declared_addresses:
                declared_addresses.add(address)
                projection_paths.append(
                    (
                        SourcePlaneProjection(
                            address=address,
                            ref=SourcePixelRef(self.backend, virtual_path),
                            source_alias=record.output_context.persisted_source_alias,
                            source_metadata=source_metadata,
                            image_metadata=metadata,
                        ),
                        virtual_path,
                    )
                )
                produced_projections[Path(destination)] = (
                    record,
                    projection_paths[-1][0],
                )
                continue
            projection_paths.append(
                (
                    SourceArtifactProjection(
                        address=address,
                        ref=SourcePixelRef(self.backend, virtual_path),
                        source_alias=record.producer_identity.output_key,
                        artifact_kind=ArtifactType.default_primary_plane_type(),
                        source_metadata=source_metadata,
                        image_metadata=metadata,
                    ),
                    virtual_path,
                )
            )
            produced_projections[Path(destination)] = (
                record,
                projection_paths[-1][0],
            )
        projection_paths.extend(
            self.runtime_artifact_projection_paths(
                context, plan, produced_projections=produced_projections
            )
        )
        if not projection_paths:
            return VirtualWorkspaceSourceProjectionEntries(MappingProxyType({}))
        return VirtualWorkspaceSourceProjectionEntries.from_projection_paths(
            projection_paths
        )

    def project_runtime_artifacts(
        self,
        context: ExecutingContext,
        plan: CompiledStepPlan,
        *,
        produced_projections: Mapping[
            Path, tuple[ProducedOutputSemantics, SourceProjection]
        ] = MappingProxyType({}),
    ) -> tuple[tuple[SourceArtifactProjection, str], ...]:
        """Project persisted image artifacts into the target source authority."""

        projection_paths = []
        for saved_artifact in self.artifact_materializations:
            materialization = saved_artifact.materialization
            for output in saved_artifact.outputs_for_backend(self.backend):
                if not ImageFileFormat.is_image_path(output.path) or Path(
                    output.path
                ).parent != Path(self.output_dir):
                    continue
                output.for_output_project_runtime_artifacts()
                destination = output.path
                virtual_path = str(Path(destination).relative_to(self.dataset_root))
                payload = output.metadata.attach_to(output.content)
                metadata = self.persisted_image_metadata(
                    context,
                    destination=destination,
                    payload=payload,
                )
                address = SourceArtifactProjection.scalar_address_for_image_metadata(
                    metadata
                )
                produced = produced_projections.get(Path(destination))
                if produced is not None:
                    record, projection = produced
                    if record.owns_persisted_artifact(
                        materialization.output_plan, destination, self.output_dir
                    ):
                        if (
                            projection.address != address
                            or projection.image_metadata != metadata
                            or (
                                address is None
                                and projection.execution_scope
                                != materialization.record.key.scope
                            )
                        ):
                            raise ValueError(
                                "Conflicting metadata for persisted image "
                                f"occurrence {destination!r}."
                            )
                        continue
                source_metadata = metadata.source_component_metadata or {}
                persisted_source_metadata = dict(source_metadata)
                metadata.source_voxel_spacing.merge_into(
                    persisted_source_metadata, path=destination
                )
                projection_paths.append(
                    (
                        SourceArtifactProjection(
                            address=address,
                            ref=SourcePixelRef(self.backend, virtual_path),
                            source_alias=materialization.output_plan.name,
                            artifact_kind=materialization.output_plan.artifact_type,
                            source_metadata=persisted_source_metadata,
                            image_metadata=metadata,
                            execution_scope=materialization.record.key.scope,
                        ),
                        virtual_path,
                    )
                )
        return tuple(projection_paths)

    def persisted_image_metadata(
        self,
        context: ExecutingContext,
        *,
        destination: str,
        payload,
    ) -> ImagePayloadMetadata:
        """Describe one saved image through its backend or physical format."""

        filemanager = context.require_filemanager()
        physical_path = filemanager.physical_source_path(
            destination,
            self.backend,
            base_path=self.output_dir,
        )
        if physical_path is not None:
            return ImageFileFormat.require_path(physical_path).persisted_metadata(
                Path(physical_path), payload
            )
        native_dtype = filemanager.source_image_dtype(
            destination,
            self.backend,
            base_path=self.output_dir,
        )
        return ImageFileSourceMetadata(
            source_dtype=native_dtype,
            intensity_scale=image_intensity_scale_for_dtype(native_dtype),
        ).project_image_metadata(
            payload.metadata,
            values_preserved=context.filemanager.image_serialization_preserves_values(
                self.backend,
                payload.data.dtype,
                native_dtype,
            ),
        )

    @classmethod
    def observe_for_step(
        cls,
        context: ExecutingContext,
        plan: CompiledStepPlan,
        *,
        artifact_materializations: tuple[MaterializedRuntimeArtifact, ...] = (),
    ) -> Mapping[WorkspaceMetadataTarget, VirtualWorkspaceSourceProjectionEntries]:
        """Retain exact saved-image facts before payload release, without JSON I/O."""
        observations = {}
        for target in cls.for_execution(
            context, plan, artifact_materializations=artifact_materializations
        ):
            entries = target.produced_projection_entries(context, plan)
            if target.create_workspace_metadata or not entries.is_empty:
                observations[replace(target, artifact_materializations=())] = entries
        return MappingProxyType(observations)

    @classmethod
    def finalize_completed_dataset(
        cls,
        compiled_contexts: Mapping[str, ExecutingContext],
        *,
        runtime_observations: Iterable[RuntimeExecutionObservation] = (),
    ) -> None:
        """Publish completed or partial saved outputs once at the receiving boundary."""

        target_contexts: dict[WorkspaceMetadataTarget, ExecutingContext] = {}
        for context in compiled_contexts.values():
            for plan in context.step_plans.values():
                if not plan.create_workspace_metadata:
                    continue
                for target in cls.for_plan(plan):
                    target_contexts.setdefault(target, context)

        produced_by_document: dict[Path, dict[WorkspaceMetadataTarget, list[VirtualWorkspaceSourceProjectionEntries]]] = {}
        for observation in runtime_observations:
            for context_observation in observation.contexts:
                context = compiled_contexts[context_observation.context_key]
                for target, entries in context_observation.outputs.source_projection_entries_by_target.items():
                    produced_by_document.setdefault(
                        METADATA_CONFIG.metadata_path(target.dataset_root), {}
                    ).setdefault(target, []).append(entries)
                    if target.create_workspace_metadata:
                        target_contexts.setdefault(target, context)

        targets_by_document: dict[
            Path, dict[WorkspaceMetadataTarget, ExecutingContext]
        ] = {}
        for owner, context in target_contexts.items():
            targets_by_document.setdefault(
                METADATA_CONFIG.metadata_path(owner.dataset_root), {}
            )[owner] = context
        for metadata_path in dict.fromkeys((*targets_by_document, *produced_by_document)):
            AtomicMetadataWriter().reconcile_completed_dataset(
                metadata_path,
                targets_by_document.get(metadata_path, {}),
                produced_entries_by_target={
                    target: VirtualWorkspaceSourceProjectionEntries.combine(entries)
                    for target, entries in produced_by_document.get(metadata_path, {}).items()
                },
            )


class ProducedImageMetadataCapability(WorkspaceMetadataTarget):
    """Main-flow and checkpoint targets share the typed image-record projection."""

    def produced_records(
        self, context: ExecutingContext, plan: CompiledStepPlan
    ) -> tuple[ProducedOutputSemantics, ...]:
        return step_output_manifest(context).image_records_for(plan)


class PrimaryImageMetadataTarget(ProducedImageMetadataCapability):
    """The persistent main-flow image directory owns the primary dataset identity."""

    is_main = True

    @classmethod
    def from_execution(
        cls, context: ExecutingContext, plan: CompiledStepPlan
    ) -> PrimaryImageMetadataTarget | None:
        if not step_output_manifest(context).image_records_for(plan):
            return None
        return cls.from_plan(plan)

    @classmethod
    def _plan_backend(cls, plan: CompiledStepPlan) -> str | None:
        if plan.write_backend == Backend.MEMORY.value:
            return None
        return plan.require_write_backend()

    @classmethod
    def _build_for_plan(
        cls, plan: CompiledStepPlan, backend: str
    ) -> PrimaryImageMetadataTarget:
        output_dir, dataset_root, sub_dir = plan.require_primary_metadata_identity()
        return cls(
            output_dir=output_dir,
            backend=backend,
            dataset_root=dataset_root,
            sub_dir=sub_dir,
            results_dir=plan.analysis_results_dir,
        )


class MaterializedImageMetadataTarget(ProducedImageMetadataCapability):
    """Explicit main-flow checkpoints retain their own compiled storage identity."""

    @classmethod
    def _plan_backend(cls, plan: CompiledStepPlan) -> str | None:
        output = plan.materialized_output
        return None if output is None else output.backend

    @classmethod
    def _build_for_plan(
        cls, plan: CompiledStepPlan, backend: str
    ) -> MaterializedImageMetadataTarget:
        output = plan.materialized_output
        assert output is not None
        return cls(
            output_dir=output.output_dir,
            backend=backend,
            dataset_root=output.dataset_root,
            sub_dir=output.sub_dir,
            results_dir=output.analysis_results_dir,
        )


class RuntimeArtifactMetadataTarget(WorkspaceMetadataTarget):
    """Saved artifacts own result destinations independently of image storage."""

    def stored_output_paths(self, context: ExecutingContext) -> tuple[str, ...]:
        """Include every saved format in this declared result destination."""
        return tuple(context.filemanager.list_files(self.output_dir, self.backend))

    def production_targets(
        self,
        context: ExecutingContext,
        plan: CompiledStepPlan,
    ) -> tuple[RuntimeArtifactMetadataTarget, ...]:
        """Derive directories from the same writer outputs used to save artifacts."""
        directories = dict.fromkeys(
            Path(output.path).parent
            for materialization in self.artifact_materializations
            for output in materialization.outputs_for_backend(self.backend)
            if context.filemanager.exists(output.path, self.backend)
        )
        return tuple(self.for_directory(directory) for directory in directories)

    def reconciliation_targets(
        self,
        context: ExecutingContext,
        *,
        document: WorkspaceMetadataSubdirectories | None = None,
        accepted_entries: Mapping[str, VirtualWorkspaceSourceProjectionEntries] | None = None,
    ) -> tuple[RuntimeArtifactMetadataTarget, ...]:
        """Use durable typed projections, without reloading cleaned artifact values."""

        if (document is None) != (accepted_entries is None):
            raise ValueError("Reconciliation requires one document and its admitted entries.")
        handler = WorkspaceMetadataHandler(context.filemanager)
        directories = (
            handler.reconciliation_directories(self.dataset_root, self.backend)
            if document is None else handler.reconciliation_directories_from_document(
                self.dataset_root, self.backend, document, accepted_entries
            )
        )
        return tuple(
            self.for_directory(directory)
            for directory in dict.fromkeys(
                (
                    self.output_dir,
                    *directories,
                )
            )
        )

    def for_directory(self, directory: Path) -> RuntimeArtifactMetadataTarget:
        """Retain the compiled dataset/backend while projecting one declared directory."""
        sub_dir = directory.relative_to(self.dataset_root)
        return replace(
            self, output_dir=directory, sub_dir=str(sub_dir), results_dir=str(directory)
        )

    @classmethod
    def _plan_backend(cls, plan: CompiledStepPlan) -> str | None:
        materialization = plan.runtime_artifact_materialization
        if not materialization.persistent_enabled:
            return None
        return materialization.require_persistent_backend()

    @classmethod
    def _build_for_plan(
        cls, plan: CompiledStepPlan, backend: str
    ) -> RuntimeArtifactMetadataTarget:
        output_dir = plan.artifact_analysis_output_dir
        dataset_root = plan.artifact_output_dataset_root
        return cls(
            output_dir=output_dir,
            backend=backend,
            dataset_root=dataset_root,
            sub_dir=str(output_dir.relative_to(dataset_root)),
            results_dir=str(output_dir),
        )
