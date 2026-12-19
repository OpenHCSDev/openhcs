"""CellProfiler source folders as OpenHCS plate workspaces."""

from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path

from arraypipe.dataset_sources.source_bindings_config import source_bindings_defaults_to_base
from arraypipe.source.source_workspace_projection import SourceSchemaFilenameParser
from arraypipe.execution.input_workspace import (
    InputWorkspacePreparationRequest,
    InputWorkspacePreparationResult,
    PipelineImportDiagnostic,
)
from arraypipe.source.source_binding_workspace import (
    SourceBindingWorkspaceMaterialization,
    materialize_source_binding_workspace,
)
from polystore.base import _create_storage_registry
from polystore.filemanager import FileManager

from polystore.constants import Backend
from openhcs.interop.cellprofiler.pipeline_import import import_cellprofiler_pipeline
from arraypipe.io.pipeline_document import PipelineDocument
from arraypipe.io.pipeline_import import PipelineImporter


class CppipeImporter(PipelineImporter):
    suffix = ".cppipe"
    title = "CellProfiler Pipelines"

    @classmethod
    def read(cls, path: Path) -> PipelineDocument:
        steps, config = import_cellprofiler_pipeline(path)
        return PipelineDocument(pipeline_config=config, pipeline_steps=list(steps))



from enum import Enum


class CellProfilerPipelineStage(Enum):
    """Tutorial stage a CellProfiler pipeline filename declares."""

    START = ("start", "start", False)
    FINAL = ("final", "final", True)
    UNLABELED = ("unlabeled", None, True)

    def __init__(
        self,
        stage_name: str,
        filename_token: str | None,
        chosen_when_unique: bool,
    ) -> None:
        self.stage_name = stage_name
        self.filename_token = filename_token
        self.chosen_when_unique = chosen_when_unique

    @classmethod
    def of(cls, cppipe_path: Path) -> CellProfilerPipelineStage:
        tokens = {
            token.casefold()
            for token in cppipe_path.stem.replace("-", "_").replace(" ", "_").split("_")
            if token
        }
        return next(
            (stage for stage in cls if stage.filename_token in tokens),
            cls.UNLABELED,
        )

    def rank(self) -> int:
        return tuple(type(self)).index(self)


_APPLE_DOUBLE_PREFIX = "._"


@dataclass(frozen=True, slots=True)
class CellProfilerPlateWorkspacePreparer:
    """Prepare direct `.cppipe` folders for OpenHCS plate initialization."""

    plate_root: Path
    cppipe_path: Path | None = None

    def __post_init__(self) -> None:
        object.__setattr__(self, "plate_root", Path(self.plate_root))
        if self.cppipe_path is not None:
            object.__setattr__(self, "cppipe_path", Path(self.cppipe_path))

    @classmethod
    def from_paths(
        cls,
        plate_root: Path | str,
        cppipe_path: Path | str | None = None,
    ) -> CellProfilerPlateWorkspacePreparer:
        return cls(
            plate_root=Path(plate_root),
            cppipe_path=None if cppipe_path is None else Path(cppipe_path),
        )

    def prepare(self) -> InputWorkspacePreparationResult:
        plate_root = self.plate_root
        cppipe_path = self.resolved_cppipe_path()
        if cppipe_path is None:
            return InputWorkspacePreparationResult(
                original_source_root=plate_root,
                execution_dataset_root=plate_root,
            )
        return prepare_cellprofiler_input_workspace(
            InputWorkspacePreparationRequest(
                selected_path=plate_root,
                selected_pipeline_path=cppipe_path,
                workspace_root=self.source_workspace_root(cppipe_path),
            )
        )

    def resolved_cppipe_path(self) -> Path | None:
        if self.cppipe_path is not None:
            cppipe_path = self.cppipe_path
            if not cppipe_path.is_absolute():
                cppipe_path = self.plate_root / cppipe_path
            if cppipe_path.suffix != CppipeImporter.suffix:
                raise ValueError(f"Expected a .cppipe file, got {cppipe_path}.")
            if not cppipe_path.is_file():
                raise FileNotFoundError(
                    f"Requested CellProfiler pipeline does not exist: {cppipe_path}"
                )
            return cppipe_path
        candidates = self.cppipe_paths()
        if not candidates:
            return None
        if len(candidates) == 1:
            return candidates[0]
        same_named_cppipe = self.plate_root / f"{self.plate_root.name}.cppipe"
        if same_named_cppipe in candidates:
            return same_named_cppipe
        candidate_names = ", ".join(path.name for path in candidates)
        raise ValueError(
            "CellProfiler plate workspace contains multiple .cppipe files; "
            f"expected one or {same_named_cppipe.name}. Found: {candidate_names}"
        )

    def cppipe_paths(self) -> tuple[Path, ...]:
        visible = (
            path
            for path in self.plate_root.glob("*.cppipe")
            if path.suffix == CppipeImporter.suffix
            and not path.name.startswith(_APPLE_DOUBLE_PREFIX)
        )
        return tuple(
            sorted(
                visible,
                key=lambda path: (
                    CellProfilerPipelineStage.of(path).rank(),
                    path.name.casefold(),
                ),
            )
        )

    def default_cppipe_path(self) -> Path | None:
        """Return the default CellProfiler pipeline for this physical plate."""
        candidates = self.cppipe_paths()
        if not candidates:
            return None
        if len(candidates) == 1:
            return candidates[0]

        same_named_cppipe = self.plate_root / f"{self.plate_root.name}.cppipe"
        if same_named_cppipe in candidates:
            return same_named_cppipe

        for stage in (
            stage
            for stage in CellProfilerPipelineStage
            if stage.chosen_when_unique
        ):
            staged = tuple(
                path
                for path in candidates
                if CellProfilerPipelineStage.of(path) is stage
            )
            if len(staged) == 1:
                return staged[0]

        return candidates[0]

    def source_workspace_root(self, cppipe_path: Path) -> Path:
        generated_dir = self.plate_root / ".openhcs_cellprofiler"
        generated_dir.mkdir(parents=True, exist_ok=True)
        return generated_dir / f"{cppipe_path.stem}_source_workspace"


def prepare_cellprofiler_input_workspace(
    request: InputWorkspacePreparationRequest,
) -> InputWorkspacePreparationResult:
    """Prepare a CellProfiler folder through the generic input workspace contract."""

    plate_root = request.selected_path
    preparer = CellProfilerPlateWorkspacePreparer.from_paths(
        plate_root,
        cppipe_path=request.selected_pipeline_path,
    )
    cppipe_path = preparer.resolved_cppipe_path()
    if cppipe_path is None:
        return InputWorkspacePreparationResult(
            original_source_root=plate_root,
            execution_dataset_root=plate_root,
        )

    workspace_root = (
        request.workspace_root_for(cppipe_path, preparer)
    )
    pipeline_steps = None
    pipeline_config = None
    import_error = None
    filemanager = FileManager(_create_storage_registry())
    try:
        pipeline_steps, pipeline_config = import_cellprofiler_pipeline(
            cppipe_path,
            source_root=plate_root,
        )
        request.save_generated_pipeline_source(
            filemanager,
            PipelineDocument(
                pipeline_steps=pipeline_steps,
                pipeline_config=pipeline_config,
            ),
        )
    except ValueError as exc:
        import_error = PipelineImportDiagnostic(
            pipeline_path=cppipe_path,
            exception_type=type(exc).__name__,
            message=str(exc),
        )

    materialization: SourceBindingWorkspaceMaterialization | None = None
    execution_dataset_root = plate_root
    if pipeline_config is not None:
        source_bindings = source_bindings_defaults_to_base(
            pipeline_config.source_bindings_config
        ).resolved_imported_metadata_locations(
            plate_root,
            portable_roots=(cppipe_path.parent,),
        )
        if not source_bindings.is_empty:
            source_files = tuple(
                filemanager.list_files(
                    plate_root,
                    Backend.DISK.value,
                    recursive=True,
                )
            )
            materialization = materialize_source_binding_workspace(
                plate_root,
                workspace_root,
                source_bindings,
                filemanager=filemanager,
                source_backend=Backend.DISK,
                workspace_backend=Backend.DISK,
                source_files=source_files,
                parser=SourceSchemaFilenameParser(),
            )
            execution_dataset_root = materialization.workspace_root

    return InputWorkspacePreparationResult(
        original_source_root=plate_root,
        execution_dataset_root=execution_dataset_root,
        pipeline_path=cppipe_path,
        pipeline_steps=pipeline_steps,
        pipeline_config=pipeline_config,
        materialization=materialization,
        pipeline_import_error=import_error,
    )
