"""Input workspace preparation contracts owned by orchestration."""

from __future__ import annotations

import hashlib
import shutil
from dataclasses import dataclass
from pathlib import Path

from arraypipe.execution.session_events import StatusReported
from polystore.constants import Backend
from openhcs.core.callable.function_step_transport import FunctionStepTransportAuthority
from openhcs.core.config.pipeline_config import PipelineConfig
from openhcs.core.io.virtual_workspace_metadata_schema import METADATA_CONFIG
from openhcs.core.source.source_binding_workspace import (
    SourceBindingWorkspaceMaterialization,
)
from openhcs.core.steps.function_step import FunctionStep


@dataclass(frozen=True, slots=True)
class PipelineImportDiagnostic:
    """Non-fatal diagnostic from importing an external pipeline dialect."""

    pipeline_path: Path
    exception_type: str
    message: str

    def __post_init__(self) -> None:
        object.__setattr__(self, "pipeline_path", Path(self.pipeline_path))


@dataclass(frozen=True, slots=True)
class InputWorkspacePreparationRequest:
    """Request to prepare a selected input tree before source-handler initialization."""

    selected_path: Path
    selected_pipeline_path: Path | None = None
    workspace_root: Path | None = None
    generated_source_path: Path | None = None

    def __post_init__(self) -> None:
        object.__setattr__(self, "selected_path", Path(self.selected_path))
        if self.selected_pipeline_path is not None:
            object.__setattr__(
                self,
                "selected_pipeline_path",
                Path(self.selected_pipeline_path),
            )
        if self.workspace_root is not None:
            object.__setattr__(self, "workspace_root", Path(self.workspace_root))
        if self.generated_source_path is not None:
            object.__setattr__(
                self,
                "generated_source_path",
                Path(self.generated_source_path),
            )

    def for_request_prepare_cellprofiler_input_workspace(self, cppipe_path, preparer):
        """Handle request presence for prepare_cellprofiler_input_workspace."""
        return self.workspace_root if self.workspace_root is not None else preparer.source_workspace_root(cppipe_path)

    def save_generated_pipeline_source(self, filemanager, pipeline_steps) -> None:
        """Handle request presence for prepare_cellprofiler_input_workspace."""
        if self.generated_source_path is not None:
            filemanager.save(FunctionStepTransportAuthority.source_from_pipeline(pipeline_steps), self.generated_source_path, Backend.DISK.value)


@dataclass(frozen=True, slots=True)
class InputWorkspacePreparationResult:
    """Prepared input workspace plus optional external pipeline import product."""

    original_source_root: Path
    execution_dataset_root: Path
    pipeline_path: Path | None = None
    pipeline_steps: list[FunctionStep] | None = None
    pipeline_config: PipelineConfig | None = None
    materialization: SourceBindingWorkspaceMaterialization | None = None
    pipeline_import_error: PipelineImportDiagnostic | None = None

    def __post_init__(self) -> None:
        object.__setattr__(
            self, "original_source_root", Path(self.original_source_root)
        )
        object.__setattr__(
            self, "execution_dataset_root", Path(self.execution_dataset_root)
        )
        if self.pipeline_path is not None:
            object.__setattr__(self, "pipeline_path", Path(self.pipeline_path))
        if (self.pipeline_steps is None) is not (self.pipeline_config is None):
            raise ValueError(
                "InputWorkspacePreparationResult requires pipeline_steps and "
                "pipeline_config together."
            )
        if self.pipeline_steps is not None:
            pipeline_steps = list(self.pipeline_steps)
            for step in pipeline_steps:
                if not isinstance(step, FunctionStep):
                    raise TypeError(
                        "InputWorkspacePreparationResult.pipeline_steps must "
                        f"contain FunctionStep values, got {type(step).__name__}."
                    )
            object.__setattr__(self, "pipeline_steps", pipeline_steps)
        if self.pipeline_config is not None and not isinstance(
            self.pipeline_config,
            PipelineConfig,
        ):
            raise TypeError(
                "InputWorkspacePreparationResult.pipeline_config must be "
                f"PipelineConfig, got {type(self.pipeline_config).__name__}."
            )
        if self.materialization is not None and not isinstance(
            self.materialization,
            SourceBindingWorkspaceMaterialization,
        ):
            raise TypeError(
                "InputWorkspacePreparationResult.materialization must be "
                "SourceBindingWorkspaceMaterialization, got "
                f"{type(self.materialization).__name__}."
            )

    def pipeline_path_str(self) -> str | None:
        """Return the prepared pipeline path as a string when one was generated."""
        return None if self.pipeline_path is None else str(self.pipeline_path)

    def apply_to_session(self, owner, scope_id: str) -> None:
        """Handle workspace presence for Session.import_workspace_pipeline."""
        if self.pipeline_config is not None:
            owner.apply_dataset_configs({scope_id: self.pipeline_config})
        if self.pipeline_import_error is not None:
            owner.publish(StatusReported(f'Source workspace initialized; pipeline import failed: {self.pipeline_import_error.message}'))


def mirror_input_workspace(source_root: Path, workspace_root: Path) -> Path:
    """Build a fresh execution workspace over ``source_root`` without writing to it.

    Directories are recreated, data files are symlinked to the source, and the
    metadata files initialization rewrites are copied, so nothing that runs in
    the workspace can write through to the source. ``workspace_root`` must not
    exist yet and must not lie inside the source.
    """


    source = Path(source_root).resolve()
    workspace = Path(workspace_root).resolve()
    if workspace == source or workspace.is_relative_to(source):
        raise ValueError(f"A workspace may not lie inside its source: {workspace}")
    copied = {path.name for path in METADATA_CONFIG.managed_paths(source)}
    workspace.mkdir(parents=True)
    for path in sorted(source.rglob("*")):
        target = workspace / path.relative_to(source)
        if path.is_dir():
            target.mkdir()
        elif path.name in copied:
            shutil.copyfile(path, target)
        else:
            target.symlink_to(path.resolve())
    return workspace


def derived_workspace_root(source_root: Path, parent: Path) -> Path:
    """A fresh, unused workspace directory for ``source_root`` under ``parent``."""

    source = Path(source_root).resolve()
    digest = hashlib.sha256(str(source).encode("utf-8")).hexdigest()[:12]
    stem = f"{source.name}-{digest}"
    candidate = Path(parent) / stem
    index = 1
    while candidate.exists():
        index += 1
        candidate = Path(parent) / f"{stem}-{index}"
    return candidate
