"""Core materialization input contracts, path helpers, and writer specifications."""

from __future__ import annotations

import logging
from collections.abc import Callable, Iterable, Mapping, Sequence
from dataclasses import dataclass, field, replace
from pathlib import Path, PurePosixPath
from typing import TypeAlias

from polystore.filemanager import FileManager

from openhcs.core.artifacts.payloads import ArtifactMaterializationPayload
from openhcs.core.artifacts.plans import ArtifactOutputPlan
from openhcs.core.axes.axis_declarations import Axis
from openhcs.core.context.processing_context import ExecutingContext
from openhcs.core.dataset_sources.filename_parser import FilenameParser
from openhcs.core.materialization.backend_saver import (
    BackendSaver,
    NormalizedBackendKwargs,
    PathHelper,
)
from openhcs.core.materialization.constants import WriteMode
from openhcs.core.materialization.input_projections import MaterializationInput
from openhcs.core.materialization.options import FileOutputOptions
from openhcs.core.materialization.path_scopes import MaterializationRelativePathScope
from openhcs.core.materialization.outputs import (
    MaterializationValue,
    Output,
)
from openhcs.core.payload.runtime_image_values import ImagePayloadMetadata
from openhcs.core.source.source_image_identity import SourceImageIdentity
from openhcs.core.steps.function_output_identity import FunctionOutputIdentity
from openhcs.domains.microscopy.config import AnalysisConsolidationConfig

logger = logging.getLogger(__name__)


PrimaryPathSelector = Callable[[list["Output"]], str]


CandidatePathSelector = Callable[[FileOutputOptions, str], tuple[str, ...]]


@dataclass(frozen=True)
class SourceStemAuthoritySelection:
    """Available source-stem inputs for one materialization context."""

    parser: FilenameParser | None

    @classmethod
    def from_processing_context(
        cls,
        context: ExecutingContext | None,
    ) -> SourceStemAuthoritySelection:
        if context is not None:
            present_context = context
            microscope_handler = present_context.microscope_handler
            if microscope_handler is None:
                return cls(parser=None)
            return cls(parser=microscope_handler.parser)
        return cls(parser=None)

    def has_parser(self) -> bool:
        return self.parser is not None

    def required_parser(self) -> FilenameParser:
        if self.parser is None:
            raise ValueError("Parser-backed source-stem authority requires a parser.")
        return self.parser


@dataclass(frozen=True, kw_only=True)
class MaterializationTargetIdentityFields:
    """Shared artifact source/filename identities, pipeline position, and output plan."""

    artifact_source_identity: SourceImageIdentity | None = None
    artifact_filename_identity: SourceImageIdentity | None = None
    pipeline_position: int | None = None
    output_plan: ArtifactOutputPlan


@dataclass(frozen=True)
class MaterializationContext(MaterializationTargetIdentityFields):
    base_path: str
    backends: list[str]
    backend_kwargs: NormalizedBackendKwargs
    filemanager: FileManager
    extra_inputs: dict
    context: ExecutingContext | None = None
    variable_components: Sequence[type[Axis]] = field(default_factory=tuple)
    write_mode: WriteMode = WriteMode.OVERWRITE
    source_paths: tuple[str, ...] = ()
    materialization_spec: MaterializationSpec | None = None

    def scoped_relative_path(
        self,
        relative_path: PurePosixPath,
        scope: MaterializationRelativePathScope,
    ) -> PurePosixPath:
        """Apply ``scope`` when an executing context owns this materialization."""
        if self.context is None:
            return relative_path
        return scope.scoped_path(relative_path, self.context)

    def sample_numbers_for_export(
        self, relative_path: Path
    ) -> Mapping[str, tuple[int, ...]] | None:
        """Return the sample numbers the running step recorded for an exported file."""
        if self.context is None:
            return None
        step_outputs = self.context.runtime_step_outputs
        if step_outputs is None:
            return None
        return step_outputs.sample_numbers_by_export_path.get(relative_path)

    def named_source_filename(
        self, metadata: ImagePayloadMetadata, extension: str,
    ) -> str | None:
        """Name a retained image from the actual rendering purpose and role."""
        if self.materialization_spec is None:
            return None
        qualifier = self.materialization_spec.filename_qualifier(self.output_plan)
        if qualifier is None:
            return None
        parser = SourceStemAuthoritySelection.from_processing_context(self.context).required_parser()
        identity = FunctionOutputIdentity.from_filename_metadata(parser, metadata)
        if identity is None:
            raise ValueError("Retained image output has no addressable source filename identity.")
        identity = self.materialization_spec.filename_identity_for_output(
            replace(identity, extension=extension), self.output_plan,
        )
        return identity.filename(parser)

    def apply_output_context(self, output: Output) -> Output:
        """Apply this batch's source identity fallback and variable components."""
        if self.artifact_source_identity is not None:
            output = output.with_source_identity_fallback(
                self.artifact_source_identity
            )
        return output.with_variable_components(self.variable_components)

    def paths(self, options: FileOutputOptions) -> PathHelper:
        return PathHelper(self.base_path, options)

    @property
    def saver(self) -> BackendSaver:
        return BackendSaver(
            self.backends,
            self.filemanager,
            self.backend_kwargs,
            write_mode=self.write_mode,
        )


OutputPathProjection: TypeAlias = Callable[
    [MaterializationValue, FileOutputOptions, MaterializationContext], tuple[str, ...]
]


@dataclass(frozen=True)
class WriterSpec:
    options_type: type
    write: WriterFunction
    primary_path: PrimaryPathSelector
    candidate_paths: CandidatePathSelector
    output_path_projection: OutputPathProjection | None = None
    emits_variable_component_planes: Callable[
        [FileOutputOptions, MaterializationValue], bool
    ] | None = None
    uses_filename_source_identity: Callable[
        [FileOutputOptions, MaterializationValue], bool
    ] | None = None

    def try_emits_variable_component_planes(
        self,
        options: FileOutputOptions,
        data: MaterializationValue,
    ) -> bool | None:
        if self.emits_variable_component_planes is None:
            return None
        return self.emits_variable_component_planes(options, data)

    def try_uses_filename_source_identity(
        self,
        options: FileOutputOptions,
        data: MaterializationValue,
    ) -> bool | None:
        if self.uses_filename_source_identity is None:
            return None
        return self.uses_filename_source_identity(options, data)

    def outputs(
        self,
        data: MaterializationValue,
        options: FileOutputOptions,
        context: MaterializationContext,
    ) -> tuple[Output, ...]:
        """Render writer outputs for ``data``."""
        return tuple(self.write(data, options, context))


WriterFunction = Callable


_WRITERS_BY_OPTIONS: dict[type, WriterSpec] = {}


def _writer_specs_for_options(options: FileOutputOptions) -> Iterable[WriterSpec]:
    for cls in type(options).__mro__:
        spec = _WRITERS_BY_OPTIONS.get(cls)
        if spec is not None:
            yield spec


def materialization_emits_variable_component_planes(
    options: FileOutputOptions,
    data: MaterializationValue,
) -> bool:
    """Return whether one writer emits source-stack identity as separate outputs."""
    for spec in _writer_specs_for_options(options):
        resolved = spec.try_emits_variable_component_planes(options, data)
        if resolved is not None:
            return resolved
    return False


def materialization_uses_filename_source_identity(
    options: FileOutputOptions,
    data: MaterializationValue,
) -> bool:
    """Return whether stream identity should follow the materialized filename."""
    for spec in _writer_specs_for_options(options):
        resolved = spec.try_uses_filename_source_identity(options, data)
        if resolved is not None:
            return resolved
    return False


@dataclass(init=False)
class MaterializationSpec(ArtifactMaterializationPayload):
    """Declarative materialization spec.

    The spec is a list of *writer options* objects. Writer dispatch is inferred
    from the option type.
    """

    outputs: tuple[FileOutputOptions, ...]
    allowed_backends: list[str] | None
    primary: int
    write_mode: WriteMode

    def __init__(
        self,
        *outputs: FileOutputOptions | Sequence[FileOutputOptions],
        allowed_backends: list[str] | None = None,
        primary: int = 0,
        write_mode: WriteMode = WriteMode.OVERWRITE,
    ):
        if len(outputs) == 1 and isinstance(outputs[0], (list, tuple)):
            outputs = tuple(outputs[0])

        if not outputs:
            raise ValueError(
                "MaterializationSpec requires at least one output options object"
            )

        for opt in outputs:
            if isinstance(opt, dict):
                raise TypeError("dict-based materialization options are not supported")
            option_type = opt.__class__
            if option_type not in _WRITERS_BY_OPTIONS:
                raise ValueError(
                    f"No writer registered for options type {option_type.__name__}. "
                    f"Registered: {[t.__name__ for t in _WRITERS_BY_OPTIONS]}"
                )

        if primary < 0 or primary >= len(outputs):
            raise IndexError("MaterializationSpec.primary out of range")
        if not isinstance(write_mode, WriteMode):
            raise TypeError(
                "MaterializationSpec.write_mode must be a WriteMode, "
                f"got {type(write_mode).__name__}."
            )

        self.outputs = tuple(outputs)
        self.allowed_backends = allowed_backends
        self.primary = primary
        self.write_mode = write_mode

    @classmethod
    def __objectstate_rebuild__(
        cls,
        *,
        outputs: tuple[FileOutputOptions, ...],
        allowed_backends: list[str] | None = None,
        primary: int = 0,
        write_mode: WriteMode = WriteMode.OVERWRITE,
    ) -> MaterializationSpec:
        # Rebuild via the normal constructor to keep validation behavior.
        return cls(
            *outputs,
            allowed_backends=allowed_backends,
            primary=primary,
            write_mode=write_mode,
        )

    def disallowed_backends(self, backends: Sequence[str]) -> list[str]:
        """Return the backends outside this spec's allow-list; none without a list."""
        if not self.allowed_backends:
            return []
        return [backend for backend in backends if backend not in self.allowed_backends]

    def non_default_keyword_args(self) -> tuple[tuple[str, object], ...]:
        """Return non-default keyword arguments required to reconstruct this spec."""
        kwargs: list[tuple[str, object]] = []
        if self.allowed_backends is not None:
            kwargs.append(("allowed_backends", self.allowed_backends))
        if self.primary != 0:
            kwargs.append(("primary", self.primary))
        if self.write_mode is not WriteMode.OVERWRITE:
            kwargs.append(("write_mode", self.write_mode))
        return tuple(kwargs)

    def planned_preview(
        self,
        *,
        context,
        plan,
        output_key: str,
        output_plan: ArtifactOutputPlan,
        build_path_preview,
        preview_cls,
    ):
        """Return compile-time candidate output paths for this explicit materialization."""
        path_previews = tuple(
            build_path_preview(
                context=context,
                plan=plan,
                output_key=output_key,
                output_plan=output_plan.for_group(group_key),
                materialization_spec=self,
            )
            for group_key in output_plan.group_scope.keys
        )
        return preview_cls(
            filename_uses_source_identity=(
                output_plan.materialization_uses_source_identity_filename()
            ),
            paths=path_previews,
            runtime_metadata_can_refine_paths=True,
        )

    def participates_in_runtime_export_observation(self) -> bool:
        """Explicit materialization specs are externally observed exports."""
        return True

    def filename_qualifier(self, output_plan: ArtifactOutputPlan) -> str | None:
        """Preserve the source filenames authored by an explicit export."""
        return None

    def participates_in_persistent_materialization(self) -> bool:
        """Explicit materialization specs write to configured persistent targets."""
        return True

    def tabular_field_names(self) -> tuple[str, ...]:
        """Return declared tabular field names from the primary writer first."""
        return tabular_field_names_from_options(self.outputs, primary=self.primary)

    def candidate_paths(self, base_path: str) -> tuple[str, ...]:
        """Return representative declaration-time paths for previews and routing.

        Runtime payload and source metadata can refine names and add outputs.
        """
        return tuple(
            path
            for output_options in self.outputs
            for path in _WRITERS_BY_OPTIONS[output_options.__class__].candidate_paths(
                output_options, base_path
            )
        )

    def shared_output_stem(self, base_path: str) -> str:
        """Return the writer-normalized stem shared by candidate outputs."""

        return str(PathHelper(base_path, self.outputs[self.primary]).base_path)

    def emits_variable_component_planes(self, data: MaterializationValue) -> bool:
        """Return whether any writer emits variable-component planes."""
        return any(
            materialization_emits_variable_component_planes(output_options, data)
            for output_options in self.outputs
        )

    def emitted_source_identities(
        self,
        data: MaterializationValue,
    ) -> tuple[SourceImageIdentity, ...]:
        """Return source identities for writers that emit projected planes."""
        for output_options in self.outputs:
            if not materialization_emits_variable_component_planes(
                output_options,
                data,
            ):
                continue
            materialization_input = (
                MaterializationInput.from_runtime_slice_projected_value(
                    data,
                    output_options,
                )
            )
            if len(materialization_input.items) == 1:
                provenance = materialization_input.items[0].metadata.source_provenance
                if provenance.source_plane_count > 1:
                    return tuple(
                        provenance.for_source_plane(index).scalar_source_identity
                        for index in range(provenance.source_plane_count)
                    )
            return tuple(
                item.metadata.source_provenance.scalar_source_identity
                for item in materialization_input.items
            )
        return ()

    def uses_filename_source_identity(self, data: MaterializationValue) -> bool:
        """Return whether any writer routes stream identity by materialized filename."""
        return any(
            materialization_uses_filename_source_identity(output_options, data)
            for output_options in self.outputs
        )

    def uses_source_identity_filename(self) -> bool:
        """Return whether this spec materializes files by source identity."""
        return any(
            output_options.filename_identity.handle_uses_source_identity_filename()
            for output_options in self.outputs
        )

    def _from_table_contents(self, config: AnalysisConsolidationConfig, plan, contents: Iterable[tuple[Path, str]], materialization, owner, RuntimeAnalysisSummaryDestination, runtime_analysis_table_output):
        if not config.enabled:
            return None
        backend = plan.runtime_artifact_materialization.require_persistent_backend()
        destination = RuntimeAnalysisSummaryDestination(backend=backend, images_dir=plan.artifact_images_dir)
        output_groups = {}
        for output_path, content in contents:
            output_groups.setdefault((output_path.parent, destination), []).append(runtime_analysis_table_output(materialization, output_path=output_path, csv_content=content, pipeline_position=plan.pipeline_position))
        return owner._from_groups(output_groups, {RuntimeAnalysisSummaryDestination(backend, str(plan.output_dir))})

    def for_participates_in_runtime_export_observation_from_output_specs(self, spec):
        return (spec,)

    def for_participates_in_runtime_export_observation_observation(self, outputs):
        return tuple((Path(output.path) for output in outputs))

    def for_participates_in_runtime_export_observation_post_init(self, spec) -> None:
        pass

    def for_participates_in_runtime_export_observation_reused_observation(self, outputs):
        return tuple((Path(output.path) for output in outputs))


def tabular_field_names_from_options(
    options: Sequence[FileOutputOptions],
    *,
    primary: int = 0,
) -> tuple[str, ...]:
    """Return declared tabular fields from writer options, primary first."""
    if not options:
        return ()
    output_tuple = tuple(options)
    ordered_options = (
        output_tuple[primary : primary + 1]
        + output_tuple[:primary]
        + output_tuple[primary + 1 :]
    )
    for output_options in ordered_options:
        if (
            output_options.handle_tabular_field_names_from_options()
        ):
            return tuple(output_options.fields)
    return ()
