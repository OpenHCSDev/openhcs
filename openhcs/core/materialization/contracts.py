"""Core materialization input contracts, path helpers, and writer specifications."""

from __future__ import annotations

import logging
from abc import ABC, abstractmethod
from collections.abc import Callable, Iterable, Mapping, Sequence
from dataclasses import _MISSING_TYPE, MISSING, dataclass, field, replace
from functools import lru_cache
from pathlib import Path, PurePosixPath
from typing import ClassVar, TypeAlias

import numpy as np
from metaclass_registry import AutoRegisterMeta
from polystore.filemanager import FileManager

from openhcs.core.artifacts.payloads import ArtifactMaterializationPayload
from openhcs.core.artifacts.plans import ArtifactOutputPlan
from openhcs.core.axes.axis_declarations import Axis
from openhcs.core.context.processing_context import ExecutingContext
from openhcs.core.dataset_sources.interfaces import FilenameParser
from openhcs.core.materialization.constants import WriteMode
from openhcs.core.materialization.options import FileOutputOptions, SourceOptions
from openhcs.core.materialization.path_scopes import MaterializationRelativePathScope
from openhcs.core.materialization.outputs import (
    MaterializationValue,
    Output,
    RawBackendKwargs,
    _materialization_sequence,
)
from openhcs.core.payload.runtime_array_values import runtime_array_operand
from openhcs.core.payload.runtime_image_values import (
    ImagePayloadMetadata,
    as_runtime_value,
)
from openhcs.core.payload.runtime_slice_projection import (
    OptionalSourceIdentity,
    RuntimeProjectedPayloadItem,
    RuntimeProjectionSourceIdentityRequest,
)
from openhcs.core.source.source_image_identity import SourceImageIdentity
from openhcs.core.source.source_path_identity import source_path_identity
from openhcs.core.steps.function_output_identity import FunctionOutputIdentity
from openhcs.domains.microscopy.config import AnalysisConsolidationConfig

logger = logging.getLogger(__name__)


NormalizedBackendKwargs: TypeAlias = dict[str, "BackendCallKwargs"]


PrimaryPathSelector = Callable[[list["Output"]], str]


CandidatePathSelector = Callable[[FileOutputOptions, str], tuple[str, ...]]


class MaterializationSourceProjection(ABC, metaclass=AutoRegisterMeta):
    """Projection strategy for writer source options."""

    __registry_key__ = "source_type"
    __skip_if_no_key__ = True
    source_type: ClassVar[type | None] = None
    __registry__: ClassVar[dict[type, type[MaterializationSourceProjection]]] = {}

    @classmethod
    def from_source(cls, source) -> MaterializationSourceProjection:
        source_type = source.__class__
        try:
            projection_type = cls.__registry__[source_type]
        except KeyError as exc:
            raise TypeError(
                "Unsupported materialization source selector type: "
                f"{source_type.__name__}"
            ) from exc
        return projection_type.build(source)

    @classmethod
    @abstractmethod
    def build(cls, source) -> MaterializationSourceProjection:
        """Build a projection from the declared source selector."""

    @abstractmethod
    def project(self, value: MaterializationValue) -> MaterializationValue:
        """Return the payload seen by materialization writers."""


def _materialization_sequence_type(value: MaterializationValue) -> type | None:
    if isinstance(value, (list, tuple)):
        return value.__class__
    return None


@dataclass(frozen=True)
class MaterializationInputItem(RuntimeProjectedPayloadItem):
    """One materialization payload item with semantic metadata preserved."""

    @property
    def data(self) -> MaterializationValue:
        return runtime_array_operand(as_runtime_value(self.value).array_data)

    def has_leading_plane_axis(self) -> bool:
        """Whether the payload's first dimension is a declared plane axis."""
        return self.metadata.plane_axis.leading_plane_dimensions > 0


@dataclass(frozen=True)
class SourcePlaneProjectionContract:
    """Source-plane provenance declared by the payload before slice projection."""

    plane_count_sources: tuple[int, ...] = ()

    @classmethod
    def from_payloads(
        cls,
        payloads: tuple[MaterializationValue, ...],
    ) -> SourcePlaneProjectionContract:
        return cls(
            tuple(
                plane_count_source
                for payload in payloads
                for plane_count_source in (
                    as_runtime_value(payload).image_metadata.source_provenance.plane_count_sources
                )
            )
        )

    @property
    def requires_source_identity(self) -> bool:
        return bool(self.plane_count_sources)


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
class MaterializationInput:
    """Normalized writer input with data and metadata from one authority."""

    items: tuple[MaterializationInputItem, ...]
    unprojected_items: tuple[MaterializationInputItem, ...] = ()
    sequence_type: type | None = None
    source_plane_projection: SourcePlaneProjectionContract = field(
        default_factory=SourcePlaneProjectionContract
    )

    @classmethod
    def from_value(
        cls,
        value: MaterializationValue,
        options: SourceOptions,
    ) -> MaterializationInput:
        projected = MaterializationSourceProjection.from_source(options.source).project(
            value
        )
        source_payloads = _materialization_sequence(projected)
        items = tuple(
            MaterializationInputItem(
                value=item,
                source_description="materialization payload",
            )
            for item in source_payloads
        )
        return cls.classified(
            items=items,
            unprojected_items=items,
            sequence_type=_materialization_sequence_type(projected),
        )

    @classmethod
    def _projected_items_for_payload(
        cls,
        value: MaterializationValue,
        *,
        source_description: str,
    ) -> tuple[MaterializationInputItem, ...]:
        return tuple(
            MaterializationInputItem(
                value=item.value,
                source_description=item.source_description,
                runtime_plane_metadata=item.runtime_plane_metadata,
            )
            for item in OptionalSourceIdentity.project_payload_items(
                RuntimeProjectionSourceIdentityRequest(
                    value=value,
                    source_description=source_description,
                    plane_projection=as_runtime_value(
                        value
                    ).materialization_plane_projection(),
                )
            )
        )

    @classmethod
    def from_runtime_slice_projected_value(
        cls,
        value: MaterializationValue,
        options: SourceOptions,
    ) -> MaterializationInput:
        projected = MaterializationSourceProjection.from_source(options.source).project(
            value
        )
        source_payloads = _materialization_sequence(projected)
        return cls.classified(
            items=tuple(
                item
                for source_payload in source_payloads
                for item in cls._projected_items_for_payload(
                    source_payload,
                    source_description="materialization payload",
                )
            ),
            unprojected_items=tuple(
                MaterializationInputItem(
                    value=source_payload,
                    source_description="materialization payload",
                )
                for source_payload in source_payloads
            ),
            sequence_type=_materialization_sequence_type(projected),
            source_plane_projection=SourcePlaneProjectionContract.from_payloads(
                source_payloads
            ),
        )

    @classmethod
    def from_image_value(
        cls,
        value: MaterializationValue,
        options: SourceOptions,
    ) -> MaterializationInput:
        """Preserve intrinsic images while projecting ordinary runtime planes."""
        unprojected = cls.from_value(value, options)
        items = []
        for image in unprojected.items:
            if image.metadata.persists_whole_image():
                items.append(image)
            else:
                items.extend(
                    cls._projected_items_for_payload(
                        image.value,
                        source_description=image.source_description,
                    )
                )
        return replace(
            unprojected,
            items=tuple(items),
            source_plane_projection=SourcePlaneProjectionContract.from_payloads(
                tuple(item.value for item in unprojected.items)
            ),
        )

    def is_sequence(self) -> bool:
        """Whether the writer received an explicit sequence of payloads."""
        return False

    @property
    def data(self) -> MaterializationValue:
        data_items = [item.data for item in self.items]
        if self.sequence_type is None:
            if not data_items:
                return None
            return data_items[0]
        return self.sequence_type(data_items)

    @classmethod
    def classified(cls, items: tuple[MaterializationInputItem, ...], unprojected_items: tuple[MaterializationInputItem, ...] = (), sequence_type: type | None = None, source_plane_projection: SourcePlaneProjectionContract | _MISSING_TYPE = MISSING) -> MaterializationInput:
        if isinstance(source_plane_projection, _MISSING_TYPE):
            source_plane_projection = SourcePlaneProjectionContract()
        return (
            IsSequenceMaterializationInput(items=items, unprojected_items=unprojected_items, sequence_type=sequence_type, source_plane_projection=source_plane_projection)
            if sequence_type is not None
            else cls(items=items, unprojected_items=unprojected_items, sequence_type=sequence_type, source_plane_projection=source_plane_projection)
        )

    def slices(self) -> tuple[MaterializationValue, ...]:
        if len(self.items) != 1:
            raise ValueError('TIFF stack materialization requires exactly one payload or an explicit payload sequence.')
        item = self.items[0]
        if not item.has_leading_plane_axis():
            return (item.data,)
        data = np.asarray(item.data)
        if data.ndim < 3 or data.shape[0] <= 0:
            raise ValueError(f'TIFF stack payload storage does not match its declared leading plane axis: shape {data.shape!r}.')
        return tuple((data[index] for index in range(data.shape[0])))


@dataclass(frozen=True)
class IsSequenceMaterializationInput(MaterializationInput):
    """MaterializationInput subtype where is_sequence holds."""

    def is_sequence(self) -> bool:
        return True

    def slices(self) -> tuple[MaterializationValue, ...]:
        return tuple((item.data for item in self.items))


class PathSuffixes:
    """Filename suffixes recognized by materialization path normalization."""

    ROI_ZIP: ClassVar[str] = ".roi.zip"
    ROI: ClassVar[str] = ".roi"
    PKL: ClassVar[str] = ".pkl"


class PathHelper:
    """Path helper parameterized by output options."""

    def __init__(self, base_path: str, options: FileOutputOptions):
        self.base_path = self._strip_path(base_path, options)
        self.parent = self.base_path.parent
        self.name = self.base_path.name

    @staticmethod
    def _strip_path(path: str, options: FileOutputOptions) -> Path:
        return Path(
            _cached_stripped_materialization_path(
                path,
                options.strip_pkl,
                options.strip_roi_suffix,
            )
        )

    def with_suffix(self, suffix: str) -> str:
        return str(self.parent / f"{self.name}{suffix}")

    def source_identity_base_path(self, options: FileOutputOptions) -> Path | None:
        """Return the source-identity base path when it already names this output."""
        suffix = options.primary_output_suffix
        return options.filename_identity.handle_source_identity_base_path(suffix, self)

    def primary_output_path(self, options: FileOutputOptions) -> str:
        """Return a writer output path, preserving matching source-identity paths."""
        source_path = self.source_identity_base_path(options)
        if source_path is not None:
            return str(source_path)
        return self.with_suffix(options.primary_output_suffix)

    def primary_output_basename(self, options: FileOutputOptions) -> str:
        """Return basename for derived outputs from the same writer."""
        source_path = self.source_identity_base_path(options)
        if source_path is None:
            return self.name
        return source_path.name[: -len(options.primary_output_suffix)]

    def related_output_path(
        self,
        options: FileOutputOptions,
        related_suffix: str,
    ) -> str:
        """Return a side output path sharing the primary output basename."""
        return str(
            self.parent / f"{self.primary_output_basename(options)}{related_suffix}"
        )

    def patterned_output_path(
        self,
        options: FileOutputOptions,
        pattern: str,
        *,
        index: int,
        preserve_single_source_output: bool = False,
    ) -> str:
        """Return an indexed output path using this writer's primary basename."""
        source_path = self.source_identity_base_path(options)
        if preserve_single_source_output and source_path is not None:
            return str(source_path)
        return str(
            self.parent
            / f"{self.primary_output_basename(options)}{pattern.format(index=index)}"
        )


@lru_cache(maxsize=65536)
def _cached_stripped_materialization_path(
    path: str,
    strip_pkl: bool,
    strip_roi_suffix: bool,
) -> str:
    """Return a materialization base path stripped according to writer flags."""
    p = Path(path)
    name = p.name

    name = name.removesuffix(PathSuffixes.ROI_ZIP)

    if strip_pkl and name.endswith(PathSuffixes.PKL):
        name = name[: -len(PathSuffixes.PKL)]
    if strip_roi_suffix and name.endswith(PathSuffixes.ROI):
        name = name[: -len(PathSuffixes.ROI)]

    return str(p.with_name(name))


class WriteModePathPolicy(ABC, metaclass=AutoRegisterMeta):
    """Apply existing-path policy for one write mode."""

    __registry_key__ = "write_mode"
    __skip_if_no_key__ = True

    write_mode: ClassVar[WriteMode | None] = None

    @abstractmethod
    def prepare_existing_path(
        self, saver: BackendSaver, backend: str, path: str
    ) -> None:
        """Prepare an already-existing backend path before saving."""


EMPTY_BACKEND_CALL_KWARGS = RawBackendKwargs()


class BackendSaver:
    """Centralized multi-backend saving."""

    def __init__(
        self,
        backends: list[str],
        filemanager: FileManager,
        backend_kwargs: NormalizedBackendKwargs,
        *,
        write_mode: WriteMode,
    ):
        self.backends = backends
        self.filemanager = filemanager
        self.backend_kwargs = backend_kwargs
        self.write_mode = write_mode

    def save_all(
        self,
        outputs: Sequence[Output],
    ) -> Mapping[str, tuple[Output, ...]]:
        saved_outputs: dict[str, tuple[Output, ...]] = {}
        for backend in self.backends:
            backend_instance = self.filemanager._get_backend(backend)
            output_acceptance = tuple(
                (
                    output,
                    backend_instance.accepts_payload(output.content, output.path),
                )
                for output in outputs
            )
            supported_outputs = tuple(
                output for output, accepted in output_acceptance if accepted
            )
            skipped_outputs = tuple(
                output for output, accepted in output_acceptance if not accepted
            )
            for output in skipped_outputs:
                logger.info(
                    "Skipping backend %s for unsupported materialization path %s",
                    backend,
                    output.path,
                )
            for output in supported_outputs:
                self._prepare_path(backend, backend_instance, output.path)
            if not supported_outputs:
                continue
            if backend in self.backend_kwargs:
                kwargs_payload = self.backend_kwargs[backend]
            else:
                kwargs_payload = EMPTY_BACKEND_CALL_KWARGS
            written_outputs: list[Output] = []
            for batch_outputs, kwargs in kwargs_payload.filemanager_batches(
                supported_outputs
            ):
                self.filemanager.save_batch(
                    [output.content for output in batch_outputs],
                    [output.path for output in batch_outputs],
                    backend,
                    **kwargs,
                )
                written_outputs.extend(batch_outputs)
            saved_outputs[backend] = tuple(written_outputs)
        return saved_outputs

    def _prepare_path(self, backend: str, backend_instance, path: str) -> None:
        if backend_instance.requires_filesystem_validation:
            self._prepare_filesystem_path(backend, path)

    def _prepare_filesystem_path(self, backend: str, path: str) -> None:
        self.filemanager.ensure_directory(
            str(source_path_identity(path).parent), backend
        )

        if not self.filemanager.exists(path, backend):
            return

        WriteModePathPolicy.__registry__[self.write_mode]().prepare_existing_path(
            self,
            backend,
            path,
        )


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
