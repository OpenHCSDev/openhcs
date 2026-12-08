from __future__ import annotations

from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass, replace
from pathlib import Path, PurePosixPath, PureWindowsPath
from types import MappingProxyType
from typing import ClassVar, TypeAlias

import numpy as np

from openhcs.core.materialization.backend_saver import (
    BackendSaver,
    NormalizedBackendKwargs,
    PathHelper,
    WriteModePathPolicy,
)
from openhcs.core.materialization.constants import WriteMode
from openhcs.core.materialization.contracts import (
    _WRITERS_BY_OPTIONS,
    MaterializationContext,
    MaterializationSpec,
    WriterSpec,
)
from openhcs.core.materialization.input_projections import (
    MaterializationInput,
    MaterializationSourceProjection,
)
from openhcs.core.materialization.options import (
    _NAMED_PATH_BACKREFERENCE,
    _PATH_TEMPLATE_FORMATTER,
    FileOutputOptions,
    ImageFileOptions,
    TextOptions,
    TiffStackOptions,
)
from openhcs.core.materialization.outputs import (
    BackendCallKwargs,
    MaterializationValue,
    Output,
    SavedMaterializationOutputs,
    SourceSegmentAuthority,
    TextOutput,
)
from openhcs.core.payload.image_file_serialization import ImageFileFormat


@dataclass(frozen=True)
class BackendKwargsAbsent:
    """Default backend kwargs variant for callers that do not provide overrides."""

    def items(self) -> tuple[()]:
        return ()


BackendKwargsValue: TypeAlias = "BackendCallKwargs | Mapping[str, MaterializationValue]"


BackendKwargs: TypeAlias = dict[str, BackendKwargsValue]


BackendKwargsInput = BackendKwargs | BackendKwargsAbsent


class IdentityMaterializationSourceProjection(MaterializationSourceProjection):
    """No source option was declared; writers consume the payload directly."""

    source_type = type(None)

    @classmethod
    def build(cls, source: None) -> IdentityMaterializationSourceProjection:
        del source
        return cls()

    def project(self, value: MaterializationValue) -> MaterializationValue:
        return value


@dataclass(frozen=True)
class SourcePathSegments:
    """Validated dotted source path segments."""

    segments: tuple[str, ...]

    @classmethod
    def from_text(cls, source: str) -> SourcePathSegments:
        segments = tuple(source.split("."))
        if "" in segments:
            raise ValueError("Materialization source path contains an empty segment.")
        return cls(segments)


@dataclass(frozen=True)
class DottedMaterializationSourceProjection(MaterializationSourceProjection):
    """Source option declared as a dotted path into the input payload."""

    source_type = str
    source_path: SourcePathSegments

    @classmethod
    def build(cls, source: str) -> DottedMaterializationSourceProjection:
        return cls(SourcePathSegments.from_text(source))

    def project(self, value: MaterializationValue) -> MaterializationValue:
        projected = value
        for segment in self.source_path.segments:
            projected = SourceSegmentAuthority.resolve(projected, segment)
        return projected


class MaterializationCandidatePathAuthority:
    """Project writer options to the output paths a backend may see."""

    @staticmethod
    def single_output(options: FileOutputOptions, base_path: str) -> tuple[str, ...]:
        paths = PathHelper(base_path, options)
        return (paths.primary_output_path(options),)


class TiffStackCandidatePathAuthority:
    """Candidate paths emitted by TIFF stack materialization."""

    @staticmethod
    def paths(options: FileOutputOptions, base_path: str) -> tuple[str, ...]:
        if not isinstance(options, TiffStackOptions):
            raise TypeError(
                "TiffStackCandidatePathAuthority requires TiffStackOptions, "
                f"got {options.__class__.__name__}."
            )
        paths = PathHelper(base_path, options)
        return (
            paths.patterned_output_path(
                options,
                options.slice_pattern,
                index=0,
                preserve_single_source_output=True,
            ),
            paths.related_output_path(options, options.summary_suffix),
        )


class OverwritePathPolicy(WriteModePathPolicy):
    write_mode = WriteMode.OVERWRITE

    def prepare_existing_path(
        self, saver: BackendSaver, backend: str, path: str
    ) -> None:
        saver.filemanager.delete(path, backend)


class ErrorPathPolicy(WriteModePathPolicy):
    write_mode = WriteMode.ERROR

    def prepare_existing_path(
        self, saver: BackendSaver, backend: str, path: str
    ) -> None:
        raise FileExistsError(
            f"Refusing to overwrite existing path: {path} ({backend})"
        )


class BackendKwargsAuthority:
    """Normalize absent/present backend kwargs variants."""

    @staticmethod
    def normalize(backend_kwargs: BackendKwargsInput) -> NormalizedBackendKwargs:
        return {
            backend: BackendCallKwargs.from_value(value)
            for backend, value in backend_kwargs.items()
        }


class SingleFileWriterAuthority:
    """Create writers for formats that produce one file from one payload."""

    @staticmethod
    def writer(
        render: Callable,
        *,
        validate_payload: Callable | None = None,
    ) -> Callable:
        def write(
            data: MaterializationValue, options, ctx: MaterializationContext
        ) -> list[Output]:
            materialization_input = MaterializationInput.from_value(data, options)
            payload = materialization_input.data
            if validate_payload is not None:
                validate_payload(payload, options)
            return [
                TextOutput(
                    path=ctx.paths(options).primary_output_path(options),
                    content=render(payload, options),
                )
            ]

        return write


class TextPayloadAuthority:
    """Validate text materialization payloads."""

    @staticmethod
    def validate(payload: MaterializationValue, options: TextOptions) -> None:
        del options
        if not isinstance(payload, str):
            raise TypeError(
                f"TextOptions expects a str payload, got {payload.__class__.__name__}"
            )


def _normalized_relative_materialization_path(value: object) -> PurePosixPath:
    """Validate and normalize one platform-neutral relative output path."""
    if not isinstance(value, str):
        raise TypeError("Materialization relative path must be a string.")
    if not value:
        raise ValueError("Materialization relative path cannot be empty.")
    if PurePosixPath(value).is_absolute() or PureWindowsPath(value).is_absolute():
        raise ValueError(f"Materialization path must be relative: {value!r}.")
    normalized = PurePosixPath(value.replace("\\", "/"))
    if ".." in normalized.parts:
        raise ValueError(
            f"Materialization relative path cannot traverse parents: {value!r}."
        )
    if str(normalized) in {"", "."}:
        raise ValueError("Materialization relative path cannot be empty.")
    return normalized


def _relative_materialization_output_path(
    base_path: str,
    relative_path: PurePosixPath,
) -> str:
    return str(Path(base_path).parent.joinpath(*relative_path.parts))


def _image_template_candidate_path(template: str) -> PurePosixPath:
    candidate = _NAMED_PATH_BACKREFERENCE.sub(
        lambda match: match.group("name"),
        template,
    )
    candidate = _format_image_sequence_index(candidate, 1)
    return _normalized_relative_materialization_path(candidate)


def _format_image_sequence_index(template: str, sequence_index: int) -> str:
    """Expand the sole generic per-item field accepted by image templates."""

    field_names = tuple(
        field_name
        for _literal, field_name, _format_spec, _conversion in (
            _PATH_TEMPLATE_FORMATTER.parse(template)
        )
        if field_name is not None
    )
    unsupported = tuple(
        field_name for field_name in field_names if field_name != "index"
    )
    if unsupported:
        raise ValueError(
            "Image materialization path template contains unsupported format "
            f"fields: {unsupported!r}."
        )
    return template.format(index=sequence_index)


class ImageFileCandidatePathAuthority:
    """Project image-file options to their compile-time backend-routing path."""

    @staticmethod
    def paths(options: FileOutputOptions, base_path: str) -> tuple[str, ...]:
        if not isinstance(options, ImageFileOptions):
            raise TypeError(
                "ImageFileCandidatePathAuthority requires ImageFileOptions."
            )
        template = options.relative_path_template
        if template is not None:
            candidate = _relative_materialization_output_path(
                base_path,
                _image_template_candidate_path(template),
            )
        else:
            candidate = PathHelper(base_path, options).primary_output_path(options)
        ImageFileFormat.require_path(candidate)
        return (candidate,)


class TiffArrayAuthority:
    """Own array inspection and normalization for TIFF stack materialization."""

    UINT8_DTYPE: ClassVar[np.dtype] = np.dtype("uint8")

    @classmethod
    def output_array(
        cls,
        value: MaterializationValue,
        options: TiffStackOptions,
    ) -> MaterializationValue:
        if options.normalize_uint8:
            return cls.as_uint8(value)
        return value

    @classmethod
    def as_uint8(cls, value: MaterializationValue) -> MaterializationValue:
        array = np.asarray(value)
        if array.dtype == cls.UINT8_DTYPE:
            return value
        max_val = cls.max_value(array)
        if max_val <= 1.0:
            return (array * 255).astype(cls.UINT8_DTYPE)
        return array.astype(cls.UINT8_DTYPE)

    @staticmethod
    def max_value(array: np.ndarray) -> float:
        if array.size == 0:
            return 0.0
        return float(np.max(array))

    @staticmethod
    def dtype_name(value: MaterializationValue) -> str:
        if value is None:
            return "unknown"
        return str(np.asarray(value).dtype)

    @staticmethod
    def shape_text(value: MaterializationValue) -> str:
        if value is None:
            return "unknown"
        return str(np.shape(value))


class BackendSequenceAuthority:
    """Normalize materialization backend declarations."""

    @staticmethod
    def normalize(backends: Sequence[str] | str) -> list[str]:
        if isinstance(backends, str):
            return [backends]
        return list(backends)


class AllowedBackendsAuthority:
    """Validate materialization backends against the spec allow-list."""

    @staticmethod
    def validate(spec: MaterializationSpec, backends: list[str]) -> None:
        invalid = spec.disallowed_backends(backends)
        if invalid:
            raise ValueError(
                f"Backend(s) {invalid} not in allowed backends for this spec: "
                f"{spec.allowed_backends}"
            )


@dataclass(frozen=True)
class MaterializationBatch:
    """One rendered writer batch shared by saving and immediate publication."""

    context: MaterializationContext
    output_groups: tuple[tuple[WriterSpec, tuple[Output, ...]], ...]
    primary: int

    @classmethod
    def render(
        cls,
        spec: MaterializationSpec,
        data: MaterializationValue,
        context: MaterializationContext,
    ) -> MaterializationBatch:
        context = replace(context, materialization_spec=spec)
        groups = tuple(
            (
                writer,
                tuple(
                    context.apply_output_context(output)
                    for output in writer.outputs(data, options, context)
                ),
            )
            for options in spec.outputs
            for writer in (_WRITERS_BY_OPTIONS[options.__class__],)
        )
        return cls(context=context, output_groups=groups, primary=spec.primary)

    @property
    def outputs(self) -> tuple[Output, ...]:
        return tuple(
            output for _writer, outputs in self.output_groups for output in outputs
        )

    @property
    def primary_path(self) -> str:
        writer, outputs = self.output_groups[self.primary]
        return writer.primary_path(list(outputs))

    def save(self) -> SavedMaterializationOutputs:
        """Return only outputs accepted and successfully saved by each backend."""
        saved: dict[str, tuple[Output, ...]] = {}
        saver = self.context.saver
        for _writer, outputs in self.output_groups:
            for backend, saved_outputs in saver.save_all(outputs).items():
                saved[backend] = (*saved.get(backend, ()), *saved_outputs)
        return SavedMaterializationOutputs(MappingProxyType(saved))
