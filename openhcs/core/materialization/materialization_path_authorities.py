from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path, PurePosixPath, PureWindowsPath

from arraypipe.materialization.constants import WriteMode

from openhcs.core.materialization.backend_saver import (
    BackendSaver,
    PathHelper,
    WriteModePathPolicy,
)
from openhcs.core.materialization.input_projections import MaterializationSourceProjection
from openhcs.core.materialization.options import (
    _NAMED_PATH_BACKREFERENCE,
    _PATH_TEMPLATE_FORMATTER,
    FileOutputOptions,
    ImageFileOptions,
    TiffStackOptions,
)
from openhcs.core.materialization.outputs import (
    MaterializationValue,
    Output,
    SourceSegmentAuthority,
)
from openhcs.core.payload.image_file_serialization import ImageFileFormat


class PrimaryPathAuthority:
    """Resolve the primary materialized path for writer outputs."""

    @staticmethod
    def first_output_path(outs: list[Output]) -> str:
        if outs:
            return outs[0].path
        return ""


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
