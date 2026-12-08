from __future__ import annotations

from dataclasses import dataclass

from openhcs.core.context.processing_context import ExecutingContext
from openhcs.core.materialization.backend_saver import PathHelper, PathSuffixes
from openhcs.core.materialization.options import FileOutputOptions, ROIOptions
from openhcs.core.materialization.outputs import Output
from openhcs.core.materialization.roi_source_stems import SourceStemAuthority
from openhcs.core.payload.runtime_image_values import ImagePayloadMetadata
from openhcs.core.source.source_image_identity import SourceImageIdentity


@dataclass(frozen=True)
class ROIPathAuthority:
    """Name addressable ROI archives from source metadata."""

    source_stem_authority: SourceStemAuthority

    @classmethod
    def from_processing_context(
        cls,
        context: ExecutingContext | None,
    ) -> ROIPathAuthority:
        return cls(SourceStemAuthority.from_processing_context(context))

    def path(
        self,
        *,
        paths: PathHelper,
        options: ROIOptions,
        metadata: ImagePayloadMetadata,
        filename_identity: SourceImageIdentity | None,
        reference_source_stem: str,
        reference_metadata: ImagePayloadMetadata,
    ) -> str:
        source_stem = self.source_stem_authority.required_source_stem(
            metadata,
            filename_identity,
        )
        suffix = self.source_stem_authority.source_replacement_suffix(
            paths.name,
            metadata,
            reference_source_stem,
            reference_metadata,
        )
        if suffix is not None:
            path = str(paths.parent / f"{source_stem}{suffix}{options.roi_suffix}")
        else:
            path = str(paths.parent / f"{paths.name}_{source_stem}{options.roi_suffix}")
        if not path:
            raise RuntimeError("ROI path authority produced an empty path.")
        return path


@dataclass(frozen=True)
class ROIRequestBase(ROIPathAuthority):
    """Shared ROI materialization request facts."""

    paths: PathHelper
    options: ROIOptions


class ROICandidatePathAuthority:
    """Candidate paths emitted by ROI materialization."""

    @staticmethod
    def paths(options: FileOutputOptions, base_path: str) -> tuple[str, ...]:
        if not isinstance(options, ROIOptions):
            raise TypeError(
                "ROICandidatePathAuthority requires ROIOptions, "
                f"got {options.__class__.__name__}."
            )
        paths = PathHelper(base_path, options)
        return (
            paths.primary_output_path(options),
            paths.related_output_path(options, options.summary_suffix),
        )


class PrimaryPathAuthority:
    """Resolve the primary materialized path for writer outputs."""

    @staticmethod
    def first_output_path(outs: list[Output]) -> str:
        if outs:
            return outs[0].path
        return ""


class ROIPrimaryPathAuthority:
    """Resolve the user-visible primary path for ROI materialization outputs."""

    @staticmethod
    def primary_path(outs: list[Output]) -> str:
        for out in outs:
            if out.path.endswith(PathSuffixes.ROI_ZIP):
                return out.path
        return PrimaryPathAuthority.first_output_path(outs)


@dataclass(frozen=True)
class ROIMaterializationPathContext:
    """Path-selection facts derived from the projected ROI plane set."""

    source_stems: tuple[str, ...]
    metadata_items: tuple[ImagePayloadMetadata, ...]

    @property
    def reference_source_stem(self) -> str:
        return self.source_stems[0]

    @property
    def reference_metadata(self) -> ImagePayloadMetadata:
        return self.metadata_items[0]
