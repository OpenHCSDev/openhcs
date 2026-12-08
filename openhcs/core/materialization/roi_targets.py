"""ROI archive identity, source-stem resolution, and target coalescing policies."""

from __future__ import annotations

import logging
from abc import abstractmethod
from collections.abc import Mapping, Sequence
from dataclasses import dataclass
from pathlib import Path
from typing import ClassVar, TypeAlias

import numpy as np
from metaclass_registry.strategies import (
    AlwaysMatchesContextMixin,
    MostDerivedContextStrategyMixin,
)

from openhcs._presence import OptionalPresence
from openhcs.core.axes.axis_declarations import Axis
from openhcs.core.axes.component_set import ComponentSet
from openhcs.core.context.processing_context import ExecutingContext
from openhcs.core.dataset_sources.interfaces import FilenameParser
from openhcs.core.materialization.contracts import (
    MaterializationContext,
    MaterializationInput,
    MaterializationInputItem,
    MaterializationTargetIdentityFields,
    PathHelper,
    PathSuffixes,
    SourceStemAuthoritySelection,
)
from openhcs.core.materialization.options import FileOutputOptions, ROIOptions
from openhcs.core.materialization.outputs import MaterializationValue, Output
from openhcs.core.payload.runtime_image_values import ImagePayloadMetadata
from openhcs.core.payload.runtime_plane_projection import RuntimeSlicePlaneAxis
from openhcs.core.source.source_image_provenance import (
    SourceComponentMetadata,
    SourceImageIdentity,
)
from openhcs.core.source.source_path_identity import source_path_identity
from openhcs.core.source.source_spatial_domain import SourceSpatialDomain

logger = logging.getLogger(__name__)


SourceComponentIdentity: TypeAlias = tuple[tuple[str, str], ...]


class ROIMaterializationSourceSpatialDomain:
    """Resolve the source-spatial domain used by ROI extraction."""

    def domain_for_item(self, item: MaterializationInputItem) -> SourceSpatialDomain:
        metadata_domain = item.metadata.source_spatial_domain.with_value_name(
            "ROI materialization source image",
        )
        return metadata_domain.with_undeclared_shape_from(
            lambda: item.metadata.spatial_shape_yx(item.data)
        )

    def domain_for_target(
        self,
        target: ROIMaterializationTarget,
    ) -> SourceSpatialDomain:
        """Return the one exact source domain represented by an ROI archive."""

        domains = tuple(self.domain_for_item(item) for item in target.items)
        if not domains:
            return SourceSpatialDomain(value_name="ROI materialization source image")
        domain_keys = {(domain.origin_yx, domain.source_shape_yx) for domain in domains}
        if len(domain_keys) != 1:
            raise ValueError(
                f"ROI archive {target.archive.path!r} cannot represent conflicting "
                f"source-spatial domains {tuple(domain_keys)!r}."
            )
        return domains[0]


@dataclass(frozen=True)
class SourceComponentMetadataStemAuthority:
    """Construct source stems from component metadata through the filename parser."""

    parser: FilenameParser

    def stem(self, metadata: SourceComponentMetadata) -> str:
        return Path(
            self.parser.construct_filename(
                self.parser.bind_component_values(
                    self.component_values(metadata),
                    extension=self.required_extension(metadata),
                )
            )
        ).stem

    @staticmethod
    def required_extension(metadata: SourceComponentMetadata) -> str:
        if "extension" not in metadata:
            raise ValueError(
                "Component-addressed ROI paths require source component metadata "
                "to include an extension."
            )
        return str(metadata["extension"])

    @staticmethod
    def component_values(
        metadata: Mapping[str, MaterializationValue],
    ) -> dict[str, MaterializationValue]:
        return {
            str(key): value
            for key, value in metadata.items()
            if str(key) != "extension"
        }


class SourceStemAuthority(MostDerivedContextStrategyMixin[SourceStemAuthoritySelection]):
    """Resolve the stream/materialization source stem for ROI path ownership."""

    authority_key_axis: ClassVar[str] = "authority_key"
    __registry_key__ = authority_key_axis
    __skip_if_no_key__ = True

    authority_key: ClassVar[str | None] = None
    strategy_key_attr: ClassVar[str] = authority_key_axis

    @classmethod
    def from_processing_context(
        cls,
        context: ExecutingContext | None,
    ) -> SourceStemAuthority:
        return cls.for_context(
            SourceStemAuthoritySelection.from_processing_context(context),
            error_subject="source-stem authority selection",
        )

    @classmethod
    def build_for_context(
        cls,
        selection: SourceStemAuthoritySelection,
    ) -> SourceStemAuthority:
        """Build an authority after context selection."""
        del selection
        return cls()

    def required_source_stem(
        self,
        metadata: ImagePayloadMetadata,
        filename_identity: SourceImageIdentity | None = None,
    ) -> str:
        source_stem = SourceStemResolutionPolicy.for_context(
            metadata,
            error_subject="source-stem metadata resolution",
        ).source_stem(self, metadata, filename_identity)
        if source_stem is None:
            raise ValueError(
                "ROI source-stem path policy requires metadata.source_path or "
                "metadata.source_component_metadata."
            )
        return source_stem

    def source_replacement_suffix(
        self,
        path_name: str,
        metadata: ImagePayloadMetadata,
        reference_source_stem: str,
        reference_metadata: ImagePayloadMetadata,
    ) -> str | None:
        for source_stem in self.source_replacement_stems(
            path_name,
            metadata,
            reference_source_stem,
            reference_metadata,
        ):
            if path_name.startswith(source_stem):
                return path_name[len(source_stem) :]
        return None

    def source_replacement_stems(
        self,
        path_name: str,
        metadata: ImagePayloadMetadata,
        reference_source_stem: str,
        reference_metadata: ImagePayloadMetadata,
    ) -> tuple[str, ...]:
        del path_name, metadata, reference_metadata
        return (reference_source_stem,)

    @abstractmethod
    def source_component_metadata_stem(
        self,
        metadata: SourceComponentMetadata,
        filename_identity: SourceImageIdentity | None = None,
    ) -> str:
        """Return the source stem for component-addressed metadata."""


class SourceStemResolutionPolicy(MostDerivedContextStrategyMixin[ImagePayloadMetadata]):
    """Resolve source-stem inputs through MRO precedence over payload metadata."""

    @abstractmethod
    def source_stem(
        self,
        authority: SourceStemAuthority,
        metadata: ImagePayloadMetadata,
        filename_identity: SourceImageIdentity | None,
    ) -> str | None:
        """Return this source-stem case's projection."""


class MissingSourceStemResolutionPolicy(
    AlwaysMatchesContextMixin[ImagePayloadMetadata],
    SourceStemResolutionPolicy,
):
    """No addressable source identity is present."""

    strategy_key = "missing"

    def source_stem(
        self,
        authority: SourceStemAuthority,
        metadata: ImagePayloadMetadata,
        filename_identity: SourceImageIdentity | None,
    ) -> str | None:
        del authority, metadata, filename_identity
        return None


class ComponentMetadataSourceStemResolutionPolicy(MissingSourceStemResolutionPolicy):
    """Component metadata is addressable through the selected source-stem authority."""

    strategy_key = "component_metadata"

    def matches(self, context: ImagePayloadMetadata) -> bool:
        return context.source_provenance.scalar_source_identity.has_component_metadata()

    def source_stem(
        self,
        authority: SourceStemAuthority,
        metadata: ImagePayloadMetadata,
        filename_identity: SourceImageIdentity | None,
    ) -> str:
        component_metadata = (
            metadata.source_provenance.scalar_source_identity.component_metadata
        )
        if component_metadata is None:
            raise ValueError(
                "Component metadata source-stem policy requires scalar "
                "source_component_metadata."
            )
        return authority.source_component_metadata_stem(
            component_metadata,
            filename_identity,
        )


class SourcePathSourceStemResolutionPolicy(ComponentMetadataSourceStemResolutionPolicy):
    """Source path identity has precedence over component-derived filenames."""

    strategy_key = "source_path"

    def matches(self, context: ImagePayloadMetadata) -> bool:
        return bool(context.source_provenance.scalar_source_identity.path)

    def source_stem(
        self,
        authority: SourceStemAuthority,
        metadata: ImagePayloadMetadata,
        filename_identity: SourceImageIdentity | None,
    ) -> str:
        del authority, filename_identity
        return source_path_identity(
            metadata.source_provenance.scalar_source_identity.path
        ).stem


@dataclass(frozen=True)
class PathOnlySourceStemAuthority(
    AlwaysMatchesContextMixin[SourceStemAuthoritySelection],
    SourceStemAuthority,
):
    """Resolve ROI source stems when no filename parser exists in the context."""

    authority_key = "path_only"

    def source_component_metadata_stem(
        self,
        metadata: SourceComponentMetadata,
        filename_identity: SourceImageIdentity | None = None,
    ) -> str:
        del metadata, filename_identity
        raise ValueError(
            "Component-addressed ROI paths require a filename parser in the "
            "materialization context."
        )


@dataclass(frozen=True)
class ParserBackedSourceStemAuthority(PathOnlySourceStemAuthority):
    """Resolve ROI source stems from paths or parser-readable component metadata."""

    authority_key = "parser_backed"
    parser: FilenameParser

    @classmethod
    def matches_context(
        cls,
        context: SourceStemAuthoritySelection,
    ) -> bool:
        return context.has_parser()

    @classmethod
    def build_for_context(
        cls,
        context: SourceStemAuthoritySelection,
    ) -> ParserBackedSourceStemAuthority:
        return cls(parser=context.required_parser())

    def source_replacement_stems(
        self,
        path_name: str,
        metadata: ImagePayloadMetadata,
        reference_source_stem: str,
        reference_metadata: ImagePayloadMetadata,
    ) -> tuple[str, ...]:
        return (
            *super(ParserBackedSourceStemAuthority, self).source_replacement_stems(
                path_name,
                metadata,
                reference_source_stem,
                reference_metadata,
            ),
            *self.path_component_prefix_stems(path_name, reference_metadata),
        )

    def path_component_prefix_stems(
        self,
        path_name: str,
        metadata: ImagePayloadMetadata,
    ) -> tuple[str, ...]:
        component_metadata = (
            metadata.source_provenance.scalar_source_identity.component_metadata
        )
        if component_metadata is None:
            return ()

        return tuple(
            SourceComponentMetadataStemAuthority(self.parser).stem(
                parsed.wire_mapping()
            )
            for extension in self.path_parse_extensions(metadata)
            for parsed in (self.parser.parse_filename(f"{path_name}{extension}"),)
            if parsed is not None
            and self.parsed_components_match_metadata(parsed, component_metadata)
        )

    def path_parse_extensions(self, metadata: ImagePayloadMetadata) -> tuple[str, ...]:
        source_identity = metadata.source_provenance.scalar_source_identity
        extension = source_identity.filename_extension
        if extension is None:
            extension = source_identity.with_parsed_path_components(
                self.parser
            ).filename_extension
        return () if extension is None else (extension,)

    @staticmethod
    def parsed_components_match_metadata(
        parsed: FilenameParseResult,
        metadata: SourceComponentMetadata,
    ) -> bool:
        return all(
            component.name in metadata
            and ParserBackedSourceStemAuthority.component_values_match(
                parsed_value,
                metadata[component.name],
            )
            for component, parsed_value in parsed.declared_values()
        )

    @staticmethod
    def component_values_match(
        left: MaterializationValue,
        right: MaterializationValue,
    ) -> bool:
        return left == right or str(left) == str(right)

    def source_component_metadata_stem(
        self,
        metadata: SourceComponentMetadata,
        filename_identity: SourceImageIdentity | None = None,
    ) -> str:
        if filename_identity is not None:
            metadata = (
                SourceImageIdentity(
                    component_metadata=metadata,
                )
                .with_missing_from(filename_identity)
                .component_metadata
            )
            if metadata is None:
                raise RuntimeError(
                    "Filename identity resolution lost source component metadata."
                )
        return SourceComponentMetadataStemAuthority(self.parser).stem(
            metadata,
        )


@dataclass(frozen=True)
class ROIMaterializationArchiveIdentity:
    """Archive path plus stream-visible source identity for one ROI output."""

    path: str
    source_identity: SourceImageIdentity | None = None

    @classmethod
    def from_metadata(
        cls,
        *,
        path: str,
        metadata: ImagePayloadMetadata | None,
    ) -> ROIMaterializationArchiveIdentity:
        source_identity = next(
            (
                present_metadata.source_provenance.scalar_source_identity
                for present_metadata in OptionalPresence.from_optional(metadata)
            ),
            None,
        )
        return cls(path=path, source_identity=source_identity)

    @property
    def component_address_identity(self) -> SourceComponentIdentity | None:
        if self.source_identity is None:
            return None
        return self.source_identity.identity[1]

    @property
    def source_stem_identity(self) -> str | None:
        if self.source_identity is None:
            return None
        if self.component_address_identity is not None:
            return None
        source_path = self.source_identity.path
        if source_path:
            return source_path_identity(source_path).stem
        return None

    @property
    def source_component_metadata(self) -> SourceComponentMetadata | None:
        if self.source_identity is None:
            return None
        return self.source_identity.component_metadata

    @property
    def source_identity_completeness(self) -> tuple[bool, bool]:
        """Rank stream identities by how much source identity they preserve."""
        return (
            self.source_identity is not None,
            self.component_address_identity is not None,
        )

    def compatible_with(
        self,
        other: ROIMaterializationArchiveIdentity,
    ) -> bool:
        if self.path != other.path:
            return False
        # The first facet both identities declare decides; an identity that
        # declares none is compatible with any.
        for mine, theirs in zip(
            self._identity_facets(), other._identity_facets(), strict=True
        ):
            if mine is not None and theirs is not None:
                return mine == theirs
        return True

    def _identity_facets(self) -> tuple[object | None, object | None]:
        return (self.component_address_identity, self.source_stem_identity)

    def merge_with(
        self,
        other: ROIMaterializationArchiveIdentity,
    ) -> ROIMaterializationArchiveIdentity:
        self._require_compatible(other)
        return max(
            (self, other),
            key=lambda identity: identity.source_identity_completeness,
        )

    def _require_compatible(
        self,
        other: ROIMaterializationArchiveIdentity,
    ) -> None:
        if self.compatible_with(other):
            return
        raise ValueError(
            "ROI materialization produced conflicting stream identities for "
            f"archive path {self.path!r}."
        )


@dataclass(frozen=True)
class ROIMaterializationTarget:
    """One ROI archive output with the label planes it owns."""

    archive: ROIMaterializationArchiveIdentity
    items: tuple[MaterializationInputItem, ...]

    def with_archive_source_identity(
        self,
        source_identity: SourceImageIdentity,
    ) -> ROIMaterializationTarget:
        return type(self)(
            archive=ROIMaterializationArchiveIdentity(
                path=self.archive.path,
                source_identity=source_identity,
            ),
            items=self.items,
        )

    def merge_with(
        self,
        other: ROIMaterializationTarget,
    ) -> ROIMaterializationTarget:
        return ROIMaterializationTarget(
            archive=self.archive.merge_with(other.archive),
            items=self.items + other.items,
        )


ROIMaterializationTargets = tuple[ROIMaterializationTarget, ...]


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


@dataclass(frozen=True)
class ROIMaterializationTargetRequest(MaterializationTargetIdentityFields, ROIRequestBase):
    """Input facts needed to derive ROI archive targets."""

    materialization_input: MaterializationInput

    @classmethod
    def from_context(
        cls,
        data: MaterializationValue,
        options: ROIOptions,
        context: MaterializationContext,
    ) -> ROIMaterializationTargetRequest:
        return cls(
            paths=context.paths(options),
            options=options,
            source_stem_authority=SourceStemAuthority.from_processing_context(
                context.context
            ),
            materialization_input=MaterializationInput.from_runtime_slice_projected_value(
                data, options
            ),
            artifact_source_identity=context.artifact_source_identity,
            artifact_filename_identity=context.artifact_filename_identity,
            output_plan=context.output_plan,
            pipeline_position=context.pipeline_position,
        )

    @property
    def summary_path(self) -> str:
        return self.paths.related_output_path(self.options, self.options.summary_suffix)

    def projected_path(
        self,
        *,
        metadata: ImagePayloadMetadata,
        reference_source_stem: str,
        reference_metadata: ImagePayloadMetadata,
    ) -> str:
        """Name one projected plane from its source and compiled artifact identity."""

        if self.pipeline_position is None:
            return self.path(
                paths=self.paths,
                options=self.options,
                metadata=metadata,
                filename_identity=self.artifact_filename_identity,
                reference_source_stem=reference_source_stem,
                reference_metadata=reference_metadata,
            )
        source_stem = self.source_stem_authority.required_source_stem(
            metadata,
            self.artifact_filename_identity,
        )
        return str(
            self.paths.parent
            / (
                f"{source_stem}_{self.output_plan.name}"
                f"_step{self.pipeline_position}{self.options.roi_suffix}"
            )
        )

    @property
    def source_identity_set(self) -> ROIPlaneSourceIdentitySet:
        return ROIPlaneSourceIdentitySet(self.materialization_input)

    @property
    def requires_projected_targeting(self) -> bool:
        return self.source_identity_set.requires_projected_targeting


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


class ROIMaterializationTargetPolicy(MostDerivedContextStrategyMixin[ROIMaterializationTargetRequest]):
    """Registered target selection policy for ROI materialization."""

    @abstractmethod
    def targets(
        self,
        request: ROIMaterializationTargetRequest,
    ) -> ROIMaterializationTargets:
        """Return ROI archive targets for the request."""


@dataclass(frozen=True)
class ROIPlaneSourceIdentitySet:
    """Source identities available for a runtime-slice-projected ROI plane set."""

    materialization_input: MaterializationInput

    @property
    def items(self) -> tuple[MaterializationInputItem, ...]:
        return self.materialization_input.items

    @property
    def identities(self) -> tuple:
        return tuple(
            item.metadata.source_provenance.scalar_source_identity.identity
            for item in self.items
        )

    @property
    def missing_indices(self) -> tuple[int, ...]:
        return tuple(
            index
            for index, identity in enumerate(self.identities)
            if identity == (None, None)
        )

    @property
    def has_addressable_identity(self) -> bool:
        return any(identity != (None, None) for identity in self.identities)

    @property
    def has_single_component_address(self) -> bool:
        if len(self.items) != 1:
            return False
        metadata = self.items[0].metadata
        return metadata.source_provenance.scalar_source_identity.has_component_metadata()

    @property
    def requires_source_identity(self) -> bool:
        return (
            self.materialization_input.source_plane_projection.requires_source_identity
        )

    @property
    def requires_projected_targeting(self) -> bool:
        return len(self.items) > 1 and (
            self.has_addressable_identity or self.requires_source_identity
        )

    def validate_projected_targeting(self) -> None:
        if not self.missing_indices:
            return
        if self.has_addressable_identity or self.requires_source_identity:
            raise ValueError(
                "Projected ROI planes require per-plane source identity; planes "
                f"{self.missing_indices!r} have neither source_path nor "
                "source_component_metadata."
            )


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


class CombinedROIMaterializationTargetPolicy(
    AlwaysMatchesContextMixin[ROIMaterializationTargetRequest],
    ROIMaterializationTargetPolicy,
):
    """Single archive behavior for ROI payloads without addressable planes."""

    strategy_key = "combined"

    def targets(
        self,
        request: ROIMaterializationTargetRequest,
    ) -> ROIMaterializationTargets:
        return (
            ROIMaterializationTarget(
                archive=ROIMaterializationArchiveIdentity(
                    request.paths.primary_output_path(request.options)
                ),
                items=request.materialization_input.unprojected_items,
            ),
        )


class ComponentAddressedCombinedROIMaterializationTargetPolicy(
    CombinedROIMaterializationTargetPolicy
):
    """Single archive behavior that preserves stream component identity."""

    strategy_key = "component_addressed_combined"

    def matches(self, request: ROIMaterializationTargetRequest) -> bool:
        return request.source_identity_set.has_single_component_address

    def targets(
        self,
        request: ROIMaterializationTargetRequest,
    ) -> ROIMaterializationTargets:
        item = request.materialization_input.items[0]
        return (
            ROIMaterializationTarget(
                archive=ROIMaterializationArchiveIdentity.from_metadata(
                    path=request.paths.primary_output_path(request.options),
                    metadata=item.metadata,
                ),
                items=(item,),
            ),
        )


class ProjectedROIMaterializationTargetPolicy(CombinedROIMaterializationTargetPolicy):
    """Use one archive per runtime-slice-projected ROI plane."""

    strategy_key = "projected"

    def matches(self, request: ROIMaterializationTargetRequest) -> bool:
        return request.requires_projected_targeting

    def targets(
        self,
        request: ROIMaterializationTargetRequest,
    ) -> ROIMaterializationTargets:
        items = request.materialization_input.items
        request.source_identity_set.validate_projected_targeting()
        path_context = ROIMaterializationPathContext(
            source_stems=tuple(
                request.source_stem_authority.required_source_stem(
                    item.metadata,
                    request.artifact_filename_identity,
                )
                for item in items
            ),
            metadata_items=tuple(item.metadata for item in items),
        )
        return tuple(
            ROIMaterializationTarget(
                archive=ROIMaterializationArchiveIdentity.from_metadata(
                    path=request.projected_path(
                        metadata=item.metadata,
                        reference_source_stem=path_context.reference_source_stem,
                        reference_metadata=path_context.reference_metadata,
                    ),
                    metadata=item.metadata,
                ),
                items=(item,),
            )
            for item in items
        )


class ROIMaterializationTargetCoalescer:
    """Coalesce repeated ROI targets without allowing path identity conflicts."""

    def coalesce(
        self,
        targets: ROIMaterializationTargets,
        *,
        common_source_identity: SourceImageIdentity | None = None,
    ) -> ROIMaterializationTargets:
        targets_by_path: dict[str, ROIMaterializationTarget] = {}

        for target in targets:
            path = target.archive.path
            if path in targets_by_path:
                existing = targets_by_path[path]
                if (
                    common_source_identity is not None
                    and not existing.archive.compatible_with(target.archive)
                ):
                    existing = existing.with_archive_source_identity(
                        common_source_identity
                    )
                    target = target.with_archive_source_identity(common_source_identity)
                targets_by_path[path] = existing.merge_with(target)
                continue
            targets_by_path[path] = target

        coalesced = tuple(targets_by_path.values())
        if len(coalesced) != len(targets):
            logger.info(
                "ROI materialization coalesced %d target(s) into %d archive(s)",
                len(targets),
                len(coalesced),
            )
        return coalesced


class ROIMaterializationTargetAuthority:
    """Resolve ROI archive targets through registered cardinality policies."""

    def __init__(self) -> None:
        self._coalescer = ROIMaterializationTargetCoalescer()

    def targets(
        self,
        request: ROIMaterializationTargetRequest,
    ) -> ROIMaterializationTargets:
        policy = ROIMaterializationTargetPolicy.for_context(
            request,
            error_subject="ROI materialization target",
        )
        targets = self._coalescer.coalesce(
            policy.targets(request),
            common_source_identity=request.artifact_source_identity,
        )
        self._log_targets(targets)
        return targets

    @staticmethod
    def _log_targets(targets: ROIMaterializationTargets) -> None:
        if len(targets) <= 1:
            return
        logger.info(
            "ROI materialization split into %d addressable archive(s): %s",
            len(targets),
            [
                {
                    "path": target.archive.path,
                    "component_metadata": target.archive.source_component_metadata,
                }
                for target in targets
            ],
        )


_ROI_MATERIALIZATION_TARGETS = ROIMaterializationTargetAuthority()


class ROIMaterializationPlaneMetadataAuthority:
    """Declare ROI-local plane metadata from the compiled output plane domain."""

    @staticmethod
    def metadata_for_target(
        target: ROIMaterializationTarget,
        variable_components: Sequence[type[Axis]],
        metadata: ImagePayloadMetadata,
    ) -> ImagePayloadMetadata:
        components = ComponentSet.of(variable_components).as_tuple()
        if not components:
            return metadata
        if len(target.items) != 1:
            if any(np.ndim(item.data) > 2 for item in target.items):
                raise ValueError(
                    "ROI output plane components require one unprojected stack "
                    "per materialization target."
                )
            return metadata

        item = target.items[0]
        local_plane_shape = tuple(int(size) for size in np.shape(item.data)[:-2])
        if not local_plane_shape:
            return metadata
        if len(local_plane_shape) != len(components):
            raise ValueError(
                "ROI output plane component rank does not match the materialized "
                f"label stack: {components!r} for {local_plane_shape!r}."
            )

        local_plane_count = 1
        for extent in local_plane_shape:
            local_plane_count *= extent
        source_plane_count = metadata.source_provenance.source_plane_count
        if source_plane_count not in (0, local_plane_count):
            raise ValueError(
                "ROI output source-plane provenance does not match its materialized "
                f"label stack: {source_plane_count} != {local_plane_count}."
            )
        if local_plane_count > 1 and source_plane_count == 0:
            raise ValueError(
                "Multi-plane ROI output requires exact source-plane provenance for "
                f"its declared components {components!r}."
            )

        return ImagePayloadMetadata.compose(
            (item.value,),
            mode=RuntimeSlicePlaneAxis,
            source_metadata=(metadata,),
        )


def roi_emits_variable_component_planes(
    options: ROIOptions,
    data: MaterializationValue,
) -> bool:
    materialization_input = MaterializationInput.from_runtime_slice_projected_value(
        data,
        options,
    )
    return materialization_input.source_plane_projection.requires_source_identity
