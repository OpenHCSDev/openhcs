"""ROI archive identity, source-stem resolution, and target coalescing policies."""

from __future__ import annotations

import logging
from abc import abstractmethod
from collections.abc import Sequence
from dataclasses import dataclass
from typing import TypeAlias

import numpy as np
from metaclass_registry.strategies import (
    AlwaysMatchesContextMixin,
    MostDerivedContextStrategyMixin,
)

from openhcs.core.axes.axis_declarations import Axis
from openhcs.core.axes.component_set import ComponentSet
from openhcs.core.materialization.contracts import (
    MaterializationContext,
    MaterializationTargetIdentityFields,
)
from openhcs.core.materialization.input_projections import (
    MaterializationInput,
    MaterializationInputItem,
)
from openhcs.core.materialization.options import ROIOptions
from openhcs.core.materialization.outputs import MaterializationValue
from openhcs.core.materialization.roi_path_authorities import (
    ROIMaterializationPathContext,
    ROIRequestBase,
)
from openhcs.core.materialization.roi_source_stems import SourceStemAuthority
from openhcs.core.payload.runtime_image_values import ImagePayloadMetadata
from openhcs.core.payload.runtime_plane_projection import RuntimeSlicePlaneAxis
from openhcs.core.source.source_image_identity import (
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
class ROIMaterializationArchiveIdentity:
    """Archive path plus stream-visible source identity for one ROI output."""

    path: str
    source_identity: SourceImageIdentity | None = None

    @classmethod
    def from_metadata(
        cls,
        *,
        path: str,
        metadata: ImagePayloadMetadata,
    ) -> ROIMaterializationArchiveIdentity:
        return cls(
            path=path,
            source_identity=metadata.source_provenance.scalar_source_identity,
        )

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
        output_path = request.paths.primary_output_path(request.options)
        item_metadata = item.metadata
        archive = (
            ROIMaterializationArchiveIdentity(path=output_path)
            if item_metadata is None
            else ROIMaterializationArchiveIdentity.from_metadata(
                path=output_path,
                metadata=item_metadata,
            )
        )
        return (
            ROIMaterializationTarget(
                archive=archive,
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
