from __future__ import annotations

from dataclasses import dataclass, field, replace
from pathlib import Path
from types import MappingProxyType
from typing import ClassVar, Mapping, Sequence

from metaclass_registry import AutoRegisterMeta

from openhcs.constants.constants import Backend
from openhcs.core.execution.compiled_step_plan import CompiledStepPlan
from openhcs.core.payload.runtime_image_loading import ImagePayloadSourceMetadataContext
from openhcs.core.payload.runtime_image_values import (
    ImagePayload,
    as_runtime_value,
    stack_image_payloads,
)
from openhcs.core.payload.runtime_plane_projection import RuntimeSlicePlaneAxis
from openhcs.core.source.source_binding_plans import SourceSetPairing
from openhcs.core.source.source_bindings import (
    FromPipelineStart,
    FromStepInput,
    MatchedSource,
    NamedSourceBinding,
    SourceBindingOrigin,
)
from openhcs.core.source.source_image_identity import SourceImageIdentity
from openhcs.core.source.source_image_provenance import SourceImageProvenance
from openhcs.core.source.source_matching import (
    SourceImageSetIdentity,
    SourceImageSetIdentityCompatibility,
    SourceImageSetIdentityPolicy,
    semantic_source_metadata_value,
)
from openhcs.core.source.source_metadata import SourceMetadataMapping
from openhcs.core.source.source_metadata_records import SourceMetadataRecord
from openhcs.core.source.source_path_identity import source_path_identity_key
from openhcs.core.source.source_pattern_resolution import (
    DeclaredSourceMetadataRecord,
    SourceBindingCandidateMatcher,
    SourceCandidatePath,
    SourcePatternResolutionContext,
)
from openhcs.core.source.source_workspace_projection import VirtualWorkspaceSourceProjection
from openhcs.core.steps.function_io import get_all_image_paths


class SourceIdentityResolutionContext(SourcePatternResolutionContext):
    """Resolve exact provenance identities through declared source paths and metadata."""

    __slots__ = ()

    def _candidate_matches_source_identity(
        self,
        candidate: SourceCandidatePath,
        source_identity: SourceImageIdentity,
    ) -> bool:
        """Return whether one candidate has the exact declared source identity."""

        if not source_identity.addressable:
            return False
        return source_identity.for_source_identity_candidate_matches_source_identity(candidate, self)

    def _identity_paths_for_candidate(
        self,
        candidate: SourceCandidatePath,
    ) -> tuple[str, ...]:
        return (
            self.source_path_for(candidate),
            *self.runtime_paths_for_candidate(candidate),
        )

    def matching_candidates_for_source_identities(
        self,
        identities: Sequence[SourceImageIdentity],
        candidates: Sequence[SourceCandidatePath],
    ) -> tuple[tuple[SourceCandidatePath, ...], ...]:
        """Resolve a batch without rescanning unrelated paths for each identity."""

        if self.resolution_snapshot is not None:
            return self.resolution_snapshot.matching_candidates_for_source_identities(
                identities, candidates,
            )

        candidates = self.declared_positions_for_candidates(candidates)
        candidates_by_path: dict[str, list[SourceCandidatePath]] = {}
        for candidate in candidates:
            path_keys = dict.fromkeys(
                source_path_identity_key(path)
                for path in self._identity_paths_for_candidate(candidate)
            )
            for path_key in path_keys:
                candidates_by_path.setdefault(path_key, []).append(candidate)
        matches_by_identity: list[tuple[SourceCandidatePath, ...]] = []
        for identity in identities:
            identity_path = identity.path
            identity_candidates = (
                candidates
                if identity_path is None
                else candidates_by_path.get(source_path_identity_key(identity_path), ())
            )
            matches_by_identity.append(
                tuple(
                    candidate
                    for candidate in identity_candidates
                    if self._candidate_matches_source_identity(candidate, identity)
                )
            )
        return tuple(matches_by_identity)


@dataclass(frozen=True, kw_only=True)
class SourceBindingMatchedImageSet(SourceIdentityResolutionContext):
    """Resolve all declared source aliases for one matched image-set anchor."""

    bindings: tuple[NamedSourceBinding, ...]
    match_plan: SourceSetPairing
    identity_policy: SourceImageSetIdentityPolicy

    @property
    def matched_bindings(self) -> tuple[NamedSourceBinding, ...]:
        """Return declarations that determine source-set cardinality."""

        return tuple(
            binding
            for binding in self.bindings
            if binding.source_set_role is MatchedSource
        )

    @classmethod
    def from_plan(
        cls,
        *,
        bindings: Sequence[NamedSourceBinding],
        match_plan: SourceSetPairing,
        source_context: SourcePatternResolutionContext,
        identity_policy: SourceImageSetIdentityPolicy,
    ) -> SourceBindingMatchedImageSet:
        return cls(
            parser=source_context.parser,
            source_paths_by_virtual_path=source_context.source_paths_by_virtual_path,
            source_metadata_by_path=source_context.source_metadata_by_path,
            metadata_rules=source_context.metadata_rules,
            source_projections_by_virtual_path=(
                source_context.source_projections_by_virtual_path
            ),
            resolution_snapshot=source_context.resolution_snapshot,
            bindings=tuple(bindings),
            match_plan=match_plan,
            identity_policy=identity_policy,
        )

    def expand(
        self,
        anchors: Sequence[SourceCandidatePath],
        *,
        source_universe: Sequence[SourceCandidatePath],
    ) -> tuple[SourceCandidatePath, ...]:
        """Return source files for every alias in each selected image-set anchor."""
        selector_bindings = SourceBindingCandidateMatcher.selector_bindings(
            self.matched_bindings
        )
        resolution_bindings = (
            self.matched_bindings
            if self.source_projections_by_virtual_path
            else selector_bindings
        )
        if len(resolution_bindings) == 1:
            return self._expand_single_alias(
                anchors,
                binding=resolution_bindings[0],
                source_universe=source_universe,
            )
        if not self.match_plan.dimensions:
            selected = self._complete_alias_set(anchors, resolution_bindings)
            if selected is not None:
                return selected
            if not resolution_bindings:
                # No alias selects files: the candidate matcher keeps every anchor.
                return SourceBindingCandidateMatcher.compatible_candidates(
                    anchors, bindings=(), source_context=self,
                )
            return tuple(
                dict.fromkeys(
                    candidate
                    for binding in resolution_bindings
                    for candidate in self._expand_single_alias(
                        anchors,
                        binding=binding,
                        source_universe=source_universe,
                    )
                )
            )

        selected_anchor_candidates = self._complete_alias_set(
            anchors, resolution_bindings
        )
        if selected_anchor_candidates is not None:
            return selected_anchor_candidates

        expanded: list[SourceCandidatePath] = []
        for anchor in anchors:
            anchor_binding = self._matching_binding(
                anchor,
                selector_bindings=resolution_bindings,
            )
            if anchor_binding is None:
                continue
            expanded.extend(
                self._expand_anchor(
                    anchor,
                    anchor_binding=anchor_binding,
                    selector_bindings=resolution_bindings,
                    source_universe=source_universe,
                )
            )
        if not expanded:
            return SourceBindingCandidateMatcher.compatible_candidates(
                anchors,
                bindings=resolution_bindings,
                source_context=self,
            )
        return tuple(dict.fromkeys(expanded))

    def members_for_binding(
        self,
        binding: NamedSourceBinding,
        *,
        anchor_provenance: SourceImageProvenance,
        source_universe: Sequence[SourceCandidatePath],
    ) -> tuple[SourceCandidatePath, ...]:
        """Resolve one binding's exact members in the current source image sets."""

        if binding not in self.bindings:
            raise ValueError(
                f"Source binding {binding.alias!r} is not declared by this image set."
            )
        anchor_identities = anchor_provenance.represented_source_identities
        if not anchor_identities:
            raise ValueError(
                "Exact source-binding membership requires addressable runtime "
                "provenance."
            )
        candidates = SourceBindingCandidateMatcher.compatible_candidates(
            source_universe,
            bindings=(binding,),
            source_context=self,
        )
        if not candidates:
            return ()
        declared_candidates = tuple(
            dict.fromkeys((*self.source_paths_by_virtual_path, *source_universe))
        )
        anchors: list[SourceCandidatePath] = []
        matches_by_identity = self.matching_candidates_for_source_identities(
            anchor_identities,
            declared_candidates,
        )
        for anchor_identity, matches in zip(anchor_identities, matches_by_identity):
            if len(matches) != 1:
                raise ValueError(
                    "Source binding requires one exact declared source-set position "
                    f"for runtime provenance {anchor_identity.identity!r}, got "
                    f"{matches!r}."
                )
            anchors.append(matches[0])
        return self._expand_single_alias(
            tuple(dict.fromkeys(anchors)),
            binding=binding,
            source_universe=source_universe,
            compatible_source_candidates=candidates,
        )

    def _expand_single_alias(
        self,
        anchors: Sequence[SourceCandidatePath],
        *,
        binding: NamedSourceBinding,
        source_universe: Sequence[SourceCandidatePath],
        compatible_source_candidates: Sequence[SourceCandidatePath] | None = None,
    ) -> tuple[SourceCandidatePath, ...]:
        compatible_anchors = SourceBindingCandidateMatcher.compatible_candidates(
            anchors,
            bindings=(binding,),
            source_context=self,
        )
        if compatible_anchors:
            return compatible_anchors
        if not source_universe:
            return ()

        anchor_identities = frozenset(
            self._source_image_set_identity(anchor) for anchor in anchors
        )
        if compatible_source_candidates is None:
            compatible_source_candidates = (
                SourceBindingCandidateMatcher.compatible_candidates(
                    source_universe,
                    bindings=(binding,),
                    source_context=self,
                )
            )
        return tuple(
            candidate
            for candidate in compatible_source_candidates
            if SourceImageSetIdentityCompatibility.any_match(
                frozenset((self._source_image_set_identity(candidate),)),
                anchor_identities,
            )
        )

    def _source_image_set_identity(
        self,
        candidate: SourceCandidatePath,
    ) -> SourceImageSetIdentity:
        metadata_candidates = self.candidate_metadata(candidate)
        metadata = (
            metadata_candidates.values[0]
            if metadata_candidates.values
            else DeclaredSourceMetadataRecord(())
        )
        return SourceImageSetIdentity.from_metadata(
            metadata,
            fallback_source_path=self.source_path_for(candidate),
            policy=self.identity_policy,
        )

    def _expand_anchor(
        self,
        anchor: SourceCandidatePath,
        *,
        anchor_binding: NamedSourceBinding,
        selector_bindings: tuple[NamedSourceBinding, ...],
        source_universe: Sequence[SourceCandidatePath],
    ) -> tuple[SourceCandidatePath, ...]:
        anchor_metadata = self.candidate_metadata(anchor).first_required(anchor)
        anchor_values = self._dimension_values(
            anchor_metadata,
            anchor_binding,
            allow_missing=self.has_virtual_source_workspace,
        )
        if anchor_values is None:
            return tuple(
                dict.fromkeys(
                    candidate
                    for binding in selector_bindings
                    for candidate in self._expand_single_alias(
                        (anchor,),
                        binding=binding,
                        source_universe=source_universe,
                    )
                )
            )
        if not anchor_values:
            raise ValueError(
                "Matched source image-set anchor lacks metadata declared by the "
                f"match plan: {anchor!s}."
            )

        selected: list[SourceCandidatePath] = []
        for binding in selector_bindings:
            matches = tuple(
                candidate
                for candidate in source_universe
                if self._candidate_matches_anchor_set(
                    candidate,
                    binding=binding,
                    anchor_values=anchor_values,
                )
            )
            if len(matches) != 1:
                raise ValueError(
                    "Matched source image set expected exactly one candidate for "
                    f"alias {binding.alias!r} anchored by {anchor!s}, got "
                    f"{len(matches)}."
                )
            selected.append(matches[0])
        return tuple(selected)

    def _complete_alias_set(
        self,
        candidates: Sequence[SourceCandidatePath],
        selector_bindings: tuple[NamedSourceBinding, ...],
    ) -> tuple[SourceCandidatePath, ...] | None:
        if not selector_bindings:
            return None
        selected: list[SourceCandidatePath] = []
        for binding in selector_bindings:
            matches = tuple(
                candidate
                for candidate in candidates
                if SourceBindingCandidateMatcher.matches(
                    candidate,
                    binding=binding,
                    source_context=self,
                )
            )
            if len(matches) != 1:
                return None
            selected.append(matches[0])
        return tuple(dict.fromkeys(selected))

    def _matching_binding(
        self,
        candidate: SourceCandidatePath,
        *,
        selector_bindings: tuple[NamedSourceBinding, ...],
    ) -> NamedSourceBinding | None:
        matches = tuple(
            binding
            for binding in selector_bindings
            if SourceBindingCandidateMatcher.matches(
                candidate,
                binding=binding,
                source_context=self,
            )
        )
        if not matches:
            return None
        if len(matches) != 1:
            raise ValueError(
                "Matched source image-set anchor must resolve to exactly one "
                f"source alias, got {len(matches)} for {candidate!s}."
            )
        return matches[0]

    def _candidate_matches_anchor_set(
        self,
        candidate: SourceCandidatePath,
        *,
        binding: NamedSourceBinding,
        anchor_values: Mapping[int, str],
    ) -> bool:
        if not SourceBindingCandidateMatcher.matches(
            candidate,
            binding=binding,
            source_context=self,
        ):
            return False
        metadata = self.candidate_metadata(candidate).first_required(candidate)
        candidate_values = self._dimension_values(
            metadata,
            binding,
            allow_missing=self.has_virtual_source_workspace,
        )
        if candidate_values is None:
            return False
        if not candidate_values:
            raise ValueError(
                f"Source alias {binding.alias!r} has no match-plan dimensions."
            )
        return all(
            anchor_values.get(dimension_index) == value
            for dimension_index, value in candidate_values.items()
        )

    def _dimension_values(
        self,
        metadata: SourceMetadataRecord,
        binding: NamedSourceBinding,
        *,
        allow_missing: bool = False,
    ) -> Mapping[int, str] | None:
        values: dict[int, str] = {}
        for dimension_index, dimension in enumerate(self.match_plan.dimensions):
            field = dimension.field_for_alias(binding.alias)
            if field is None:
                continue
            value = semantic_source_metadata_value(metadata, field)
            if value is None:
                if allow_missing:
                    return None
                raise ValueError(
                    "Source binding match plan could not read metadata field "
                    f"{field!r} for alias {binding.alias!r}."
                )
            values[dimension_index] = str(value)
        return MappingProxyType(values)


@dataclass(frozen=True)
class SourceFileUniverse:
    """Concrete file universe plus the backend that names those files."""

    files: tuple[str, ...]
    backend: Backend

    def load_images(
        self,
        filemanager: FileManager,
        *,
        zarr_config: Mapping[str, object] | None = None,
    ) -> list[ImagePayload]:
        """Load this exact source cohort, retaining its execution-local memory copy."""
        if self.backend is Backend.MEMORY:
            return [
                ImagePayload.of(value)
                for value in filemanager.load_batch(list(self.files), self.backend.value)
            ]
        missing = tuple(dict.fromkeys(
            path for path in self.files
            if not filemanager.exists(path, Backend.MEMORY.value)
        ))
        loaded_by_path = {}
        if missing:
            pixels = filemanager.load_batch(
                list(missing), self.backend.value,
                **({"zarr_config": zarr_config} if self.backend is Backend.ZARR else {}),
            )
            loaded_by_path.update(
                (path, ImagePayloadSourceMetadataContext(
                    SourceImageIdentity(path),
                    read_backend=self.backend.value,
                    filemanager=filemanager,
                ).payload(image))
                for path, image in zip(missing, pixels, strict=True)
            )
            for parent in dict.fromkeys(str(Path(path).parent) for path in missing):
                filemanager.ensure_directory(parent, Backend.MEMORY.value)
            filemanager.save_batch(
                list(loaded_by_path.values()), list(loaded_by_path), Backend.MEMORY.value,
            )
        retained = tuple(dict.fromkeys(
            path for path in self.files if path not in loaded_by_path
        ))
        if retained:
            loaded_by_path.update(zip(
                retained,
                (
                    ImagePayload.of(value)
                    for value in filemanager.load_batch(list(retained), Backend.MEMORY.value)
                ),
                strict=True,
            ))
        return [loaded_by_path[path] for path in self.files]


@dataclass(frozen=True)
class SourceUniverseRuntimeState:
    """Resolved source universes assembled from the registered request family."""

    load_universe: SourceFileUniverse | None = None
    source_metadata_by_path: Mapping[str, SourceMetadataMapping] = field(
        default_factory=lambda: MappingProxyType({})
    )

    def with_source_metadata(
        self,
        source_metadata_by_path: Mapping[str, SourceMetadataMapping],
    ) -> SourceUniverseRuntimeState:
        if self.source_metadata_by_path is source_metadata_by_path:
            return self
        if not self.source_metadata_by_path:
            return replace(
                self,
                source_metadata_by_path=source_metadata_by_path,
            )
        if not source_metadata_by_path:
            return self
        merged = dict(self.source_metadata_by_path)
        merged.update(source_metadata_by_path)
        return replace(self, source_metadata_by_path=MappingProxyType(merged))

    def require_load_universe(self) -> SourceFileUniverse:
        if self.load_universe is None:
            raise RuntimeError("Source universe runtime state has no load universe.")
        return self.load_universe


@dataclass(frozen=True)
class SourceUniverseRequest(metaclass=AutoRegisterMeta):
    """Plan-artifact request for source-binding runtime universe resolution."""

    __registry_key__ = "origin"
    __skip_if_no_key__ = True

    origin: ClassVar[type[SourceBindingOrigin] | None] = None
    """The binding origin whose source universe this request resolves."""
    context: ExecutingContext
    plan: CompiledStepPlan
    matching_files: tuple[str, ...]
    source_backend: Backend
    source_projection: VirtualWorkspaceSourceProjection | None

    @classmethod
    def from_context(
        cls,
        *,
        context: ExecutingContext,
        plan: CompiledStepPlan,
        matching_files: Sequence[str],
        source_projection: VirtualWorkspaceSourceProjection | None,
    ) -> SourceUniverseRequest:
        if not isinstance(plan, CompiledStepPlan):
            raise TypeError(
                "SourceUniverseRequest requires CompiledStepPlan, got "
                f"{type(plan).__name__}."
            )
        plan.require_function_execution_ready()
        source_backend = Backend(
            context.microscope_handler.get_primary_backend(
                context.input_dir,
                context.filemanager,
            )
        )
        return cls(
            context=context,
            plan=plan,
            matching_files=tuple(matching_files),
            source_backend=source_backend,
            source_projection=source_projection,
        )

    @classmethod
    def source_artifact_payload(
        cls, request: RuntimeAdapterRequest, binding: NamedSourceBinding,
    ) -> object:
        """Resolve original source pixels in this origin's workspace universe."""

        ref = binding.input_spec().ref()
        source_payload = request.source_payload
        source_provenance = (
            None
            if source_payload is None
            else as_runtime_value(source_payload).image_metadata.source_provenance
        )
        if source_provenance is not None and not source_provenance.has_values:
            raise ValueError(
                f"Source-bound artifact {ref!r} requires main-flow source provenance."
            )

        projection = request.context.runtime_source_workspace_projections.projection_if_available(
            axis_id=request.axis_scope.axis_id,
        )
        if projection is None:
            raise ValueError(
                f"Source-bound artifact {ref!r} requires a virtual-workspace "
                "source projection."
            )
        source_context = (
            request.context.runtime_source_binding_context_cache.source_pattern_context(
                parser=request.context.microscope_handler.parser,
                projection=projection,
                metadata_rules=request.source_binding_plan.metadata_rules,
            )
        )
        matched_set = SourceBindingMatchedImageSet.from_plan(
            bindings=request.source_binding_plan.binding_declarations,
            match_plan=request.source_binding_plan.match_plan,
            source_context=source_context,
            identity_policy=request.context.source_image_set_identity_policy,
        )
        source_universe = tuple(
            dict.fromkeys(
                source_path
                for declared_binding in request.source_binding_plan.binding_declarations
                for source_path in projection.files_for_projection_role(
                    declared_binding.projection_role,
                    axis_id=request.axis_scope.axis_id,
                )
            )
        )
        members = matched_set.members_for_binding(
            binding,
            anchor_provenance=(
                source_provenance
                if source_provenance is not None
                else SourceImageProvenance()
            ),
            source_universe=source_universe,
        )
        if not members:
            raise ValueError(
                f"Source-bound artifact {ref!r} resolved no workspace members."
            )

        projected_payloads = projection.load_binding_payloads(
            members, binding=binding, filemanager=request.context.filemanager,
        )
        payload = (
            projected_payloads[0]
            if len(projected_payloads) == 1
            and projected_payloads[0].metadata.persists_whole_image()
            else stack_image_payloads(
                projected_payloads,
                metadata_mode=RuntimeSlicePlaneAxis,
            )
        )
        return cls.admit_source_artifact_cohort(
            payload,
            source_binding_plan=request.source_binding_plan,
            member_count=len(members),
        )

    @staticmethod
    def admit_source_artifact_cohort(
        payload: RuntimeArrayData,
        *,
        source_binding_plan: CompiledSourceBindingPlan,
        member_count: int,
    ) -> RuntimeArrayData:
        """Admit original source pixels with their declared cohort domain.

        A scalar source member still owns a singleton runtime axis. An already
        assembled runtime cohort retains its held pixels, while an explicitly
        whole-image source retains its intrinsic spatial dimensions.
        """
        metadata = payload.metadata
        if not metadata.persists_whole_image():
            payload = metadata.plane_axis.admit_scalar_cohort_payload(
                payload, member_count, stack_image_payloads
            )
            metadata = payload.metadata
        domain = source_binding_plan.source_spatial_domain.with_source_cohort(
            metadata.source_spatial_domain, depth=member_count,
        )
        return metadata.replace_fields(source_spatial_domain=domain).attach_to(payload)

    @classmethod
    def for_binding(cls, binding: NamedSourceBinding) -> type[SourceUniverseRequest]:
        """Select the already registered owner of a binding's origin."""
        return cls.__registry__[binding.origin]

    def runtime_universe_state(self) -> SourceUniverseRuntimeState:
        """Return cached source-universe state for this request."""
        cache = self.context.runtime_source_binding_context_cache
        cached = cache.runtime_universe_state(
            plan=self.plan,
            matching_files=self.matching_files,
            source_backend=self.source_backend,
            source_projection=self.source_projection,
        )
        if cached is not None:
            return cached
        return cache.store_runtime_universe_state(
            SourceUniverseRequest.runtime_state(self),
            plan=self.plan,
            matching_files=self.matching_files,
            source_backend=self.source_backend,
            source_projection=self.source_projection,
        )

    @classmethod
    def registered_request_types(cls) -> tuple[type[SourceUniverseRequest], ...]:
        """Return registered concrete runtime plan request classes."""
        request_types: list[type[SourceUniverseRequest]] = []
        for request_type in cls.__registry__.values():
            if issubclass(request_type, cls) and request_type not in request_types:
                request_types.append(request_type)
        return tuple(request_types)

    @classmethod
    def from_request(
        cls,
        request: SourceUniverseRequest,
    ) -> SourceUniverseRequest:
        """Build a registered source-universe role from its parent request."""
        return cls(
            context=request.context,
            plan=request.plan,
            matching_files=request.matching_files,
            source_backend=request.source_backend,
            source_projection=request.source_projection,
        )

    @classmethod
    def runtime_state(
        cls,
        request: SourceUniverseRequest,
    ) -> SourceUniverseRuntimeState:
        """Resolve every registered source-universe request into runtime state."""
        state = SourceUniverseRuntimeState()
        for request_type in cls.registered_request_types():
            universe_request = request_type.from_request(request)
            universe = universe_request.source_universe()
            state = universe_request.contribute_runtime_state(state, universe)
        return state

    def source_universe(self) -> SourceFileUniverse:
        """Resolve current-axis files through their declared source backend."""
        return SourceFileUniverse(
            files=self._source_universe_files(),
            backend=self.source_backend,
        )

    def contribute_runtime_state(
        self,
        state: SourceUniverseRuntimeState,
        universe: SourceFileUniverse,
    ) -> SourceUniverseRuntimeState:
        """Contribute resolved metadata to runtime state."""
        return state.with_source_metadata(self.source_metadata_by_universe(universe))

    @property
    def requires_step_input_selector_resolution(self) -> bool:
        return self.plan.source_universe_plan.requires_step_input_selector_resolution

    def _source_universe_files(self) -> tuple[str, ...]:
        if (
            self.source_backend is Backend.VIRTUAL_WORKSPACE
            and self.source_projection is not None
        ):
            return self.source_projection.pipeline_start_files(
                axis_id=self.plan.axis_id,
            )
        return self.axis_files()

    @property
    def uses_pipeline_start_binding_origin(self) -> bool:
        return self.plan.source_universe_plan.uses_pipeline_start_binding_origin

    @property
    def source_metadata_by_path(self) -> Mapping[str, SourceMetadataMapping]:
        projection = self.source_projection
        if projection is None:
            return MappingProxyType({})
        return projection.source_metadata_by_path

    def source_context(self) -> SourcePatternResolutionContext:
        metadata_rules = self.plan.source_binding_plan.metadata_rules
        if self.source_projection is not None:
            return self.context.runtime_source_binding_context_cache.source_pattern_context(
                parser=self.context.microscope_handler.parser,
                projection=self.source_projection,
                metadata_rules=metadata_rules,
            )
        return SourcePatternResolutionContext.from_sources(
            parser=self.context.microscope_handler.parser,
            source_paths_by_virtual_path={},
            metadata_rules=metadata_rules,
        )

    def source_metadata_by_universe(
        self,
        universe: SourceFileUniverse,
    ) -> Mapping[str, SourceMetadataMapping]:
        if self.source_projection is not None:
            return self.source_projection.source_metadata_by_path
        return self.source_context().source_metadata_by_paths(universe.files)

    def require_source_projection(self) -> VirtualWorkspaceSourceProjection:
        projection = self.source_projection
        if projection is None:
            raise RuntimeError(
                "Virtual workspace source universe requires projection metadata."
            )
        return projection

    def axis_files(self) -> tuple[str, ...]:
        return tuple(
            get_all_image_paths(
                input_dir=self.context.input_dir,
                axis_id=self.plan.axis_id,
                backend=self.source_backend.value,
                filemanager=self.context.filemanager,
                microscope_handler=self.context.microscope_handler,
            )
        )


@dataclass(frozen=True)
class StepInputSourceUniverseRequest(SourceUniverseRequest):
    """Request for the source universe represented by the current step input."""

    origin = FromStepInput

    @classmethod
    def source_artifact_payload(
        cls, request: RuntimeAdapterRequest, binding: NamedSourceBinding,
    ) -> object:
        """Resolve primary planes from current pixels; companions from source."""
        if not binding.requires_current_pixels:
            return SourceUniverseRequest.source_artifact_payload(request, binding)
        return binding.project_step_input_payload(
            request.require_source_payload(binding.alias)
        )

    def source_universe(self) -> SourceFileUniverse:
        """Expand source selectors; otherwise retain the selected pattern files."""
        if not self.requires_step_input_selector_resolution:
            return SourceFileUniverse(self.matching_files, self.source_backend)
        return SourceUniverseRequest.source_universe(self)

    def contribute_runtime_state(
        self,
        state: SourceUniverseRuntimeState,
        universe: SourceFileUniverse,
    ) -> SourceUniverseRuntimeState:
        state = replace(
            state,
            load_universe=state.load_universe or universe,
        )
        return SourceUniverseRequest.contribute_runtime_state(self, state, universe)


@dataclass(frozen=True)
class PipelineStartSourceUniverseRequest(SourceUniverseRequest):
    """Request for the source universe represented by the pipeline start."""

    origin = FromPipelineStart

    def contribute_runtime_state(
        self,
        state: SourceUniverseRuntimeState,
        universe: SourceFileUniverse,
    ) -> SourceUniverseRuntimeState:
        load_universe = self.load_universe()
        state = replace(
            state,
            load_universe=(
                state.load_universe if load_universe is None else load_universe
            ),
        )
        return SourceUniverseRequest.contribute_runtime_state(self, state, universe)

    def load_universe(self) -> SourceFileUniverse | None:
        projection = self.source_projection
        if projection is None:
            return None
        if not self.uses_pipeline_start_binding_origin:
            return None
        return SourceFileUniverse(
            files=projection.pipeline_start_files(axis_id=self.plan.axis_id),
            backend=self.source_backend,
        )
