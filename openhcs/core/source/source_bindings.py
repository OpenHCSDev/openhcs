"""Typed source-binding semantics for named step input views."""

from __future__ import annotations

from abc import ABC, abstractmethod
from collections.abc import Iterable, Mapping
from dataclasses import dataclass, replace
from pathlib import Path
from typing import Annotated, ClassVar, Self

from metaclass_registry import AutoRegisterMeta

from openhcs.core.artifacts.specs import ArtifactSpec
from openhcs.core.artifacts.kinds import ArtifactType, ImageArtifactType
from openhcs.core.payload.image_mask_domain import ImageUnitIntervalIntensityMetadata
from openhcs.core.payload.runtime_array_values import RuntimeArrayData
from openhcs.core.payload.runtime_image_values import ImagePayloadMetadata
from openhcs.core.source import source_matchers as source_matchers
from openhcs.core.source.source_location_schemes import resolve_source_file
from python_introspect import FieldLabel, RegisteredClassChoices
from openhcs.core.source.source_metadata import (
    SourceMetadataFields,
    source_metadata_scalar,
)
from openhcs.core.source.source_metadata_filters import normalize_source_binding_values
from openhcs.core.source.source_path_identity import source_paths_equal
from openhcs.core.source.source_selectors import (
    ComponentSelector,
    SourceSelector,
    _coerce_component,
)
from openhcs.core.axes.axis_declarations import Axis, AxisFamily
from openhcs.core.source.source_matching import source_component_metadata_values
from openhcs.core.axes.axis_declarations import ColourAxis
from openhcs.core.payload.payload_axes import PayloadAxes
from openhcs.core.payload.runtime_image_values import ImagePayload
from openhcs.core.source.source_metadata import SourceMetadataMapping


SOURCE_BINDING_ALIAS_METADATA_FIELD = "source_alias"


class SourceBindingOrigin(ABC, metaclass=AutoRegisterMeta):
    """Where a named binding is resolved from."""

    __registry_key__ = "name"
    __skip_if_no_key__ = True
    __registry__: ClassVar[dict[str, type[SourceBindingOrigin]]] = {}

    name: ClassVar[str | None] = None
    """Spelling in forms and on the wire."""

    @classmethod
    def handle_from_source_binding_plan(cls) -> bool:
        """Dispatch behavior for from_source_binding_plan."""
        return False

    @classmethod
    def handle_requires_current_pixels(cls, owner: NamedSourceBinding) -> bool:
        """Dispatch behavior for requires_current_pixels."""
        return False

    @classmethod
    def handle_requires_pipeline_start_resolution(cls) -> bool:
        """Dispatch behavior for requires_pipeline_start_resolution."""
        return False

    @classmethod
    def handle_requires_step_input_component_stack(cls, components: tuple[type[Axis], ...], owner: NamedSourceBinding) -> bool:
        """Dispatch behavior for requires_step_input_component_stack."""
        return False

    @classmethod
    def handle_requires_step_input_selector_resolution(cls, binding):
        """Dispatch behavior for requires_step_input_selector_resolution."""
        return False

    @classmethod
    def handle_answer_uses_pipeline_start_anchors(cls, request, owner, edge, binding, SourceUniverseRequest):
        """Dispatch behavior for answer_uses_pipeline_start_anchors."""
        return None


class FromStepInput(SourceBindingOrigin):
    """The planes the prior step hands this step."""

    name = "step_input"

    @classmethod
    def handle_requires_current_pixels(cls, owner: NamedSourceBinding) -> bool:
        return owner.projection_role.requires_current_pixels

    @classmethod
    def handle_requires_step_input_component_stack(cls, components: tuple[type[Axis], ...], owner: NamedSourceBinding) -> bool:
        if not components:
            return False
        if owner.selector.filters or owner.selector.metadata:
            return True
        return any((selector.component in components for selector in owner.selector.components))

    @classmethod
    def handle_requires_step_input_selector_resolution(cls, binding):
        return binding.requires_selector_resolution


class FromPipelineStart(SourceBindingOrigin):
    """The source planes as they were before the pipeline's first step."""

    name = "pipeline_start"

    @classmethod
    def handle_from_source_binding_plan(cls) -> bool:
        return True

    @classmethod
    def handle_requires_pipeline_start_resolution(cls) -> bool:
        return True

    @classmethod
    def handle_answer_uses_pipeline_start_anchors(cls, request, owner, edge, binding, SourceUniverseRequest):
        if request.context is not owner.group_data.context:
            return None
        ref = edge.spec.ref()
        if owner.artifact_inputs.get(edge.key) is not edge or request.artifact_inputs.get(edge.key) is not edge:
            return None
        return edge.for_edge_answer_uses_pipeline_start_anchors(binding, ref, owner, SourceUniverseRequest, request)


class SourceSetRole(ABC, metaclass=AutoRegisterMeta):
    """How one source binding takes part in source-set assembly."""

    __registry_key__ = "name"
    __skip_if_no_key__ = True
    __registry__: ClassVar[dict[str, type[SourceSetRole]]] = {}

    name: ClassVar[str | None] = None
    """Spelling in forms and on the wire."""

    @classmethod
    def expand_unaddressed_candidate(cls, candidate, binding, owner, filemanager, source_root):
        """Expand an unaddressed source candidate along declared source stack axes."""
        return candidate._expand_source_stack_axes(binding, owner, filemanager, source_root)


class MatchedSource(SourceSetRole):
    """The alias determines which source sets exist and how many."""

    name = "matched"


class BroadcastSource(SourceSetRole):
    """The alias is appended to every assembled source set."""

    name = "broadcast"

    @classmethod
    def expand_unaddressed_candidate(cls, candidate, binding, owner, filemanager, source_root):
        del binding, owner, filemanager, source_root
        return (candidate,)


class SourceProjectionRole(ABC, metaclass=AutoRegisterMeta):
    """How one source binding is represented in a materialized workspace."""

    __registry_key__ = "name"
    __skip_if_no_key__ = True
    __registry__: ClassVar[dict[str, type[SourceProjectionRole]]] = {}

    name: ClassVar[str | None] = None
    """Spelling in forms and on the wire."""

    @classmethod
    def check_artifact_kind(cls, artifact_kind: type[ArtifactType]) -> None:
        """Reject an artifact kind this projection cannot carry."""

    requires_current_pixels: ClassVar[bool] = False

    @classmethod
    @abstractmethod
    def record_workspace_mapping(
        cls,
        path: str,
        mapping: object,
        *,
        plane_mappings: dict[str, object],
        artifact_mappings: dict[str, object],
    ) -> None:
        """Store one materialized projection mapping in its role's table."""


class PrimaryPlaneRole(SourceProjectionRole):
    """The source becomes a primary image plane of the step's stack."""

    name = "primary_plane"
    requires_current_pixels = True

    @classmethod
    def check_artifact_kind(cls, artifact_kind: type[ArtifactType]) -> None:
        if not issubclass(artifact_kind, ImageArtifactType):
            raise ValueError(
                "NamedSourceBinding primary-plane projections require an image "
                f"artifact kind, got {artifact_kind.__name__}."
            )

    @classmethod
    def record_workspace_mapping(
        cls,
        path: str,
        mapping: object,
        *,
        plane_mappings: dict[str, object],
        artifact_mappings: dict[str, object],
    ) -> None:
        del artifact_mappings
        plane_mappings[path] = mapping


class SourceArtifactRole(SourceProjectionRole):
    """The source is handed to functions as a named artifact."""

    name = "source_artifact"

    @classmethod
    def record_workspace_mapping(
        cls,
        path: str,
        mapping: object,
        *,
        plane_mappings: dict[str, object],
        artifact_mappings: dict[str, object],
    ) -> None:
        del plane_mappings
        artifact_mappings[path] = mapping


@dataclass(frozen=True)
class ImagePlaneSource:
    """One explicit image-plane source URI declared by a source config."""

    uri: str
    """Local path or supported URI identifying the source image file."""

    series: str | None = None
    """Optional format-specific image-series identifier within the source file."""

    index: str | None = None
    """Optional format-specific plane or image index within the selected series."""

    colour_sample: str | None = None
    """Optional colour-sample identifier within the selected image or plane."""

    def __post_init__(self) -> None:
        normalized_uri = self.uri.strip()
        if not normalized_uri:
            raise ValueError("ImagePlaneSource.uri cannot be empty.")
        object.__setattr__(self, "uri", normalized_uri)
        for field_name in ("series", "index", "colour_sample"):
            raw_value = getattr(self, field_name)
            object.__setattr__(
                self,
                field_name,
                None if raw_value is None else str(raw_value).strip() or None,
            )

    def resolved(self, source_root: Path) -> ImagePlaneSource:
        """Return this source with its URI resolved to one verified local file."""

        return replace(self, uri=str(resolve_source_file(self.uri, source_root)))


@dataclass(frozen=True)
class SourceAssignmentBase(metaclass=AutoRegisterMeta):
    """Shared contract for selecting an alias and assigning its semantic identity."""

    __registry_key__ = "assignment_kind"
    __skip_if_no_key__ = True
    assignment_kind: ClassVar[str | None] = None

    alias: str
    """Stable input name presented to pipeline functions and user interfaces."""

    selector: SourceSelector = SourceSelector()
    """Source-plane selection criteria for this named input."""

    origin: Annotated[
        type[SourceBindingOrigin], RegisteredClassChoices(SourceBindingOrigin)
    ] = FromStepInput
    """Whether selection starts from the prior step input or pipeline-start sources."""

    component_identity: Annotated[
        tuple[ComponentSelector, ...], FieldLabel("Assign Axes")
    ] = ()
    """Semantic component identity attached after selection, for example channel=1.

    Outputs use it when they cannot inherit identity from a concrete input path.
    """

    def __post_init__(self) -> None:
        normalized_alias = str(self.alias).strip()
        if not normalized_alias:
            raise ValueError(f"{type(self).__name__}.alias cannot be empty.")
        object.__setattr__(self, "alias", normalized_alias)
        component_identity = normalize_source_binding_values(
            f"{type(self).__name__}.component_identity",
            self.component_identity,
            ComponentSelector,
        )
        seen_components: dict[type[Axis], str] = {}
        for selector in component_identity:
            existing = seen_components.get(selector.component)
            if existing is not None and existing != selector.value:
                raise ValueError(
                    f"{type(self).__name__}.component_identity contains "
                    f"conflicting {selector.component.name!r} values "
                    f"{existing!r} and {selector.value!r}."
                )
            seen_components[selector.component] = selector.value
        object.__setattr__(
            self,
            "component_identity",
            tuple(dict.fromkeys(component_identity)),
        )

    @property
    def artifact_kind(self) -> ArtifactType:
        """Artifact kind bound by this source assignment."""
        raise NotImplementedError(f"{type(self).__name__} must provide artifact_kind.")

    @property
    def measurement_source_names(self) -> tuple[str, ...]:
        """Return measurement feature source qualifiers declared by this alias."""
        return self.artifact_kind.measurement_source_names_for_alias(self.alias)

    def component_identity_with(
        self,
        selector: ComponentSelector,
    ) -> tuple[ComponentSelector, ...]:
        """Return component identity extended by one non-conflicting selector."""
        if not isinstance(selector, ComponentSelector):
            raise TypeError(
                f"{type(self).__name__}.component_identity selector must be "
                f"ComponentSelector, got {type(selector).__name__}."
            )
        for existing in self.component_identity:
            if existing.component is not selector.component:
                continue
            if existing.value != selector.value:
                raise ValueError(
                    f"Source assignment {self.alias!r} declares "
                    f"{selector.component.name!r} identity {existing.value!r}, "
                    f"but {selector.value!r} was requested."
                )
            return self.component_identity
        return (*self.component_identity, selector)

    def is_compatible_with_component_group(
        self,
        component: type[Axis],
        group_key: str,
    ) -> bool:
        """Return whether this identity permits one typed execution group."""

        component_selectors = tuple(
            selector
            for selector in self.component_identity
            if selector.component is component
        )
        return not component_selectors or any(
            selector.value == group_key for selector in component_selectors
        )

    def requires_cross_group_candidate_resolution(
        self,
        component: type[Axis],
        group_key: str,
    ) -> bool:
        """Return whether assigned identity differs from its selected coordinate."""

        normalized_component = _coerce_component(
            component,
            f"{type(self).__name__}.requires_cross_group_candidate_resolution.component",
        )
        normalized_group_key = str(group_key)
        assigned_values = tuple(
            selector.value
            for selector in self.component_identity
            if selector.component is normalized_component
        )
        if normalized_group_key not in assigned_values:
            return False
        selected_values = tuple(
            selector.value
            for selector in self.selector.components
            if selector.component is normalized_component
        )
        return normalized_group_key not in selected_values

    def with_component_identity(self, selector: ComponentSelector) -> Self:
        """Return this source assignment with one canonical component identity."""
        return replace(
            self,
            component_identity=self.component_identity_with(selector),
        )


@dataclass(frozen=True)
class NamedSourceBinding(SourceAssignmentBase):
    """Name selected image planes and their optional component identity.

    ``alias`` is the source name presented to pipeline functions and user
    interfaces. ``origin`` selects current-step pixels or original store pixels;
    both retain their declared acquisition provenance.
    ``component_identity`` authoritatively assigns biological coordinates after
    selector resolution, replacing coordinates merely inferred by a source store.
    """

    assignment_kind = "named_source_binding"
    artifact_kind: type[ArtifactType] = ImageArtifactType
    """Nominal artifact type supplied to the pipeline under this alias."""

    required: bool = True
    """Whether compilation fails when this alias cannot supply an artifact."""

    source_set_role: Annotated[
        type[SourceSetRole], RegisteredClassChoices(SourceSetRole)
    ] = MatchedSource
    """Whether this alias determines source-set membership or broadcasts to every set."""

    projection_role: Annotated[
        type[SourceProjectionRole], RegisteredClassChoices(SourceProjectionRole)
    ] = PrimaryPlaneRole
    """Whether the resolved source becomes a primary image plane or source artifact."""

    explicit_source: ImagePlaneSource | None = None
    """Optional exact image-plane source used instead of selector-based discovery."""

    load_as_monochrome: bool = False
    """Request monochrome loading for a colour source before pipeline processing."""

    load_as_mask: bool = False
    """Interpret the loaded source as a mask rather than an intensity image."""

    source_channel_axis: int | None = None
    """Optional array axis containing channels in the loaded source payload."""

    source_channel_counts: frozenset[int] | None = None
    """Allowed channel-axis lengths used to validate loaded source shapes."""

    def __post_init__(self) -> None:
        SourceAssignmentBase.__post_init__(self)
        object.__setattr__(
            self,
            "artifact_kind",
            ArtifactType.coerce(self.artifact_kind),
        )
        self.projection_role.check_artifact_kind(self.artifact_kind)
        if self.explicit_source is not None and not isinstance(
            self.explicit_source,
            ImagePlaneSource,
        ):
            raise TypeError(
                "NamedSourceBinding.explicit_source must be ImagePlaneSource or None."
            )
        object.__setattr__(self, "required", bool(self.required))
        object.__setattr__(self, "load_as_monochrome", bool(self.load_as_monochrome))
        object.__setattr__(self, "load_as_mask", bool(self.load_as_mask))
        source_channel_axis = self.source_channel_axis
        if source_channel_axis is not None and (
            not isinstance(source_channel_axis, int)
            or isinstance(source_channel_axis, bool)
        ):
            raise TypeError(
                "NamedSourceBinding.source_channel_axis must be int or None."
            )
        source_channel_counts = self.source_channel_counts
        if source_channel_counts is not None:
            if source_channel_axis is None:
                raise ValueError(
                    "NamedSourceBinding source channel counts require a channel axis."
                )
            normalized_counts = frozenset(int(value) for value in source_channel_counts)
            if any(
                isinstance(value, bool) or int(value) <= 0
                for value in source_channel_counts
            ):
                raise ValueError(
                    "NamedSourceBinding.source_channel_counts must contain positive "
                    "integers."
                )
            source_channel_counts = normalized_counts
        object.__setattr__(self, "source_channel_axis", source_channel_axis)
        object.__setattr__(self, "source_channel_counts", source_channel_counts)

    def physical_path_matches(
        self,
        source_root: Path,
        source_path: str | Path,
        path_identities: tuple[str, ...],
    ) -> bool:
        """Admit one physical source using exact identity and path provenance.

        Companion identities may satisfy selector filters, but do not replace
        the exact source URI. Metadata/components require subsequent decoding.
        """
        if self.explicit_source is not None:
            explicit_path = Path(self.explicit_source.resolved(source_root).uri)
            candidate_path = Path(source_path)
            if not candidate_path.is_absolute():
                candidate_path = source_root / candidate_path
            if not source_paths_equal(candidate_path.resolve(), explicit_path):
                return False
        return self.selector.path_filters_match(path_identities)

    def with_resolved_explicit_source(self, source_root: Path) -> Self:
        """Return this binding with its explicit source resolved to a local file."""

        if self.explicit_source is None:
            return self
        return replace(
            self, explicit_source=self.explicit_source.resolved(source_root)
        )

    def source_channel_axis_for_shape(
        self,
        shape: tuple[int, ...],
        *,
        source_axis_count: int = 0,
        observed_axis: int | None = None,
    ) -> int | None:
        """Resolve the binding and loaded-payload channel-axis declarations."""

        axis = self.source_channel_axis
        if len(shape) == source_axis_count + 2:
            return None
        normalized_axis = None
        if axis is not None:
            normalized_axis = axis if axis >= 0 else len(shape) + axis
            if normalized_axis < source_axis_count or normalized_axis >= len(shape):
                raise ValueError(
                    f"Source binding {self.alias!r} channel axis {axis} is "
                    f"incompatible with source shape {shape!r} and "
                    f"{source_axis_count} leading axes."
                )
            counts = self.source_channel_counts
            if counts is not None and shape[normalized_axis] not in counts:
                raise ValueError(
                    f"Source binding {self.alias!r} declares channel axis {axis} "
                    f"with cardinality in {tuple(sorted(counts))!r}, but source "
                    f"shape {shape!r} carries {shape[normalized_axis]} channels."
                )
        if observed_axis is None:
            return axis
        normalized_observed_axis = (
            observed_axis if observed_axis >= 0 else len(shape) + observed_axis
        )
        if (
            normalized_observed_axis < source_axis_count
            or normalized_observed_axis >= len(shape)
        ):
            raise ValueError(
                f"Loaded source channel axis {observed_axis} for binding "
                f"{self.alias!r} is incompatible with source shape {shape!r} and "
                f"{source_axis_count} leading axes."
            )
        if normalized_axis is not None and normalized_axis != normalized_observed_axis:
            raise ValueError(
                f"Source binding {self.alias!r} channel axis {axis} conflicts with "
                f"loaded payload channel axis {observed_axis}."
            )
        return observed_axis

    def input_spec(self) -> ArtifactSpec:
        """Project this source declaration into its canonical artifact input."""

        return ArtifactSpec.input(
            self.alias,
            self.artifact_kind,
            required=self.required,
        )

    def apply_loaded_payload(
        self,
        payload: RuntimeArrayData,
        source_context,
    ) -> RuntimeArrayData:
        """Apply this declaration to one freshly loaded source payload."""
        payload = ImagePayload.of(payload)
        # The physical context needs the declared channel axis before it
        # admits source geometry. It resolves this binding's axis once.
        metadata = source_context.metadata(payload, source_binding=self)
        return self._finalize_loaded_payload(payload, metadata)

    def _apply_projected_step_payload(
        self,
        payload: RuntimeArrayData,
    ) -> RuntimeArrayData:
        """Apply this declaration to a payload projected from an upstream step."""
        import numpy as np

        payload = ImagePayload.of(payload)
        existing = payload.metadata
        metadata = (
            existing
            if existing.has_values
            else ImagePayloadMetadata.for_array_payload(payload.data)
        )
        metadata = metadata.replace_fields(
            axes=PayloadAxes.colour_samples(
                self.source_channel_axis_for_shape(
                    np.shape(payload.data),
                    observed_axis=metadata.axis_position(ColourAxis),
                )
            ),
        )
        return self._finalize_loaded_payload(payload, metadata)

    def _finalize_loaded_payload(
        self,
        payload: ImagePayload,
        metadata: ImagePayloadMetadata,
    ) -> RuntimeArrayData:
        metadata = metadata.replace_fields(
            source_provenance=metadata.source_provenance.with_source_image_names(
                (self.alias,)
            )
        )
        metadata.axis_index(ColourAxis, payload)

        channel_axis = metadata.axis_position(ColourAxis)
        if channel_axis is None:
            data, colour_axis_position = payload.data, None
        else:
            data, colour_axis_position = self.artifact_kind.normalize_source_payload(
                payload.data,
                channel_axis,
            )
        if self.load_as_monochrome and colour_axis_position is not None:
            data = self._monochrome_source_data(data, colour_axis_position, metadata)
            colour_axis_position = None
            metadata = metadata.replace_fields(
                unit_interval_intensity=ImageUnitIntervalIntensityMetadata(),
            )
        if self.load_as_mask:
            data = np.asarray(data, dtype=bool)
            metadata = metadata.replace_fields(
                unit_interval_intensity=ImageUnitIntervalIntensityMetadata(scale=1),
            )

        metadata = metadata.replace_fields(
            axes=PayloadAxes.colour_samples(colour_axis_position)
        )
        return metadata.payload_with(data, payload.mask)

    def project_step_input_payload(self, payload: RuntimeArrayData) -> RuntimeArrayData:
        """Select current pixels by provenance, then assign this binding's name.

        An existing alias selects its represented current planes before applying
        selectors. A new alias names the selector's current-plane selection.
        Neither case reloads original pixels.
        """

        metadata = payload.metadata
        provenance = metadata.source_provenance
        if not provenance.has_values:
            raise ValueError(f"Step-input binding {self.alias!r} requires source provenance.")

        if not provenance.source_plane_count:
            if not self.selector.matches_provenance(provenance):
                raise ValueError(f"Step-input binding {self.alias!r} selects no current planes.")
            selected = payload
        else:
            named_planes = provenance.source_plane_selection(self.alias)
            candidate_planes = (
                range(provenance.source_plane_count)
                if named_planes is None else named_planes
            )
            selection = tuple(
                index for index in candidate_planes
                if self.selector.matches_provenance(provenance.for_source_plane(index))
            )
            if not selection:
                raise ValueError(f"Step-input binding {self.alias!r} selects no current planes.")
            selected = metadata.project_source_planes(payload, selection)
        return self._apply_projected_step_payload(selected)

    @property
    def requires_current_pixels(self) -> bool:
        """Whether this source projects the actual current main-flow pixels."""
        return (
            self.origin.handle_requires_current_pixels(self)
        )

    @staticmethod
    def _monochrome_source_data(
        data: RuntimeArrayData,
        channel_axis: int,
        metadata: ImagePayloadMetadata,
    ) -> RuntimeArrayData:
        """Convert declared RGB channels using the source intensity domain."""
        import numpy as np


        normalized = metadata.payload_with(data).normalize_intensity_payload(dtype=np.float32,)
        rgb = np.moveaxis(
            np.asarray(normalized.data), channel_axis, -1
        )[..., :3]
        if np.all(rgb == rgb[..., :1]):
            return np.ascontiguousarray(rgb[..., 0])

        from skimage.color import rgb2gray

        return rgb2gray(rgb)

    def component_values(
        self,
        component: type[Axis],
        *,
        realized_source_metadata: Iterable[SourceMetadataMapping] | None = None,
    ) -> tuple[str, ...]:
        """Return declared or workspace-realized values for one component axis."""

        declared_values = self._declared_component_values(component)
        if declared_values:
            return declared_values

        if realized_source_metadata is None:
            return ()


        values: list[str] = []
        for metadata in realized_source_metadata:
            if not self.matches_realized_source_metadata(metadata):
                continue
            values.extend(source_component_metadata_values(metadata, component))
        return tuple(dict.fromkeys(values))

    def _declared_component_values(
        self, component: type[Axis]
    ) -> tuple[str, ...]:
        """Resolve exact identity values before selector-derived coordinates."""
        for declarations in (self.component_identity, self.selector.components):
            values = tuple(
                selector.value
                for selector in declarations
                if selector.component is component
            )
            if values:
                return values
        return ()

    def component_domains(
        self,
        *,
        realized_source_metadata: Iterable[SourceMetadataMapping] | None = None,
    ) -> Mapping[type[Axis], tuple[str, ...]]:
        """Admit all component domains from the same matched source records."""
        domains = {
            component: values
            for component in AxisFamily.active().axes
            for values in (self._declared_component_values(component),)
            if values
        }
        if realized_source_metadata is None or len(domains) == len(AxisFamily.active().axes):
            return domains
        realized: dict[type[Axis], list[str]] = {}
        for metadata in realized_source_metadata:
            if not self.matches_realized_source_metadata(metadata):
                continue
            for component, values in SourceMetadataFields.component_domains(
                metadata
            ).items():
                if component not in domains:
                    realized.setdefault(component, []).extend(values)
        domains.update(
            (component, tuple(dict.fromkeys(values)))
            for component, values in realized.items()
        )
        return domains

    def matches_realized_source_metadata(
        self,
        metadata: SourceMetadataMapping,
    ) -> bool:
        """Return whether workspace metadata belongs to this source binding."""

        alias_value = metadata.get(SOURCE_BINDING_ALIAS_METADATA_FIELD)
        if isinstance(alias_value, Mapping):
            raise TypeError(
                f"{SOURCE_BINDING_ALIAS_METADATA_FIELD} must be scalar source metadata."
            )
        normalized_alias = source_metadata_scalar(alias_value)
        if normalized_alias is not None:
            return str(normalized_alias) == self.alias

        return self.selector.metadata_candidates_match((metadata,))

    @property
    def requires_selector_resolution(self) -> bool:
        """Whether this binding needs file/metadata-aware source resolution."""

        return bool(
            self.selector.components
            or self.selector.metadata
            or self.selector.filters
            or not self.selector.inherit_current_scope
        )

    def requires_step_input_component_stack(
        self,
        components: tuple[type[Axis], ...],
    ) -> bool:
        """Whether resolving this binding needs component-varying step input."""
        return self.origin.handle_requires_step_input_component_stack(components, self)
