"""ROI archive, point-ROI, spatial-graph ROI and SWC writers, registered into the materialization writer registry."""

from __future__ import annotations

from dataclasses import replace

from arraypipe.materialization.backend_saver import PathHelper
from arraypipe.materialization.contracts import MaterializationContext
from arraypipe.materialization.core import materialization_is_empty, writer_for
from arraypipe.materialization.input_projections import MaterializationInput
from arraypipe.materialization.materialization_path_authorities import PrimaryPathAuthority
from arraypipe.materialization.options import FileOutputOptions
from arraypipe.materialization.outputs import (
    MaterializationValue,
    Output,
    TextOutput,
)
from arraypipe.source.source_image_provenance import SourceImageProvenance

from openhcs.domains.microscopy.roi.options import (
    PointROIOptions,
    ROIOptions,
    SpatialGraphROIOptions,
    SWCOptions,
)
from arraypipe.source.source_image_identity import (
    SourceComponentMetadata,
    SourceImageIdentity,
)
from arraypipe.array_steps.stream_payload_metadata_projector import StreamSourceComponentMetadataItems
from zmqruntime.viewer_protocol import ViewerWireValue
from arraypipe.payload.roi_source_metadata import ROIFractionalZ
from arraypipe.payload.roi_source_metadata import ROIArchiveSourceMetadata
from collections.abc import Mapping, Sequence
from math import isfinite
import numpy as np
from arraypipe.measurements.runtime_measurements import MeasurementTable
from arraypipe.measurements.runtime_spatial_graph import SpatialGraph
from arraypipe.measurements.runtime_spatial_graph import SpatialGraphNode
from arraypipe.payload.runtime_image_values import ImagePayloadMetadata
from polystore.roi import PointShape, PolylineShape, ROI
import logging
from metaclass_registry.strategies import (
    AlwaysMatchesContextMixin,
    MostDerivedContextStrategyMixin,
)
from polystore.roi import extract_rois_from_labeled_mask
from dataclasses import dataclass

from typing import TypeAlias
from arraypipe.axes.axis_declarations import Axis
from arraypipe.axes.component_set import ComponentSet
from arraypipe.materialization.contracts import (
    MaterializationTargetIdentityFields,
)
from arraypipe.materialization.input_projections import (
    MaterializationInputItem,
)
from arraypipe.materialization.source_stems import SourceStemAuthority
from arraypipe.payload.runtime_plane_projection import RuntimeSlicePlaneAxis
from arraypipe.util.source_path_identity import source_path_identity
from arraypipe.dataset_sources.source_spatial_domain import SourceSpatialDomain

logger = logging.getLogger(__name__)

SourceComponentIdentity: TypeAlias = tuple[tuple[str, str], ...]

def roi_item_source_spatial_domain(
    item: MaterializationInputItem,
) -> SourceSpatialDomain:
    """Resolve the source-spatial domain used by ROI extraction for one item."""
    metadata_domain = item.metadata.source_spatial_domain.with_value_name(
        "ROI materialization source image",
    )
    return metadata_domain.with_undeclared_shape_from(
        lambda: item.metadata.spatial_shape_yx(item.data)
    )

def roi_target_source_spatial_domain(
    target: ROIMaterializationTarget,
) -> SourceSpatialDomain:
    """Return the one exact source domain represented by an ROI archive."""
    domains = tuple(roi_item_source_spatial_domain(item) for item in target.items)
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
class ROIMaterializationTargetRequest(MaterializationTargetIdentityFields):
    """Input facts needed to derive ROI archive targets."""

    source_stem_authority: SourceStemAuthority
    paths: PathHelper
    options: ROIOptions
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
            materialization_input=MaterializationInput.from_source(
                data, options
            ).runtime_slice_projected(),
            artifact_source_identity=context.artifact_source_identity,
            artifact_filename_identity=context.artifact_filename_identity,
            output_plan=context.output_plan,
            pipeline_position=context.pipeline_position,
        )

    @property
    def summary_path(self) -> str:
        return self.paths.related_output_path(self.options.summary_suffix)

    def projected_path(
        self,
        *,
        metadata: ImagePayloadMetadata,
        reference_source_stem: str,
        reference_metadata: ImagePayloadMetadata,
    ) -> str:
        """Name one projected plane from its source and compiled artifact identity."""

        source_stem = self.source_stem_authority.required_source_stem(
            metadata,
            self.artifact_filename_identity,
        )
        if self.pipeline_position is None:
            suffix = self.source_stem_authority.source_replacement_suffix(
                self.paths.name,
                metadata,
                reference_source_stem,
                reference_metadata,
            )
            if suffix is not None:
                path = str(self.paths.parent / f"{source_stem}{suffix}{self.options.roi_suffix}")
            else:
                path = str(
                    self.paths.parent / f"{self.paths.name}_{source_stem}{self.options.roi_suffix}"
                )
            if not path:
                raise RuntimeError("ROI path authority produced an empty path.")
            return path
        return str(
            self.paths.parent
            / (
                f"{source_stem}_{self.output_plan.name}"
                f"_step{self.pipeline_position}{self.options.roi_suffix}"
            )
        )

    @property
    def _plane_source_identities(self) -> tuple:
        return tuple(
            item.metadata.source_provenance.scalar_source_identity.identity
            for item in self.materialization_input.items
        )

    @property
    def _has_addressable_source_identity(self) -> bool:
        return any(identity != (None, None) for identity in self._plane_source_identities)

    @property
    def _requires_plane_source_identity(self) -> bool:
        return (
            self.materialization_input.source_plane_projection.requires_source_identity
        )

    @property
    def has_single_component_address(self) -> bool:
        items = self.materialization_input.items
        if len(items) != 1:
            return False
        return items[0].metadata.source_provenance.scalar_source_identity.has_component_metadata()

    @property
    def requires_projected_targeting(self) -> bool:
        return len(self.materialization_input.items) > 1 and (
            self._has_addressable_source_identity
            or self._requires_plane_source_identity
        )

    def validate_projected_targeting(self) -> None:
        missing_indices = tuple(
            index
            for index, identity in enumerate(self._plane_source_identities)
            if identity == (None, None)
        )
        if not missing_indices:
            return
        if (
            self._has_addressable_source_identity
            or self._requires_plane_source_identity
        ):
            raise ValueError(
                "Projected ROI planes require per-plane source identity; planes "
                f"{missing_indices!r} have neither source_path nor "
                "source_component_metadata."
            )

def roi_materialization_plane_metadata(
    target: ROIMaterializationTarget,
    variable_components: Sequence[type[Axis]],
    metadata: ImagePayloadMetadata,
) -> ImagePayloadMetadata:
    """Declare ROI-local plane metadata from the compiled output plane domain."""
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
    materialization_input = MaterializationInput.from_source(
        data,
        options,
    ).runtime_slice_projected()
    return materialization_input.source_plane_projection.requires_source_identity



@dataclass(frozen=True)
class ROIOutput(Output):
    """A rendered ROI carries a geometric domain, not an image pixel axis."""

    @property
    def source_component_domain(self) -> tuple[SourceComponentMetadata, ...] | None:

        if self.metadata is None:
            return None
        return ROIArchiveSourceMetadata(self.content).source_component_domain(
            self.metadata
        )

    @property
    def viewer_source_identity(self) -> SourceImageIdentity | None:
        domain = self.source_component_domain
        if domain is None:
            return super().viewer_source_identity
        identity = self.source_identity
        return SourceImageIdentity(
            path=identity.path if identity is not None else None,
            component_metadata=domain[0],
        )

    def stream_source_metadata_items(
        self,
        fallback_source_identity: SourceImageIdentity,
    ) -> StreamSourceComponentMetadataItems:
        domain = self.source_component_domain
        if domain is None:
            return super().stream_source_metadata_items(fallback_source_identity)
        return StreamSourceComponentMetadataItems.from_values(domain)

    def viewer_item_fields(self) -> dict[str, ViewerWireValue]:
        image_fields = super().viewer_item_fields()
        metadata = self.metadata
        if metadata is None:
            return dict(image_fields)
        return ROIArchiveSourceMetadata(self.content).stream_item_fields(
            metadata, image_fields,
        )

@dataclass(frozen=True)
class PointROIOutput(ROIOutput):
    """A point archive's represented source domain is geometric, not pixel planes."""

    @property
    def source_component_domain(self) -> tuple[SourceComponentMetadata, ...]:

        if self.metadata is None:
            raise ValueError("Point ROI output requires exact source metadata.")
        domain = ROIFractionalZ.source_component_domain(self.content, self.metadata)
        if domain is None:
            raise ValueError("Point ROI output requires fractional-Z metadata.")
        return domain



def _swc_xyz(
    coordinates: Sequence[float],
    spacing: Sequence[float],
) -> tuple[float, float, float]:
    """Project array-order coordinates into physical SWC x/y/z coordinates."""

    physical = tuple(
        float(coordinate) * float(axis_spacing)
        for coordinate, axis_spacing in zip(coordinates, spacing, strict=True)
    )
    if len(physical) == 2:
        y, x = physical
        return x, y, 0.0
    z, y, x = physical
    return x, y, z

def _swc_sample_type(node: SpatialGraphNode, default: int) -> int:
    """Return an imported sample type or the projection's declared default."""

    features = node.feature_mapping()
    if SpatialGraph.SWC_TYPE_FEATURE not in features:
        return default
    sample_type = features[SpatialGraph.SWC_TYPE_FEATURE]
    if isinstance(sample_type, bool) or not isinstance(
        sample_type,
        (int, np.integer),
    ):
        raise TypeError(
            f"SpatialGraphNode {node.node_id} "
            f"{SpatialGraph.SWC_TYPE_FEATURE!r} must be an "
            "integer."
        )
    if sample_type < 0:
        raise ValueError(
            f"SpatialGraphNode {node.node_id} "
            f"{SpatialGraph.SWC_TYPE_FEATURE!r} cannot be negative."
        )
    return int(sample_type)

def write_spatial_graph_swc(
    graph: object,
    options: SWCOptions,
    ctx: MaterializationContext,
) -> list[Output]:
    """Write a directed spatial forest as standard SWC sample rows."""

    if not isinstance(graph, SpatialGraph):
        raise TypeError(
            "SWCOptions expects a SpatialGraph payload, " f"got {type(graph).__name__}."
        )
    graph.require_directed_forest()

    physical_spacing = graph.coordinate_spacing.require_physical_coordinates()

    outgoing = {node.node_id: [] for node in graph.nodes}
    for edge in graph.edges:
        outgoing[edge.source.node_id].append(edge)
    for edges in outgoing.values():
        edges.sort(key=lambda edge: edge.edge_id)

    rows: list[str] = []
    next_sample_id = 1

    def append_sample(
        coordinates: Sequence[float],
        *,
        sample_type: int,
        radius: float,
        parent_sample_id: int,
    ) -> int:
        nonlocal next_sample_id
        sample_id = next_sample_id
        next_sample_id += 1
        x, y, z = _swc_xyz(coordinates, physical_spacing)
        rows.append(
            f"{sample_id} {sample_type} {x:.9g} {y:.9g} {z:.9g} "
            f"{radius:.9g} {parent_sample_id}"
        )
        return sample_id

    def append_descendants(node, parent_sample_id: int) -> None:
        pending = [
            (edge, parent_sample_id) for edge in reversed(outgoing[node.node_id])
        ]
        while pending:
            edge, source_sample_id = pending.pop()
            edge_parent_id = source_sample_id
            for coordinates in edge.coordinates[1:]:
                edge_parent_id = append_sample(
                    coordinates,
                    sample_type=_swc_sample_type(
                        edge.target,
                        options.process_type,
                    ),
                    radius=edge.target.radius,
                    parent_sample_id=edge_parent_id,
                )
            pending.extend(
                (child_edge, edge_parent_id)
                for child_edge in reversed(outgoing[edge.target.node_id])
            )

    for root in graph.roots():
        root_sample_id = append_sample(
            root.coordinates,
            sample_type=_swc_sample_type(root, options.root_type),
            radius=root.radius,
            parent_sample_id=-1,
        )
        append_descendants(root, root_sample_id)

    content = (
        f"# OpenHCS spatial graph: {graph.name}\n"
        "# id type x y z radius parent\n" + ("\n".join(rows) + "\n" if rows else "")
    )
    return [
        TextOutput(
            path=ctx.paths(options).primary_output_path(),
            content=content,
        )
    ]

def write_point_roi_zip(
    payload: object,
    options: PointROIOptions,
    ctx: MaterializationContext,
) -> list[Output]:
    """Write 3D measurement centres through the native ROI ZIP backend."""
    if not isinstance(payload, MeasurementTable):
        raise TypeError("PointROIOptions requires a MeasurementTable payload.")
    id_field = payload.subject.object_id_field
    if id_field is None:
        raise ValueError("PointROIOptions requires an object-measurement subject.")
    features = (options.z_feature, options.y_feature, options.x_feature)
    foreign = payload.unowned_feature_names(feature.value for feature in features)
    if foreign:
        raise ValueError(
            f"Point coordinate features are not owned by the table: {foreign!r}."
        )
    coordinate_fields = tuple(
        feature.measurement_row_field_name for feature in features
    )
    missing = {id_field, *coordinate_fields} - {field.name for field in payload.fields}
    if missing:
        raise ValueError(f"Point measurement fields are missing: {sorted(missing)!r}.")
    provenance = payload.source_provenance.with_common_scalar_identity_from_planes()
    source_planes = provenance.source_image_provenance_planes
    if not (provenance.source_identity.has_path() or source_planes.names_every_path()):
        raise ValueError(
            "Point ROI ZIP requires a source-image path or exact paths for every "
            "source plane."
        )
    rois: list[ROI] = []
    seen_labels: set[int] = set()
    for row in payload.iter_row_mappings():
        label = row[id_field]
        if isinstance(label, bool) or not isinstance(label, (int, np.integer)):
            raise ValueError("Point ROI object labels must be positive integers.")
        if label <= 0:
            raise ValueError("Point ROI object labels must be positive integers.")
        if int(label) in seen_labels:
            raise ValueError(f"Duplicate point ROI object label: {label!r}.")
        seen_labels.add(int(label))
        coordinates: list[float] = []
        for field_name in coordinate_fields:
            value = row[field_name]
            if isinstance(value, bool) or not isinstance(
                value, (int, float, np.number)
            ):
                raise ValueError(f"Point coordinate {field_name!r} must be numeric.")
            coordinate = float(value)
            if not isfinite(coordinate):
                raise ValueError(f"Point coordinate {field_name!r} must be finite.")
            coordinates.append(coordinate)
        z, y, x = coordinates
        rois.append(
            ROIFractionalZ(z).bind(
                ROI(
                    shapes=[PointShape(y=y, x=x)],
                    metadata={**row, "label": int(label)},
                )
            )
        )
    if not rois:
        raise ValueError("Point ROI ZIP requires at least one measured object.")
    metadata = ImagePayloadMetadata(source_provenance=provenance)
    output = PointROIOutput(
        path=ctx.paths(options).primary_output_path(),
        content=ROIArchiveSourceMetadata(rois).bind(metadata),
        metadata=metadata,
    )
    # Admit the domain before any persistence or publication uses this output.
    output.source_component_domain
    return [output]

def write_spatial_graph_roi_zip(
    graph: object,
    options: SpatialGraphROIOptions,
    ctx: MaterializationContext,
) -> list[Output]:
    """Write graph edges as feature-bearing polyline ROIs."""

    if not isinstance(graph, SpatialGraph):
        raise TypeError(
            "SpatialGraphROIOptions expects a SpatialGraph payload, "
            f"got {type(graph).__name__}."
        )

    source_metadata = ImagePayloadMetadata(
        source_provenance=graph.source_provenance,
        source_voxel_spacing=graph.source_voxel_spacing,
    )
    rois = []
    for edge in graph.edges:
        coordinates = np.asarray(edge.coordinates, dtype=float)
        if coordinates.shape[1] != 2:
            raise ValueError(
                "SpatialGraphROIOptions requires 2D edge coordinates because "
                "ImageJ polyline ROI archives are 2D. Use SWCOptions for 3D graphs."
            )
        segment_lengths = np.linalg.norm(np.diff(coordinates, axis=0), axis=1)
        edge_features = edge.feature_mapping()
        object_subject_metadata: Mapping[str, object] = {}
        object_subject_binding = ctx.output_plan.object_subject_binding()
        if object_subject_binding is not None:
            object_subject_metadata = object_subject_binding.feature_metadata(
                edge_features,
                producer_step_scope_id=ctx.output_plan.producer_step_scope_id,
                producer_step_index=ctx.output_plan.producer_step_index,
            )
        metadata = {
            "label": edge.edge_id,
            "area": 0.0,
            "perimeter": float(np.sum(segment_lengths)),
            "centroid": tuple(float(value) for value in coordinates.mean(axis=0)),
            "graph": graph.name,
            "edge_id": edge.edge_id,
            "source_node_id": edge.source_node_id,
            "target_node_id": edge.target_node_id,
            **edge_features,
            **object_subject_metadata,
        }
        rois.append(
            ROI(
                shapes=[PolylineShape(coordinates=coordinates)],
                metadata=metadata,
            )
        )

    return [
        Output(
            path=ctx.paths(options).primary_output_path(),
            content=ROIArchiveSourceMetadata(rois).bind(source_metadata),
            metadata=source_metadata,
        )
    ]



logger = logging.getLogger(__name__)

class CombinedROIMaterializationTargetPolicy(
    AlwaysMatchesContextMixin[ROIMaterializationTargetRequest],
    MostDerivedContextStrategyMixin[ROIMaterializationTargetRequest],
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
                    request.paths.primary_output_path()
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
        return request.has_single_component_address

    def targets(
        self,
        request: ROIMaterializationTargetRequest,
    ) -> ROIMaterializationTargets:
        item = request.materialization_input.items[0]
        output_path = request.paths.primary_output_path()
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
        request.validate_projected_targeting()
        reference_metadata = items[0].metadata
        reference_source_stem = request.source_stem_authority.required_source_stem(
            reference_metadata,
            request.artifact_filename_identity,
        )
        return tuple(
            ROIMaterializationTarget(
                archive=ROIMaterializationArchiveIdentity.from_metadata(
                    path=request.projected_path(
                        metadata=item.metadata,
                        reference_source_stem=reference_source_stem,
                        reference_metadata=reference_metadata,
                    ),
                    metadata=item.metadata,
                ),
                items=(item,),
            )
            for item in items
        )

def _coalesce_roi_materialization_targets(
    targets: ROIMaterializationTargets,
    *,
    common_source_identity: SourceImageIdentity | None = None,
) -> ROIMaterializationTargets:
    """Coalesce repeated ROI targets without allowing path identity conflicts."""
    targets_by_path: dict[str, ROIMaterializationTarget] = {}

    for target in targets:
        path = target.archive.path
        if path in targets_by_path:
            existing = targets_by_path[path]
            if (
                common_source_identity is not None
                and not existing.archive.compatible_with(target.archive)
            ):
                existing = existing.with_archive_source_identity(common_source_identity)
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

def resolve_roi_materialization_targets(
    request: ROIMaterializationTargetRequest,
) -> ROIMaterializationTargets:
    """Resolve ROI archive targets through registered cardinality policies."""
    policy = CombinedROIMaterializationTargetPolicy.for_context(
        request,
        error_subject="ROI materialization target",
    )
    targets = _coalesce_roi_materialization_targets(
        policy.targets(request),
        common_source_identity=request.artifact_source_identity,
    )
    if len(targets) > 1:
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
    return targets


ROI_ARCHIVE_SUFFIX = ".roi.zip"


def roi_candidate_paths(options: FileOutputOptions, base_path: str) -> tuple[str, ...]:
    """Candidate paths emitted by ROI materialization."""
    if not isinstance(options, ROIOptions):
        raise TypeError(
            "roi_candidate_paths requires ROIOptions, "
            f"got {options.__class__.__name__}."
        )
    paths = PathHelper(base_path, options)
    return (
        paths.primary_output_path(),
        paths.related_output_path(options.summary_suffix),
    )


def roi_primary_path(outs: list[Output]) -> str:
    """Resolve the user-visible primary path for ROI materialization outputs."""
    for out in outs:
        if out.path.endswith(ROI_ARCHIVE_SUFFIX):
            return out.path
    return PrimaryPathAuthority.first_output_path(outs)


def _roi_output_path_projection(
    data: MaterializationValue,
    options: ROIOptions,
    context: MaterializationContext,
) -> tuple[str, ...]:
    """Derive possible runtime ROI outputs from the writer's target authority."""
    request = ROIMaterializationTargetRequest.from_context(data, options, context)
    if materialization_is_empty(request.materialization_input.data):
        return (request.summary_path,)
    return (
        *(
            target.archive.path
            for target in resolve_roi_materialization_targets(request)
        ),
        request.summary_path,
    )


@writer_for(
    ROIOptions,
    primary_path=roi_primary_path,
    candidate_paths=roi_candidate_paths,
    output_path_projection=_roi_output_path_projection,
    emits_variable_component_planes=roi_emits_variable_component_planes,
)
def _write_roi_zip(
    data: MaterializationValue,
    options: ROIOptions,
    ctx: MaterializationContext,
) -> list[Output]:

    request = ROIMaterializationTargetRequest.from_context(data, options, ctx)
    materialization_input = request.materialization_input
    payload = materialization_input.data
    summary_path = request.summary_path

    if materialization_is_empty(payload):
        return [
            TextOutput(
                path=summary_path,
                content="No segmentation masks generated (empty data)\n",
            )
        ]

    targets = resolve_roi_materialization_targets(request)
    outs: list[Output] = []
    total_roi_count = 0
    roi_paths: list[str] = []
    for target in targets:
        target_rois: list = []
        for item in target.items:
            source_domain = roi_item_source_spatial_domain(item)
            rois = extract_rois_from_labeled_mask(
                item.data,
                min_area=options.min_area,
                extract_contours=options.extract_contours,
                spatial_origin_yx=source_domain.origin_yx,
                source_spatial_shape_yx=source_domain.source_shape_yx,
            )
            object_subject_binding = ctx.output_plan.object_subject_binding()
            if object_subject_binding is not None:
                rois = [
                    replace(
                        roi,
                        metadata={
                            **roi.metadata,
                            **object_subject_binding.feature_metadata(
                                roi.metadata,
                                producer_step_scope_id=(
                                    ctx.output_plan.producer_step_scope_id
                                ),
                                producer_step_index=(
                                    ctx.output_plan.producer_step_index
                                ),
                            ),
                        },
                    )
                    for roi in rois
                ]
            target_rois.extend(rois)

        total_roi_count += len(target_rois)
        if target_rois:
            roi_paths.append(target.archive.path)
            item_metadata = target.items[0].metadata
            item_metadata = item_metadata.with_source_provenance(
                item_metadata.source_provenance.with_common_scalar_identity_from_planes()
            )
            item_metadata = roi_materialization_plane_metadata(
                target,
                ctx.variable_components,
                item_metadata,
            )
            source_identity = target.archive.source_identity
            if source_identity is not None:
                item_metadata = item_metadata.with_source_provenance(
                    SourceImageProvenance(
                        source_path=source_identity.path,
                        source_component_metadata=source_identity.component_metadata,
                    ).with_missing_from(item_metadata.source_provenance)
                )
            item_metadata = item_metadata.replace_fields(
                source_spatial_domain=roi_target_source_spatial_domain(target)
            )
            outs.append(
                ROIOutput(
                    path=target.archive.path,
                    content=ROIArchiveSourceMetadata(target_rois).bind(item_metadata),
                    metadata=item_metadata,
                )
            )

    summary = (
        f"Segmentation ROIs: {total_roi_count} parent labels\n"
        "Spatial dimensions: 2D\n"
        f"Projected source planes: {len(materialization_input.items)}\n"
    )
    if roi_paths:
        summary += "ROI files:\n"
        for roi_path in roi_paths:
            summary += f"- {roi_path}\n"
    else:
        summary += "No ROIs extracted (all regions below min_area threshold)\n"
    outs.append(TextOutput(path=summary_path, content=summary))
    return outs


@writer_for(SWCOptions)
def _write_spatial_graph_swc(
    data: MaterializationValue,
    options: SWCOptions,
    ctx: MaterializationContext,
) -> list[Output]:
    return write_spatial_graph_swc(
        MaterializationInput.from_source(data, options).unprojected().data,
        options,
        ctx,
    )


@writer_for(PointROIOptions)
def _write_point_roi_zip(
    data: MaterializationValue,
    options: PointROIOptions,
    ctx: MaterializationContext,
) -> list[Output]:
    return write_point_roi_zip(
        MaterializationInput.from_source(data, options).unprojected().data,
        options,
        ctx,
    )


@writer_for(SpatialGraphROIOptions)
def _write_spatial_graph_roi_zip(
    data: MaterializationValue,
    options: SpatialGraphROIOptions,
    ctx: MaterializationContext,
) -> list[Output]:
    return write_spatial_graph_roi_zip(
        MaterializationInput.from_source(data, options).unprojected().data,
        options,
        ctx,
    )
