from __future__ import annotations

import heapq
from collections import Counter, defaultdict, deque
from dataclasses import dataclass, fields, replace
from itertools import combinations
from typing import Iterable, Mapping, Sequence

import numpy as np
from scipy import ndimage as ndi
from scipy.spatial import cKDTree
from skimage.draw import line as draw_line
from skimage.graph import MCP_Geometric
from skimage.measure import regionprops

from openhcs.core.artifacts.kinds import (
    ImageArtifactType,
    ObjectLabelsArtifactType,
    SpatialGraphArtifactType,
)
from openhcs.core.artifacts.relations import ObjectArtifactMemberSubjectRelation
from openhcs.core.artifacts.sidecars import QaCheckpoint
from openhcs.core.artifacts.specs import ArtifactSpec, MainFlowPlaneProjectionOutputSpec
from openhcs.core.artifacts.streaming import OnDemandStreaming
from openhcs.core.callable.callable_contract import CallableContract
from openhcs.core.materialization.contracts import MaterializationSpec
from openhcs.core.materialization.options import (
    ImageFileOptions,
    NameByArtifactName,
    ROIOptions,
    SpatialGraphROIOptions,
    SWCOptions,
)
from openhcs.core.measurements.runtime_spatial_graph import (
    SpatialGraph,
    SpatialGraphEdge,
    SpatialGraphNode,
)
from openhcs.core.memory.decorators import image_payload_boundary
from openhcs.core.source.source_metadata import SourceVoxelSpacing
from openhcs.processing.backends.cellprofiler.morphology_family.medial_axis import medialaxis
from openhcs.processing.backends.cellprofiler.segmentation.primary_object_diagnostics import SelectedDiagnosticPlaneImageOutput
from openhcs.utils.skan_runtime import SKAN_RUNTIME

NEURITE_OBJECT_LABEL_MATERIALIZATION = MaterializationSpec(
    ROIOptions(),
    ImageFileOptions(
        filename_suffix=".labels.tif",
        filename_identity=NameByArtifactName,
    ),
)


UNIFIED_NEURONS_OUTPUT = ArtifactSpec.output(
    "neurons",
    ObjectLabelsArtifactType,
    materialization=NEURITE_OBJECT_LABEL_MATERIALIZATION,
    relations=(ObjectArtifactMemberSubjectRelation(),),
)


NEURITE_MORPHOLOGY_OUTPUT = ArtifactSpec.output(
    "neurite_morphology",
    SpatialGraphArtifactType,
    materialization=MaterializationSpec(
        SWCOptions(),
        SpatialGraphROIOptions(),
    ),
    relations=(
        ObjectArtifactMemberSubjectRelation(
            source=UNIFIED_NEURONS_OUTPUT.ref(),
            member_id_field="label",
        ),
    ),
)


def _neurite_qa_checkpoint_output(name: str) -> ArtifactSpec:
    """Declare a source-identifiable plane checkpoint from the assembled stack."""

    return MainFlowPlaneProjectionOutputSpec.output(
        name,
        ImageArtifactType,
        sidecar_role=QaCheckpoint,
        materialization=MaterializationSpec(
            ImageFileOptions(filename_suffix=f"_{name}.checkpoint.tif")
        ),
        viewer_streaming=OnDemandStreaming,
    )


@dataclass(frozen=True)
class NeuriteDiagnosticPlanes:
    """The declared plane fields own checkpoint order and projection."""

    @classmethod
    def artifact_specs(cls) -> tuple[ArtifactSpec, ...]:
        return tuple(
            _neurite_qa_checkpoint_output(f"neurite_{field.name}")
            for field in fields(cls)
        )

    def selected_outputs(
        self, source_index: int
    ) -> tuple[SelectedDiagnosticPlaneImageOutput, ...]:
        return tuple(
            SelectedDiagnosticPlaneImageOutput(
                getattr(self, field.name)[None], (source_index,),
            )
            for field in fields(self)
        )


@dataclass(frozen=True)
class NeuriteAdmissionPlanes(NeuriteDiagnosticPlanes):
    """Original consumed stage values; field order owns checkpoint order.

    threshold_support precedes optional seeded-component retention;
    retained_support follows it. With retention disabled they are the same
    computed support, not evidence of an executed seed gate. local_support is
    the independent consumed-unit response gate, before intersection/body exclusion.
    With enhancement disabled, enhanced_response is NaN (not computed), and
    threshold_support and retained_support expose the local support actually
    consumed, not a fictitious enhanced threshold execution.
    """

    enhanced_response: np.ndarray
    threshold_support: np.ndarray
    retained_support: np.ndarray
    local_response: np.ndarray
    local_support: np.ndarray
    soma_attachment_response: np.ndarray


@dataclass(frozen=True)
class NeuriteAdmissionResult:
    """Detection and diagnostic consumers share one original execution."""

    mask: np.ndarray
    planes: NeuriteAdmissionPlanes
    outgrowth_width_px: float

    @property
    def response(self) -> np.ndarray:
        return self.planes.local_response

    def soma_attachment_labels(
        self, cell_body_labels: np.ndarray, minimum_response: float,
    ) -> np.ndarray:
        """Qualify the declared root neighborhood at the soma signal scale.

        Tubeness and the narrow opening can vanish on a broad soma-to-shaft
        transition. This distinct support is confined to the original root
        neighborhood and nearest accepted soma; it cannot admit remote tracks.
        """
        _, neighborhood = _TopologyResult.soma_neighborhood(
            cell_body_labels, self.outgrowth_width_px,
        )
        return np.where(
            self.planes.soma_attachment_response >= minimum_response,
            neighborhood, 0,
        ).astype(np.int32, copy=False)

    def skeleton_for(self, cell_body_labels: np.ndarray) -> np.ndarray:
        """Thin admitted shafts with accepted somas as solid root support.

        Tubeness can respond to a soma's perimeter without its interior. Thinning
        that hollow response first invents a ring which survives later soma
        exclusion as fringe junctions. The accepted body labels already own
        soma support; use them before thinning, without filling genuine shaft
        loops or changing the independently retained admission evidence.
        """
        bodies = np.asarray(cell_body_labels)
        if bodies.shape != self.mask.shape:
            raise ValueError("cell bodies and neurite admission must share a shape")
        skeleton = _raw_processing_leaf(medialaxis)(
            (self.mask | (bodies > 0)).astype(np.float32, copy=False)
        )
        return np.asarray(skeleton) > 0


def _chamfer_lengths(start: np.ndarray, ends: np.ndarray) -> np.ndarray:
    """Shortest 8-connected path length from one pixel to each of several."""

    steps = np.abs(np.asarray(ends, dtype=float) - np.asarray(start, dtype=float))
    diagonal = steps.min(axis=-1)
    return steps.max(axis=-1) - diagonal + np.sqrt(2.0) * diagonal


@dataclass(frozen=True)
class _ResolvedCrossing:
    """The logical arms sharing one physical junction core.

    ``arms`` names each arm by its path and the endpoint index that touches the
    core. The crossing is shared: every owner whose arms enter it passes
    through one crossing pixel, so each neuron's path, length and straightness
    include the crossing exactly as if the other neurite were absent.
    """

    node: int
    arms: tuple[tuple[int, int], ...]
    core_paths: tuple[int, ...]

    @property
    def arm_paths(self) -> tuple[int, ...]:
        return tuple(sorted({path for path, _ in self.arms}))

    def shifted(self, *, path_offset: int, node_offset: int) -> _ResolvedCrossing:
        return _ResolvedCrossing(
            self.node + node_offset,
            tuple((path + path_offset, endpoint) for path, endpoint in self.arms),
            tuple(path + path_offset for path in self.core_paths),
        )

    def outward_arms(self, path_coordinates: tuple[np.ndarray, ...]) -> list[np.ndarray]:
        """Each arm's pixels, ordered from the core outwards."""
        return [
            path_coordinates[path] if endpoint == 0 else path_coordinates[path][::-1]
            for path, endpoint in self.arms
        ]

    def replaced_span(
        self, path_coordinates: tuple[np.ndarray, ...], lookahead: int,
    ) -> np.ndarray:
        """The core and each arm's first ``lookahead`` pixels: the span whose
        medial axis the crossing distorts, which the owners' routes replace."""
        return np.concatenate([
            self.core_coordinates(path_coordinates),
            *(arm[:lookahead] for arm in self.outward_arms(path_coordinates)),
        ])

    def arm_owners(
        self, owner_skeleton: np.ndarray, path_coordinates: tuple[np.ndarray, ...],
        lookahead: int,
    ) -> tuple[int, ...]:
        """The owner of each arm: the label at its outer pixel, where the
        replaced span ends and the owner's route to the crossing pixel starts.

        Ownership after secondary adoption and signal repair is read here, not
        the first topology's path owners: an arm adopted by a neuron must stay
        joined to it through the crossing.
        """
        return tuple(
            int(owner_skeleton[tuple(arm[min(lookahead, len(arm) - 1)])])
            for arm in self.outward_arms(path_coordinates)
        )

    def passages(
        self, arm_owners: Sequence[int], path_coordinates: tuple[np.ndarray, ...],
        lookahead: int,
    ) -> tuple[np.ndarray, np.ndarray, dict[int, list[np.ndarray]]]:
        """Return the pixels this crossing replaces, its crossing pixel, and
        each owner's outer arm pixels.

        Two shafts crossing distort their medial axis within about one shaft
        width of the core: the raster arms meet in a hollow diamond or a 2x2
        block and detour around the true crossing point. The core and each
        arm's first ``lookahead`` pixels (the span the pairing already reads
        directions over) are replaced. The crossing pixel is the pixel near the
        core through which the owners' passages are shortest, so a straight
        neurite stays straight through it.
        """
        core = self.core_coordinates(path_coordinates)
        outward = self.outward_arms(path_coordinates)
        replaced = self.replaced_span(path_coordinates, lookahead)
        outer_by_owner: dict[int, list[np.ndarray]] = defaultdict(list)
        for owner, arm in zip(arm_owners, outward):
            if owner > 0:
                outer_by_owner[owner].append(arm[min(lookahead, len(arm) - 1)])
        attachment = np.concatenate([core, [arm[0] for arm in outward]])
        lower, upper = attachment.min(axis=0) - 1, attachment.max(axis=0) + 2
        candidates = np.moveaxis(np.indices(tuple(upper - lower)), 0, -1).reshape(-1, 2) + lower
        passage_lengths = sum(
            (_chamfer_lengths(outer, candidates) for outers in outer_by_owner.values()
             for outer in outers),
            np.zeros(len(candidates)),
        )
        offsets = np.linalg.norm(candidates - attachment.mean(axis=0), axis=1)
        order = np.lexsort((candidates[:, 1], candidates[:, 0], offsets,
                            np.round(passage_lengths, 9)))
        return replaced, candidates[order[0]], dict(outer_by_owner)

    def supports_owner(self, owner: int, path_owners: np.ndarray) -> bool:
        return any(int(path_owners[path]) == owner for path in self.arm_paths)

    def crossover_paths(self, path_owners: np.ndarray) -> tuple[int, ...]:
        owners = Counter(int(path_owners[path]) for path in self.arm_paths
                         if path_owners[path] > 0)
        return tuple(path for path in self.arm_paths if owners[int(path_owners[path])] == 2)

    def core_coordinates(self, path_coordinates: tuple[np.ndarray, ...]) -> np.ndarray:
        if not self.core_paths:
            return np.empty((0, 2), dtype=int)
        return np.concatenate([path_coordinates[path] for path in self.core_paths])

    def regional_core_coordinates(
        self, path_coordinates: tuple[np.ndarray, ...], shape: tuple[int, int],
        origin: tuple[int, int],
    ) -> np.ndarray:
        coordinates = self.core_coordinates(path_coordinates) - origin
        inside = np.all((coordinates >= 0) & (coordinates < shape), axis=1)
        return coordinates[inside]


@dataclass(frozen=True)
class _TopologyResult:
    path_owners: np.ndarray
    path_distances: np.ndarray
    coordinate_scale: float
    path_coordinates: tuple[np.ndarray, ...]
    path_endpoint_groups: tuple[tuple[int, int], ...]
    path_branch_types: np.ndarray
    endpoint_group_coordinates: Mapping[int, tuple[float, float]]
    transitions: Mapping[int, tuple[int, ...]]
    root_paths_by_cell: Mapping[int, tuple[int, ...]]
    branch_nodes_by_cell: Mapping[int, tuple[int, ...]]
    resolved_crossings: tuple[_ResolvedCrossing, ...]
    centerline_smoothing_sigma_px: float = 0.0

    def path_centerline(self, path: int) -> np.ndarray:
        """Canonical graph geometry, distinct from integer detection support.

        Resolve shared endpoints here, not in the exporter. Smooth uniformly
        sampled arc length with an odd-reflected residual about the endpoint
        chord: straight paths and fixed endpoints are preserved. Limit the
        entire displacement field together to half a native pixel, retaining
        the smoothing shape without independent per-point clipping artefacts.
        """
        coordinates = self.path_coordinates[path].astype(float, copy=True)
        first, last = self.path_endpoint_groups[path]
        coordinates[0] = self.endpoint_group_coordinates[first]
        coordinates[-1] = self.endpoint_group_coordinates[last]
        if self.centerline_smoothing_sigma_px == 0 or len(coordinates) < 3:
            return coordinates
        distance = np.r_[0.0, np.cumsum(np.linalg.norm(np.diff(coordinates, axis=0), axis=1))]
        if distance[-1] == 0:
            return coordinates
        samples = np.linspace(0, distance[-1], max(3, int(np.ceil(distance[-1] / 0.5)) + 1))
        uniform = np.column_stack([np.interp(samples, distance, axis) for axis in coordinates.T])
        chord = coordinates[0] + (samples / samples[-1])[:, None] * (coordinates[-1] - coordinates[0])
        sigma = self.centerline_smoothing_sigma_px / (samples[1] - samples[0])
        # Past the whole path, a larger kernel supplies no additional local
        # information. Bound allocation by the already sampled path length.
        sigma = min(sigma, len(samples) - 1)
        radius = int(np.ceil(4 * sigma))
        residual = np.pad(uniform - chord, ((radius, radius), (0, 0)), mode="reflect", reflect_type="odd")
        smoothed = ndi.gaussian_filter1d(residual, sigma, axis=0)[radius:-radius] + chord
        fitted = np.column_stack([np.interp(distance, samples, axis) for axis in smoothed.T])
        delta = fitted - coordinates
        delta[[0, -1]] = 0
        displacement = float(np.linalg.norm(delta, axis=1).max())
        return coordinates + delta * (min(1.0, 0.5 / displacement) if displacement else 1.0)

    @property
    def path_lengths(self) -> np.ndarray:
        """Lengths derived from the exported centreline, never a second input."""
        return np.array([
            np.linalg.norm(np.diff(self.path_centerline(path), axis=0), axis=1).sum()
            * self.coordinate_scale for path in range(len(self.path_coordinates))
        ])

    @property
    def path_euclidean_lengths(self) -> np.ndarray:
        return np.array([
            np.linalg.norm(np.subtract(self.endpoint_group_coordinates[last], self.endpoint_group_coordinates[first]))
            * self.coordinate_scale for first, last in self.path_endpoint_groups
        ])

    def prune_short_branches(
        self,
        minimum_length: float,
        *,
        minimum_soma_extension: float = 0.0,
        cell_body_labels: np.ndarray,
        branch_support: np.ndarray,
        outgrowth_width_px: float,
    ) -> _TopologyResult:
        """Prune short outward trees without changing soma or crossing identity.

        Leaf elimination orients pendant trees toward their existing soma roots
        or cyclic core. Each child's height is its longest continuation, not
        the sum of its daughters. Within a pendant tree the longest child
        continues its parent's shaft, even when shorter side arms disappear.
        Preserve exact longest ties: path enumeration cannot choose biology.
        At a core with multiple unpeeled incidences there is no incoming tree
        shaft to continue, so each attached arm must qualify independently.
        Anchoring both ends of existing soma attachment paths preserves the
        topology's root declaration while measuring its outward continuations.
        An isolated root tree must also reach the minimum; proximity to a soma
        is not an exemption for a short complete process.
        Loops and routes between roots never become leaves. The independent
        soma-extension control removes whole surviving components confined to
        their own soma's neighborhood, including loops, without clipping the
        attachments of components that extend out of that neighborhood.
        """
        if (minimum_length == 0 and minimum_soma_extension == 0) or not self.owned_paths():
            return self

        incidence: dict[tuple[int, int], list[int]] = defaultdict(list)
        endpoints = {}
        crossing_core_paths = self.crossing_core_paths
        for path in self.owned_paths():
            if path in crossing_core_paths:
                continue
            owner = int(self.path_owners[path])
            ends = tuple((owner, group) for group in self.path_endpoint_groups[path])
            endpoints[path] = ends
            for node in ends:
                incidence[node].append(path)  # A self-loop supplies two incidences.
        anchors = {
            node for roots in self.root_paths_by_cell.values() for path in roots
            if path in endpoints for node in endpoints[path]
        }
        degree = {node: len(paths) for node, paths in incidence.items()}
        path_lengths = self.path_lengths
        leaves = deque(node for node in incidence if degree[node] == 1 and node not in anchors)
        heights: dict[tuple[int, int], float] = defaultdict(float)
        children: dict[tuple[int, int], list[int]] = defaultdict(list)
        outward_end = {}
        peeled = set()
        while leaves:
            node = leaves.popleft()
            if degree[node] != 1:
                continue
            path = next(path for path in incidence[node] if path not in peeled)
            first, second = endpoints[path]
            parent = second if node == first else first
            peeled.add(path)
            outward_end[path] = node
            children[parent].append(path)
            reach = float(path_lengths[path]) + heights[node]
            heights[parent] = max(heights[parent], reach)
            degree[node] -= 1
            degree[parent] -= 1
            if degree[parent] == 1 and parent not in anchors:
                leaves.append(parent)

        # Decide after orienting the whole tree. Cutting every short child
        # against the original junction would also cut its longest tip after
        # the shorter side arm vanished, leaving an artificial shaft stump.
        # Heights remain valid: the longest continuation is never cut within
        # a surviving tree; a rejected whole arm takes all its children with it.
        cuts = [
            path for parent, paths in children.items() for path in paths
            if (reach := float(path_lengths[path]) + heights[outward_end[path]]) < minimum_length
            and (degree[parent] >= 2 or reach < heights[parent])
        ]

        # A root whose two ends have no other unpeeled edge is a standalone
        # process tree, not a connection to another root or a cyclic core.
        short_roots = {
            path for roots in self.root_paths_by_cell.values() for path in roots
            if path in endpoints and endpoints[path][0] != endpoints[path][1]
            and all(degree[node] == 1 for node in endpoints[path])
            and path_lengths[path] + max(heights[node] for node in endpoints[path]) < minimum_length
        }
        cuts.extend(short_roots)
        removed = set()
        while cuts:
            path = cuts.pop()
            if path in removed:
                continue
            removed.add(path)
            ends = endpoints[path] if path in short_roots else (outward_end[path],)
            for node in ends:
                cuts.extend(children[node])
        if minimum_soma_extension > 0:
            removed.update(self.soma_confined_paths(
                minimum_soma_extension, cell_body_labels, excluded_paths=removed,
            ))
        if not removed:
            return self
        owners = self.path_owners.copy()
        distances = self.path_distances.copy()
        owners[list(removed)] = 0
        distances[list(removed)] = np.inf
        pruned = replace(
            self, path_owners=owners, path_distances=distances,
            transitions={
                path: (() if path in removed else tuple(n for n in neighbors if n not in removed))
                for path, neighbors in self.transitions.items()
            },
            root_paths_by_cell={
                cell: tuple(path for path in roots if path not in removed)
                for cell, roots in self.root_paths_by_cell.items()
            },
        )
        branch_types, branch_nodes = pruned.classify_owned_endpoints(
            branch_support=branch_support, cell_body_labels=cell_body_labels,
            outgrowth_width_px=outgrowth_width_px,
            merge_radius=max(1.0, outgrowth_width_px),
        )
        return replace(pruned, path_branch_types=branch_types, branch_nodes_by_cell=branch_nodes)

    def soma_confined_paths(
        self, minimum_extension: float, cell_body_labels: np.ndarray, *,
        excluded_paths: set[int],
    ) -> set[int]:
        """Owned connected components that never leave their soma neighborhood.

        Use the existing logical transitions, including resolved crossings,
        rather than reconnecting paths by pixel contact or through the soma.
        Distance belongs to the component's own soma, never the nearest foreign
        cell. Integer detection coordinates determine spatial support; retained
        centreline geometry is unchanged. Bound each distance transform by that
        soma's box plus the requested distance, not by the entire image.
        """
        paths_by_owner: dict[int, set[int]] = defaultdict(set)
        for path in self.owned_paths():
            if path not in excluded_paths:
                paths_by_owner[int(self.path_owners[path])].add(path)
        body_slices = ndi.find_objects(cell_body_labels)
        margin = int(np.ceil(min(
            minimum_extension / self.coordinate_scale, max(cell_body_labels.shape),
        ))) + 1
        removed: set[int] = set()
        for owner, remaining in paths_by_owner.items():
            body_slice = body_slices[owner - 1] if owner <= len(body_slices) else None
            if body_slice is None:
                raise ValueError(f"Owned neurite {owner} has no cell body")
            lower = np.maximum(0, [axis.start - margin for axis in body_slice])
            upper = np.minimum(cell_body_labels.shape, [axis.stop + margin for axis in body_slice])
            region = tuple(slice(int(start), int(stop)) for start, stop in zip(lower, upper))
            distance = ndi.distance_transform_edt(cell_body_labels[region] != owner)
            while remaining:
                seed = remaining.pop()
                component = {seed}
                frontier = [seed]
                while frontier:
                    path = frontier.pop()
                    adjacent = remaining.intersection(self.transitions[path])
                    remaining.difference_update(adjacent)
                    component.update(adjacent)
                    frontier.extend(adjacent)
                for path in component:
                    coordinates = self.path_coordinates[path]
                    if np.any((coordinates < lower) | (coordinates >= upper)):
                        break
                    if np.any(distance[tuple((coordinates - lower).T)] * self.coordinate_scale >= minimum_extension):
                        break
                else:
                    removed.update(component)
        return removed

    @staticmethod
    def soma_attachment_radius(outgrowth_width_px: float) -> int:
        return max(1, int(np.ceil(outgrowth_width_px)) + 2)

    @staticmethod
    def crossing_lookahead(outgrowth_width_px: float) -> int:
        """Arm pixels within which a crossing distorts the medial axis."""
        return max(2, int(np.ceil(outgrowth_width_px)))

    @classmethod
    def soma_neighborhood(
        cls, cell_body_labels: np.ndarray, outgrowth_width_px: float,
    ) -> tuple[np.ndarray, np.ndarray]:
        distance, nearest = ndi.distance_transform_edt(
            cell_body_labels == 0, return_indices=True,
        )
        labels = np.where(
            distance <= cls.soma_attachment_radius(outgrowth_width_px),
            cell_body_labels[tuple(nearest)], 0,
        )
        return distance, labels

    @classmethod
    def soma_ownership_seeds(
        cls, cell_body_labels: np.ndarray, outgrowth_width_px: float,
        path_coordinates: Sequence[np.ndarray],
    ) -> dict[int, tuple[int, ...]]:
        """Near-body evidence seeds ownership, not biological process count."""
        _, neighborhood = cls.soma_neighborhood(cell_body_labels, outgrowth_width_px)
        roots = {}
        for path, coordinates in enumerate(path_coordinates):
            labels = neighborhood[tuple(coordinates.T)]
            labels = labels[labels > 0]
            if labels.size:
                roots[path] = tuple(label for label, _ in Counter(map(int, labels)).most_common())
        return roots

    @classmethod
    def soma_process_roots(
        cls, cell_body_labels: np.ndarray, outgrowth_width_px: float,
        path_coordinates: Sequence[np.ndarray],
        transitions: Mapping[int, Iterable[int]],
        path_owners: np.ndarray,
    ) -> dict[int, tuple[int, ...]]:
        """Seed proximal attachments, not every daughter in the root zone.

        A near-soma branch can put its stem and daughters inside the same
        neighborhood. Only a local minimum of distance to that soma starts a
        process. Connected equal-distance paths form one attachment plateau;
        distinct exits separated by a more distal junction remain separate.
        """
        distance, neighborhood = cls.soma_neighborhood(
            cell_body_labels, outgrowth_width_px,
        )
        proximity_by_owner: dict[int, dict[int, float]] = defaultdict(dict)
        for path, coordinates in enumerate(path_coordinates):
            owner = int(path_owners[path])
            if owner <= 0:
                continue
            labels = neighborhood[tuple(coordinates.T)]
            path_distances = distance[tuple(coordinates.T)]
            if np.any(labels == owner):
                proximity_by_owner[owner][path] = float(
                    path_distances[labels == owner].min()
                )
        roots: dict[int, list[int]] = defaultdict(list)
        for owner, proximity in proximity_by_owner.items():
            remaining = set(proximity)
            while remaining:
                seed = min(remaining)
                plateau = {seed}
                frontier = [seed]
                remaining.remove(seed)
                while frontier:
                    path = frontier.pop()
                    adjacent = {
                        neighbor for neighbor in transitions[path]
                        if neighbor in remaining
                        and proximity[neighbor] == proximity[seed]
                    }
                    remaining.difference_update(adjacent)
                    plateau.update(adjacent)
                    frontier.extend(sorted(adjacent))
                if any(
                    neighbor in proximity
                    and proximity[neighbor] < proximity[seed]
                    for path in plateau for neighbor in transitions[path]
                ):
                    continue
                roots[owner].append(min(plateau))
        return {owner: tuple(sorted(paths)) for owner, paths in roots.items()}

    def classify_owned_endpoints(
        self,
        *,
        branch_support: np.ndarray,
        cell_body_labels: np.ndarray,
        outgrowth_width_px: float,
        merge_radius: float,
    ) -> tuple[np.ndarray, dict[int, tuple[int, ...]]]:
        """Derive path types and branch events from the same final ownership.

        Logical crossing groups can span several physical skeleton nodes. A
        physical anchor's incidence is therefore not their degree. Count
        distinct image corridors at each logical endpoint, excluding crossing
        cores. Paths sharing one corridor do not supply additional arms. Inspect
        successive perimeters within the declared shaft-width neighborhood:
        real daughters can share a thick junction before separating. A
        medial-axis star wholly inside one foreground disc is a cap. A short
        proximal arm must terminate against its own soma; merely passing near
        a soma does not qualify. Trace geometry and nominal owners are unchanged.
        """
        endpoint_paths: dict[tuple[int, int], set[int]] = defaultdict(set)
        owned_paths: dict[int, list[int]] = defaultdict(list)
        crossing_core_paths = self.crossing_core_paths
        for path_index, groups in enumerate(self.path_endpoint_groups):
            owner = int(self.path_owners[path_index])
            if owner > 0:
                owned_paths[owner].append(path_index)
            if owner > 0 and path_index not in crossing_core_paths:
                for group in set(groups):
                    endpoint_paths[owner, group].add(path_index)
        body_neighbor_offsets = np.argwhere(np.ones((3, 3), dtype=bool)) - 1
        body_slices = ndi.find_objects(cell_body_labels)
        support_owners = _expand_skeleton_ownership(
            _render_owned_skeleton(branch_support.shape, self),
            branch_support,
            outgrowth_width_px,
        )
        branch_groups: dict[int, list[int]] = defaultdict(list)
        for owner, owner_paths in owned_paths.items():
            candidates = {
                group: paths for (cell, group), paths in endpoint_paths.items()
                if cell == owner and len(paths) >= 3
            }
            if not candidates:
                continue
            coordinates = np.concatenate([self.path_coordinates[path] for path in owner_paths])
            lower, upper = coordinates.min(axis=0), coordinates.max(axis=0) + 1
            body_slice = body_slices[owner - 1] if owner <= len(body_slices) else None
            if body_slice is not None:
                lower = np.minimum(lower, [axis.start for axis in body_slice])
                upper = np.maximum(upper, [axis.stop for axis in body_slice])
            margin = self.soma_attachment_radius(outgrowth_width_px)
            lower = np.maximum(0, lower - margin)
            upper = np.minimum(cell_body_labels.shape, upper + margin)
            region = tuple(slice(int(start), int(stop)) for start, stop in zip(lower, upper))
            local_bodies = cell_body_labels[region]
            own_trace = np.zeros(local_bodies.shape, dtype=np.int32)
            own_trace[tuple((coordinates - lower).T)] = owner
            # Nearby foreign shafts cannot enlarge this owner's junction disc.
            # Explicit path coordinates retain shared crossing identity even
            # where the raster projection can store only one nominal owner.
            foreground = (support_owners[region] == owner) | (own_trace > 0)
            foreground |= local_bodies == owner
            foreground &= (local_bodies == 0) | (local_bodies == owner)
            foreground_radius = ndi.distance_transform_edt(foreground)
            for group, paths in candidates.items():
                # Sample physical endpoints, not fractional exported centroids.
                centers = np.unique(np.asarray([
                    self.path_coordinates[path][0 if endpoint == 0 else -1] - lower
                    for path in paths for endpoint in (0, 1)
                    if self.path_endpoint_groups[path][endpoint] == group
                ]), axis=0)
                radii = foreground_radius[tuple(centers.T)]
                neighborhood_radii = radii + outgrowth_width_px
                ring_lower = np.maximum(0, np.floor((centers - neighborhood_radii[:, None]).min(axis=0)).astype(int) - 2)
                ring_upper = np.minimum(local_bodies.shape, np.ceil((centers + neighborhood_radii[:, None]).max(axis=0)).astype(int) + 3)
                ring_slice = tuple(slice(int(start), int(stop)) for start, stop in zip(ring_lower, ring_upper))
                grid = np.moveaxis(np.indices(tuple(ring_upper - ring_lower)), 0, -1) + ring_lower
                distances = np.linalg.norm(grid[:, :, None] - centers, axis=3)
                for expansion in range(int(np.floor(outgrowth_width_px)) + 1):
                    perimeter_radii = radii + expansion
                    core = np.any(distances <= perimeter_radii, axis=2)
                    ring = ndi.binary_dilation(core, structure=np.ones((3, 3), dtype=bool)) & ~core
                    ring &= foreground[ring_slice] & (local_bodies[ring_slice] == 0)
                    corridors, _ = ndi.label(ring, structure=np.ones((3, 3), dtype=bool))
                    resolved_corridors: set[int] = set()
                    proximal_arm = False
                    for path in paths:
                        groups = self.path_endpoint_groups[path]
                        for endpoint in (0, 1):
                            if groups[endpoint] != group:
                                continue
                            arm = self.path_coordinates[path][::1 if endpoint == 0 else -1] - lower
                            inside_core = np.any(np.linalg.norm(arm[:, None] - centers, axis=2) <= perimeter_radii, axis=1)
                            departures = np.flatnonzero(~inside_core)
                            if departures.size:
                                first_exit = arm[departures[0]] - ring_lower
                                if np.all((first_exit >= 0) & (first_exit < corridors.shape)):
                                    corridor = int(corridors[tuple(first_exit)])
                                    if corridor:
                                        resolved_corridors.add(corridor)
                            elif groups[0] != groups[1]:
                                # Only the opposite endpoint can be a short root.
                                neighbors = arm[-1] + body_neighbor_offsets
                                inside = np.all((neighbors >= 0) & (neighbors < local_bodies.shape), axis=1)
                                if np.any(local_bodies[tuple(neighbors[inside].T)] == owner):
                                    proximal_arm = True
                    if len(resolved_corridors) + int(proximal_arm) >= 3:
                        branch_groups[owner].append(group)
                        break
        qualified_groups = {
            (owner, group) for owner, groups in branch_groups.items() for group in groups
        }
        branch_types = np.zeros(len(self.path_owners), dtype=np.int32)
        for path_index, groups in enumerate(self.path_endpoint_groups):
            owner = int(self.path_owners[path_index])
            if owner <= 0 or path_index in crossing_core_paths:
                continue
            branch_types[path_index] = (
                3 if groups[0] == groups[1] else sum(
                    (owner, group) in qualified_groups for group in groups
                )
            )
        coordinates = {
            group: np.asarray(coordinate)
            for group, coordinate in self.endpoint_group_coordinates.items()
        }
        return branch_types, {
            owner: _merge_nearby_nodes(groups, coordinates, radius=merge_radius)
            for owner, groups in branch_groups.items()
        }

    @property
    def crossing_nodes(self) -> frozenset[int]:
        return frozenset(crossing.node for crossing in self.resolved_crossings)

    @property
    def crossing_paths(self) -> frozenset[int]:
        return frozenset(path for crossing in self.resolved_crossings
                         for path in crossing.crossover_paths(self.path_owners))

    @property
    def multi_owner_crossing_count(self) -> int:
        """Resolved crossings whose crossover arms belong to two or more neurons."""
        return sum(
            len({int(self.path_owners[path])
                 for path in crossing.crossover_paths(self.path_owners)}) >= 2
            for crossing in self.resolved_crossings
        )

    @property
    def crossing_core_paths(self) -> frozenset[int]:
        return frozenset(path for crossing in self.resolved_crossings
                         for path in crossing.core_paths)

    def crossing_core_coordinates(self, *, owner: int) -> np.ndarray:
        coordinates = [crossing.core_coordinates(self.path_coordinates)
                       for crossing in self.resolved_crossings
                       if crossing.supports_owner(owner, self.path_owners)]
        return np.concatenate(coordinates) if coordinates else np.empty((0, 2), dtype=int)

    def crossing_core_mask(
        self, shape: tuple[int, int], *,
        origin: tuple[int, int] = (0, 0),
    ) -> np.ndarray:
        """Project the physical cores reserved by resolved logical crossings."""
        mask = np.zeros(shape, dtype=bool)
        for crossing in self.resolved_crossings:
            coordinates = crossing.regional_core_coordinates(
                self.path_coordinates, shape, origin,
            )
            mask[tuple(coordinates.T)] = True
        return mask

    def crossing_support_mask(
        self, occupied_owners: np.ndarray, *, owner: int,
        origin: tuple[int, int],
    ) -> np.ndarray:
        """Project one logical owner's core without overwriting foreign input."""
        mask = np.zeros(occupied_owners.shape, dtype=bool)
        for crossing in self.resolved_crossings:
            if not crossing.supports_owner(owner, self.path_owners):
                continue
            coordinates = crossing.regional_core_coordinates(
                self.path_coordinates, occupied_owners.shape, origin,
            )
            current = occupied_owners[tuple(coordinates.T)]
            arm_owners = self.path_owners[list(crossing.arm_paths)]
            coordinates = coordinates[(current == 0) | np.isin(current, arm_owners)]
            mask[tuple(coordinates.T)] = True
        return mask

    def crossing_span_mask(
        self, shape: tuple[int, int], outgrowth_width_px: float,
    ) -> np.ndarray:
        """Pixels of every resolved crossing's replaced span."""
        lookahead = self.crossing_lookahead(outgrowth_width_px)
        mask = np.zeros(shape, dtype=bool)
        for crossing in self.resolved_crossings:
            mask[tuple(crossing.replaced_span(self.path_coordinates, lookahead).T)] = True
        return mask

    def crossing_routes(
        self, owner_skeleton: np.ndarray, *, owner: int, outgrowth_width_px: float,
        region: tuple[slice, slice] = (slice(None), slice(None)),
    ) -> tuple[np.ndarray, np.ndarray]:
        """Return, within ``region``, the pixels the owner's crossings replace
        and its routes.

        Each arm whose outer pixel carries the owner in ``owner_skeleton`` (the
        whole image, after adoption and repair) is joined to the shared
        crossing pixel by a digital straight line. Two owners crossing
        therefore both traverse the crossing pixel; the label image can show
        only one of them, but the topology built from these routes measures
        the crossing for both.
        """
        lookahead = self.crossing_lookahead(outgrowth_width_px)
        local = owner_skeleton[region]
        shape = np.asarray(local.shape)
        offset = np.asarray([axis.indices(size)[0]
                             for axis, size in zip(region, owner_skeleton.shape)])
        replaced = np.zeros(local.shape, dtype=bool)
        routes = np.zeros(local.shape, dtype=bool)

        def inside(coordinates: np.ndarray) -> np.ndarray:
            return coordinates[np.all((coordinates >= 0) & (coordinates < shape), axis=1)]

        for crossing in self.resolved_crossings:
            arm_owners = crossing.arm_owners(owner_skeleton, self.path_coordinates, lookahead)
            if owner not in arm_owners:
                continue
            crossing_pixels, centre, outer_by_owner = crossing.passages(
                arm_owners, self.path_coordinates, lookahead,
            )
            replaced[tuple(inside(crossing_pixels - offset).T)] = True
            for outer in outer_by_owner[owner]:
                route = np.column_stack(draw_line(*outer, *centre)) - offset
                routes[tuple(inside(route).T)] = True
        return replaced, routes

    def shared_trace_owners(self) -> dict[tuple[int, int], tuple[int, ...]]:
        """Trace pixels that the paths of several owners traverse.

        Resolved crossings are the source: each owner's route passes the
        shared crossing pixel. Derived from the paths, not the label image.
        """
        owned = [path for path, owner in enumerate(self.path_owners) if owner > 0]
        if not owned:
            return {}
        rows = np.unique(np.concatenate([
            np.column_stack((
                self.path_coordinates[path],
                np.full(len(self.path_coordinates[path]), self.path_owners[path]),
            ))
            for path in owned
        ]), axis=0)
        keys = rows[:, 0] * (int(rows[:, 1].max()) + 1) + rows[:, 1]
        unique_keys, counts = np.unique(keys, return_counts=True)
        owners_by_pixel: dict[tuple[int, int], list[int]] = defaultdict(list)
        for row, column, owner in rows[np.isin(keys, unique_keys[counts > 1])].tolist():
            owners_by_pixel[row, column].append(owner)
        return {pixel: tuple(owners) for pixel, owners in owners_by_pixel.items()}

    def owned_paths(self) -> tuple[int, ...]:
        return tuple(int(path) for path in np.flatnonzero(self.path_owners > 0))

    def endpoint_pixels(self, paths: Iterable[int], groups: set[int]) -> np.ndarray:
        """Physical endpoint pixels of ``paths`` that sit at any of ``groups``."""
        pixels = [
            self.path_coordinates[path][0 if endpoint == 0 else -1]
            for path in paths
            for endpoint, group in enumerate(self.path_endpoint_groups[path])
            if group in groups
        ]
        return np.asarray(pixels, dtype=int).reshape(-1, 2)


def _raw_processing_leaf(func):
    """Resolve a composed leaf's runtime body through its callable contract.

    The bare arrays this module builds become payloads where they enter the leaf.
    """

    return image_payload_boundary(
        CallableContract.from_callable(func).resolve_raw_runtime_callable()
    )


def _repair_signal_supported_skeleton(
    labels: np.ndarray,
    admission: NeuriteAdmissionResult,
    owner_regions: np.ndarray,
    cell_body_labels: np.ndarray,
    *,
    minimum_response: float,
    crossing_topology: _TopologyResult,
) -> np.ndarray:
    """Connect owned fragments only through continuous same-owner image evidence.

    Each owner starts at a point inside its cell body. A deterministic
    multi-source least-cost search may traverse that body, already accepted
    skeleton pixels, or admitted shaft pixels belonging to the owner's
    propagated region. Local intensity alone does not establish shaft support:
    the original enhancement/admission owner decides it. Resolved crossings
    retain their separately qualified shared core. Unsupported or foreign-owner
    fragments are removed instead of receiving inferred chords.
    """

    repaired = np.asarray(labels, dtype=np.int32).copy()
    response = np.asarray(admission.response, dtype=float)
    shaft_support = np.asarray(admission.mask, dtype=bool)
    regions = np.asarray(owner_regions, dtype=np.int32)
    bodies = np.asarray(cell_body_labels, dtype=np.int32)
    if not repaired.shape == response.shape == shaft_support.shape == regions.shape == bodies.shape:
        raise ValueError(
            "labels, admission, owner_regions, and cell_body_labels must "
            "have the same shape"
        )
    if not np.isfinite(minimum_response) or minimum_response < 0:
        raise ValueError("minimum_response must be finite and >= 0")

    soma_attachments = admission.soma_attachment_labels(bodies, minimum_response)

    connectivity = np.ones((3, 3), dtype=bool)
    owner_bounds: dict[int, list[tuple[int, int, int, int]]] = defaultdict(list)
    for owner_source in (repaired, regions, bodies):
        for owner_region in regionprops(owner_source):
            owner_bounds[int(owner_region.label)].append(owner_region.bbox)
    owners = sorted(int(region.label) for region in regionprops(repaired))
    for owner in owners:
        bounds = owner_bounds[owner]
        core_coordinates = crossing_topology.crossing_core_coordinates(owner=owner)
        if len(core_coordinates):
            low = core_coordinates.min(axis=0)
            high = core_coordinates.max(axis=0) + 1
            bounds.append((int(low[0]), int(low[1]), int(high[0]), int(high[1])))
        owner_slice = (
            slice(
                min(bound[0] for bound in bounds),
                max(bound[2] for bound in bounds),
            ),
            slice(
                min(bound[1] for bound in bounds),
                max(bound[3] for bound in bounds),
            ),
        )
        local_repaired = repaired[owner_slice].copy()
        local_response = response[owner_slice]
        local_shaft_support = shaft_support[owner_slice]
        local_regions = regions[owner_slice]
        local_bodies = bodies[owner_slice]
        body_mask = local_bodies == owner
        foreign_body = (local_bodies > 0) & ~body_mask
        # A pre-existing topology assignment cannot grant passage through a
        # different accepted soma, even before the final interior stripping.
        local_repaired[(local_repaired == owner) & foreign_body] = 0
        original_owner = (local_repaired == owner) & ~body_mask
        origin = (owner_slice[0].start, owner_slice[1].start)
        local_core = crossing_topology.crossing_core_mask(
            local_repaired.shape, origin=origin,
        )
        local_shared_core = crossing_topology.crossing_support_mask(
            labels[owner_slice], owner=owner, origin=origin,
        )
        original_core_values = local_repaired[local_shared_core].copy()
        shared_signal_support = (
            local_shared_core & (local_response >= minimum_response)
            & ((local_bodies == 0) | body_mask)
        )
        local_repaired[(local_repaired == owner) & body_mask] = 0
        if not np.any(original_owner):
            repaired[owner_slice] = local_repaired
            continue
        body_coordinates = np.argwhere(body_mask)
        if not len(body_coordinates):
            raise ValueError(
                f"Neurite topology owner {owner} has no corresponding cell body."
            )
        body_centroid = body_coordinates.mean(axis=0)
        soma_coordinate = tuple(
            int(value)
            for value in body_coordinates[
                np.argmin(np.sum((body_coordinates - body_centroid) ** 2, axis=1))
            ]
        )
        local_repaired[soma_coordinate] = owner
        # The topology has already paired this owner's logical arms. Use their
        # signal-qualified shared core temporarily, without giving the pixel a
        # permanent exclusive neuron identity or crossing foreign bodies.
        local_repaired[shared_signal_support] = owner
        occupied_by_other_owner = (local_repaired > 0) & (local_repaired != owner)
        signal_support = local_shaft_support & (local_regions == owner)
        root_support = soma_attachments[owner_slice] == owner
        allowed = (
            signal_support | original_owner | body_mask | shared_signal_support | root_support
        ) & ~occupied_by_other_owner & ~foreign_body & (
            ~local_core | shared_signal_support | original_owner | body_mask
        )

        while True:
            components, _ = ndi.label(
                local_repaired == owner,
                structure=connectivity,
            )
            root_component = int(components[soma_coordinate])
            connected = components == root_component
            targets = original_owner & ~connected
            if not np.any(targets):
                break
            path = _least_cost_supported_path(
                allowed,
                local_response,
                connected,
                targets,
                preferred=(original_owner | body_mask),
                minimum_response=minimum_response,
            )
            if path is None:
                break
            local_repaired[tuple(path.T)] = owner

        components, _ = ndi.label(
            local_repaired == owner,
            structure=connectivity,
        )
        root_component = int(components[soma_coordinate])
        local_repaired[(local_repaired == owner) & (components != root_component)] = 0
        local_repaired[local_shared_core] = original_core_values
        repaired[owner_slice] = local_repaired
    return repaired


def _least_cost_supported_path(
    allowed: np.ndarray,
    signal_response: np.ndarray,
    starts: np.ndarray,
    targets: np.ndarray,
    *,
    preferred: np.ndarray,
    minimum_response: float,
) -> np.ndarray | None:
    """Return one deterministic 8-connected path over accepted support pixels."""

    pixel_cost = np.full(allowed.shape, np.inf, dtype=float)
    if minimum_response > 0:
        supported_response = np.maximum(signal_response, minimum_response)
        pixel_cost[allowed] = 1.0 + (minimum_response / supported_response[allowed])
    else:
        pixel_cost[allowed] = 1.0
    pixel_cost[preferred & allowed] = 0.5

    start_coordinates = [
        tuple(int(value) for value in coordinate)
        for coordinate in np.argwhere(starts & allowed)
    ]
    target_coordinates = [
        tuple(int(value) for value in coordinate)
        for coordinate in np.argwhere(targets & allowed)
    ]
    if not start_coordinates or not target_coordinates:
        return None
    path_finder = MCP_Geometric(pixel_cost, fully_connected=True)
    cumulative_costs, _ = path_finder.find_costs(
        starts=start_coordinates,
        ends=target_coordinates,
        find_all_ends=False,
    )
    reachable_targets = [
        coordinate
        for coordinate in target_coordinates
        if np.isfinite(cumulative_costs[coordinate])
    ]
    if not reachable_targets:
        return None
    destination = min(
        reachable_targets,
        key=lambda coordinate: (cumulative_costs[coordinate], *coordinate),
    )
    return np.asarray(path_finder.traceback(destination), dtype=np.int32)


def _remove_three_pixel_cycles(
    skeleton: np.ndarray,
    connectivity: np.ndarray,
) -> np.ndarray:
    """Remove endpoint-free three-pixel components that cannot encode a path."""

    component_labels, component_count = ndi.label(
        skeleton,
        structure=connectivity,
    )
    if component_count == 0:
        return skeleton

    component_sizes = np.bincount(component_labels.ravel())
    candidate_labels = np.flatnonzero(component_sizes == 3)
    candidate_labels = candidate_labels[candidate_labels != 0]
    if len(candidate_labels) == 0:
        return skeleton

    neighborhood = connectivity.copy()
    neighborhood[(1,) * skeleton.ndim] = False
    pixel_degrees = ndi.convolve(
        skeleton.astype(np.uint8, copy=False),
        neighborhood.astype(np.uint8, copy=False),
        mode="constant",
        cval=0,
    )
    cycle_labels = tuple(
        int(component_label)
        for component_label in candidate_labels
        if np.all(pixel_degrees[component_labels == component_label] == 2)
    )
    if not cycle_labels:
        return skeleton
    return skeleton & ~np.isin(component_labels, cycle_labels)


def _analyze_topology(
    skeleton: np.ndarray,
    cell_body_labels: np.ndarray,
    coordinate_scale: float,
    outgrowth_width_px: float,
    *,
    branch_support: np.ndarray,
    assigned_path_labels: np.ndarray | None = None,
) -> _TopologyResult:
    if branch_support.shape != skeleton.shape:
        raise ValueError("branch_support must have the same shape as the skeleton")
    if (
        assigned_path_labels is not None
        and assigned_path_labels.shape != skeleton.shape
    ):
        raise ValueError(
            "assigned_path_labels must have the same shape as the skeleton"
        )
    # A neurite path requires an edge, not merely a foreground pixel. Skan's
    # full-neighborhood pixel graph has no paths for isolated vertices, and its
    # constructor builds the path CSR before exposing n_paths.
    connectivity = ndi.generate_binary_structure(skeleton.ndim, skeleton.ndim)
    neighborhood = connectivity.copy()
    neighborhood[(1,) * skeleton.ndim] = False
    skeleton = np.asarray(skeleton, dtype=bool) & ndi.binary_dilation(
        skeleton, structure=neighborhood
    )
    # Three mutually adjacent pixels form an endpoint-free cycle. They carry no
    # neurite path, and Skan 0.13 cannot construct a path CSR for that graph.
    skeleton = _remove_three_pixel_cycles(skeleton, connectivity)
    if not skeleton.any():
        return _empty_topology()

    skeleton_graph = SKAN_RUNTIME.create_skeleton(skeleton, spacing=coordinate_scale)
    branch_table = SKAN_RUNTIME.summarize_skeleton(
        skeleton_graph, separator="_"
    ).reset_index(drop=True)
    path_count = skeleton_graph.n_paths
    if path_count == 0:
        return _empty_topology()

    path_coordinates = tuple(
        np.asarray(skeleton_graph.path_coordinates(path_index), dtype=int)
        for path_index in range(path_count)
    )
    path_lengths = branch_table["branch_distance"].to_numpy(dtype=float)
    node_incidence: dict[int, list[int]] = defaultdict(list)
    node_endpoints: dict[int, list[tuple[int, int]]] = defaultdict(list)
    path_endpoint_nodes: list[tuple[int, int]] = []
    for path_index, row in branch_table.iterrows():
        source = int(row["node_id_src"])
        destination = int(row["node_id_dst"])
        path_endpoint_nodes.append((source, destination))
        node_incidence[source].append(path_index)
        node_incidence[destination].append(path_index)
        node_endpoints[source].append((path_index, 0))
        node_endpoints[destination].append((path_index, 1))

    transitions: dict[int, set[int]] = {
        path_index: set() for path_index in range(path_count)
    }
    crossing_nodes: set[int] = set()
    path_endpoint_groups = [[0, 0] for _ in range(path_count)]
    endpoint_group_coordinates: dict[int, tuple[float, float]] = {}
    next_endpoint_group = 1
    lookahead = _TopologyResult.crossing_lookahead(outgrowth_width_px)
    junction_nodes = {
        node
        for node, incident_paths in node_incidence.items()
        if len(set(incident_paths)) >= 3
    }
    crossing_clusters: dict[
        int,
        tuple[
            tuple[tuple[tuple[int, int], tuple[int, int]], ...],
            tuple[tuple[int, int], ...],
        ],
    ] = {}
    crossing_cluster_nodes: set[int] = set()
    crossing_core_paths: set[int] = set()
    crossing_arms_by_node: dict[int, tuple[tuple[int, int], ...]] = {}
    crossing_core_paths_by_node: dict[int, tuple[int, ...]] = {}
    for cluster in _junction_node_clusters(
        junction_nodes,
        path_endpoint_nodes,
        path_lengths,
        maximum_internal_length=(
            max(1.0, np.sqrt(2.0) * outgrowth_width_px) * coordinate_scale
        ),
    ):
        external_endpoints = tuple(
            sorted(
                endpoint
                for node in cluster
                for endpoint in node_endpoints[node]
                if path_endpoint_nodes[endpoint[0]][1 - endpoint[1]] not in cluster
            )
        )
        crossing_pairs = _crossing_pairs(
            external_endpoints,
            path_coordinates,
            lookahead,
        )
        if crossing_pairs is None:
            continue
        internal_paths = tuple(
            sorted(
                path_index
                for path_index, (source, destination) in enumerate(path_endpoint_nodes)
                if source in cluster and destination in cluster
            )
        )
        internal_endpoints = tuple(
            (path_index, endpoint_index)
            for path_index in internal_paths
            for endpoint_index in (0, 1)
        )
        anchor = min(cluster)
        crossing_clusters[anchor] = (crossing_pairs, internal_endpoints)
        crossing_cluster_nodes.update(cluster)
        crossing_core_paths.update(internal_paths)
        crossing_arms_by_node[anchor] = external_endpoints
        crossing_core_paths_by_node[anchor] = internal_paths

    for node in sorted(node_incidence):
        if node in crossing_clusters:
            crossing_nodes.add(node)
            crossing_pairs, internal_endpoints = crossing_clusters[node]
            endpoint_groups = crossing_pairs + tuple(
                (endpoint,) for endpoint in internal_endpoints
            )
        elif node in crossing_cluster_nodes:
            continue
        else:
            endpoint_groups = (tuple(node_endpoints[node]),)

        for endpoint_group in endpoint_groups:
            group_id = next_endpoint_group
            next_endpoint_group += 1
            group_paths = sorted({path_index for path_index, _ in endpoint_group})
            for path_index, endpoint_index in endpoint_group:
                path_endpoint_groups[path_index][endpoint_index] = group_id
            endpoint_coordinates = np.asarray(
                [
                    path_coordinates[path_index][0 if endpoint_index == 0 else -1]
                    for path_index, endpoint_index in endpoint_group
                ],
                dtype=float,
            )
            coordinate = endpoint_coordinates.mean(axis=0)
            endpoint_group_coordinates[group_id] = tuple(
                float(value) for value in coordinate
            )
            for first, second in combinations(group_paths, 2):
                transitions[first].add(second)
                transitions[second].add(first)

    root_labels_by_path = _TopologyResult.soma_ownership_seeds(
        cell_body_labels, outgrowth_width_px, path_coordinates,
    )

    path_owners, path_distances = _propagate_path_owners(
        path_lengths,
        transitions,
        root_labels_by_path,
    )
    if crossing_core_paths:
        path_owners[list(crossing_core_paths)] = 0
        path_distances[list(crossing_core_paths)] = np.inf
    if assigned_path_labels is not None:
        for path_index, coordinates in enumerate(path_coordinates):
            if path_index in crossing_core_paths:
                continue
            labels = assigned_path_labels[tuple(coordinates.T)]
            labels = labels[labels > 0]
            if labels.size:
                path_owners[path_index] = Counter(
                    int(label) for label in labels
                ).most_common(1)[0][0]

    # Geometric pairing is only provisional until nominal ownership is known.
    # When same-owner arms were placed in different geometric pairs, connect
    # those arms and give their endpoints one owner-qualified node identity.
    # Two arms remain a crossover path; three or more arms are a branch for
    # that owner. This prevents an apparent crossing from silently severing a
    # soma-rooted neurite that the preceding ownership stage already proved.
    for node, (crossing_pairs, _) in crossing_clusters.items():
        endpoints_by_owner: dict[int, list[tuple[int, int]]] = defaultdict(list)
        for endpoint in (endpoint for pair in crossing_pairs for endpoint in pair):
            owner = int(path_owners[endpoint[0]])
            if owner > 0:
                endpoints_by_owner[owner].append(endpoint)
        for owner, endpoints in endpoints_by_owner.items():
            endpoint_groups = {
                path_endpoint_groups[path_index][endpoint_index]
                for path_index, endpoint_index in endpoints
            }
            if len(endpoint_groups) <= 1:
                continue
            owner_paths = sorted({path_index for path_index, _ in endpoints})
            for first, second in combinations(owner_paths, 2):
                transitions[first].add(second)
                transitions[second].add(first)
            merged_group = min(endpoint_groups)
            for path_index, endpoint_index in endpoints:
                path_endpoint_groups[path_index][endpoint_index] = merged_group
    roots_by_cell: dict[int, list[int]] = defaultdict(list)
    for path_index, labels in root_labels_by_path.items():
        owner = int(path_owners[path_index])
        if owner > 0 and owner in labels:
            roots_by_cell[owner].append(path_index)
    _retain_soma_rooted_path_owners(
        path_owners,
        path_distances,
        transitions,
        roots_by_cell,
    )
    process_roots = _TopologyResult.soma_process_roots(
        cell_body_labels, outgrowth_width_px, path_coordinates, transitions, path_owners,
    )
    resolved_crossings = tuple(
        _ResolvedCrossing(node, crossing_arms_by_node[node],
                          crossing_core_paths_by_node[node])
        for node in sorted(crossing_nodes)
    )
    topology = _TopologyResult(
        path_owners=path_owners,
        path_distances=path_distances,
        coordinate_scale=coordinate_scale,
        path_coordinates=path_coordinates,
        path_endpoint_groups=tuple(
            tuple(endpoint_groups) for endpoint_groups in path_endpoint_groups
        ),
        path_branch_types=np.zeros(path_count, dtype=np.int32),
        endpoint_group_coordinates=endpoint_group_coordinates,
        transitions={key: tuple(sorted(value)) for key, value in transitions.items()},
        root_paths_by_cell=process_roots,
        branch_nodes_by_cell={},
        resolved_crossings=tuple(
            crossing for crossing in resolved_crossings
            if crossing.crossover_paths(path_owners)
        ),
    )
    path_branch_types, branch_nodes_by_cell = topology.classify_owned_endpoints(
        branch_support=branch_support, cell_body_labels=cell_body_labels,
        outgrowth_width_px=outgrowth_width_px, merge_radius=max(1.0, outgrowth_width_px),
    )
    return replace(topology, path_branch_types=path_branch_types, branch_nodes_by_cell=branch_nodes_by_cell)


def _analyze_owned_topology(
    owner_skeleton: np.ndarray,
    cell_body_labels: np.ndarray,
    coordinate_scale: float,
    outgrowth_width_px: float,
    *,
    crossing_topology: _TopologyResult,
    branch_support: np.ndarray,
) -> _TopologyResult:
    """Analyze each nominal owner without erasing ownership at shared borders.

    A binary union of all owned skeletons reconnects adjacent pixels belonging
    to different neurons. Assigning that union back to one owner per Skan path
    then discards valid segments by majority vote. Each owner is therefore
    analyzed within its own bounded spatial crop and the resulting topologies
    are combined only after their nominal identity has been preserved.
    """

    owned = np.asarray(owner_skeleton, dtype=np.int32)
    bodies = np.asarray(cell_body_labels, dtype=np.int32)
    if owned.shape != bodies.shape or owned.shape != branch_support.shape:
        raise ValueError("owner_skeleton and cell_body_labels must have the same shape")
    if not np.any(owned > 0):
        return _empty_topology()

    body_regions = {int(region.label): region for region in regionprops(bodies)}
    owned_regions = {int(region.label): region for region in regionprops(owned)}
    margin = _TopologyResult.soma_attachment_radius(outgrowth_width_px)

    path_owners: list[np.ndarray] = []
    path_distances: list[np.ndarray] = []
    path_coordinates: list[np.ndarray] = []
    path_endpoint_groups: list[tuple[int, int]] = []
    path_branch_types: list[np.ndarray] = []
    endpoint_group_coordinates: dict[int, tuple[float, float]] = {}
    transitions: dict[int, tuple[int, ...]] = {}
    root_paths_by_cell: dict[int, tuple[int, ...]] = {}
    branch_nodes_by_cell: dict[int, tuple[int, ...]] = {}
    resolved_crossings: list[_ResolvedCrossing] = []
    path_offset = 0
    endpoint_group_offset = 0
    node_offset = 0

    for owner in sorted(owned_regions):
        owned_region = owned_regions[owner]
        bounds = [owned_region.bbox]
        body_region = body_regions.get(owner)
        if body_region is not None:
            bounds.append(body_region.bbox)
        owner_slice = (
            slice(
                max(0, min(bound[0] for bound in bounds) - margin),
                min(owned.shape[0], max(bound[2] for bound in bounds) + margin),
            ),
            slice(
                max(0, min(bound[1] for bound in bounds) - margin),
                min(owned.shape[1], max(bound[3] for bound in bounds) + margin),
            ),
        )
        replaced, routes = crossing_topology.crossing_routes(
            owned, owner=owner, outgrowth_width_px=outgrowth_width_px,
            region=owner_slice,
        )
        local_bodies = bodies[owner_slice]
        local_owner_mask = ((owned[owner_slice] == owner) & ~replaced) | (
            routes & ((local_bodies == 0) | (local_bodies == owner))
        )
        local_owned = np.where(local_owner_mask, owner, 0).astype(
            np.int32,
            copy=False,
        )
        local = _analyze_topology(
            local_owned > 0,
            bodies[owner_slice],
            coordinate_scale,
            outgrowth_width_px,
            assigned_path_labels=local_owned,
            branch_support=branch_support[owner_slice],
        )
        local_path_count = len(local.path_owners)
        if local_path_count == 0:
            continue

        spatial_offset = np.array(
            [owner_slice[0].start, owner_slice[1].start],
            dtype=int,
        )
        path_owners.append(local.path_owners)
        path_distances.append(local.path_distances)
        path_coordinates.extend(
            coordinates + spatial_offset for coordinates in local.path_coordinates
        )
        path_branch_types.append(local.path_branch_types)

        local_group_ids = set(local.endpoint_group_coordinates)
        group_mapping = {
            group_id: group_id + endpoint_group_offset for group_id in local_group_ids
        }
        path_endpoint_groups.extend(
            tuple(group_mapping[group_id] for group_id in groups)
            for groups in local.path_endpoint_groups
        )
        endpoint_group_coordinates.update(
            {
                group_mapping[group_id]: tuple(
                    coordinate + spatial_offset[axis]
                    for axis, coordinate in enumerate(coordinates)
                )
                for group_id, coordinates in local.endpoint_group_coordinates.items()
            }
        )
        transitions.update(
            {
                path_index
                + path_offset: tuple(neighbor + path_offset for neighbor in neighbors)
                for path_index, neighbors in local.transitions.items()
            }
        )
        for cell, roots in local.root_paths_by_cell.items():
            root_paths_by_cell[int(cell)] = tuple(root + path_offset for root in roots)

        local_node_ids = set(local.crossing_nodes)
        branch_nodes_by_cell.update(
            {
                int(cell): tuple(group_mapping[group] for group in nodes)
                for cell, nodes in local.branch_nodes_by_cell.items()
            }
        )
        resolved_crossings.extend(
            crossing.shifted(path_offset=path_offset, node_offset=node_offset)
            for crossing in local.resolved_crossings
        )

        path_offset += local_path_count
        if local_group_ids:
            endpoint_group_offset += max(local_group_ids)
        if local_node_ids:
            node_offset += max(local_node_ids) + 1

    if not path_owners:
        return _empty_topology()
    return _TopologyResult(
        path_owners=np.concatenate(path_owners),
        path_distances=np.concatenate(path_distances),
        coordinate_scale=coordinate_scale,
        path_coordinates=tuple(path_coordinates),
        path_endpoint_groups=tuple(path_endpoint_groups),
        path_branch_types=np.concatenate(path_branch_types),
        endpoint_group_coordinates=endpoint_group_coordinates,
        transitions=transitions,
        root_paths_by_cell=root_paths_by_cell,
        branch_nodes_by_cell=branch_nodes_by_cell,
        resolved_crossings=tuple(resolved_crossings),
    )


def _merge_nearby_nodes(
    nodes: Sequence[int],
    node_coordinates: Mapping[int, np.ndarray],
    *,
    radius: float,
) -> tuple[int, ...]:
    """Collapse multi-pixel junction neighborhoods into one branch event."""

    remaining = set(nodes)
    merged: list[int] = []
    while remaining:
        seed = min(remaining)
        cluster = {seed}
        frontier = [seed]
        remaining.remove(seed)
        while frontier:
            current = frontier.pop()
            nearby = {
                candidate
                for candidate in remaining
                if np.linalg.norm(
                    node_coordinates[current] - node_coordinates[candidate]
                )
                <= radius
            }
            remaining.difference_update(nearby)
            cluster.update(nearby)
            frontier.extend(nearby)
        merged.append(min(cluster))
    return tuple(merged)


def _empty_topology() -> _TopologyResult:
    return _TopologyResult(
        path_owners=np.zeros(0, dtype=np.int32),
        path_distances=np.zeros(0, dtype=float),
        coordinate_scale=1.0,
        path_coordinates=(),
        path_endpoint_groups=(),
        path_branch_types=np.zeros(0, dtype=np.int32),
        endpoint_group_coordinates={},
        transitions={},
        root_paths_by_cell={},
        branch_nodes_by_cell={},
        resolved_crossings=(),
    )


def _crossing_pairs(
    incident_endpoints: Sequence[tuple[int, int]],
    path_coordinates: Sequence[np.ndarray],
    lookahead: int,
) -> (
    tuple[
        tuple[tuple[int, int], tuple[int, int]],
        tuple[tuple[int, int], tuple[int, int]],
    ]
    | None
):
    if len(incident_endpoints) != 4:
        return None

    directions = []
    for path_index, endpoint_index in incident_endpoints:
        coordinates = path_coordinates[path_index]
        if len(coordinates) < 2:
            return None
        outward = coordinates if endpoint_index == 0 else coordinates[::-1]
        far = min(2 * lookahead, len(outward) - 1)
        vector = outward[far].astype(float) - outward[max(0, far - lookahead)].astype(float)
        norm = np.linalg.norm(vector)
        if norm == 0:
            return None
        directions.append(vector / norm)

    pairings = (
        ((0, 1), (2, 3)),
        ((0, 2), (1, 3)),
        ((0, 3), (1, 2)),
    )
    scored_pairings = []
    for pairing in pairings:
        opposite_scores = tuple(
            -float(np.dot(directions[first], directions[second]))
            for first, second in pairing
        )
        scored_pairings.append((min(opposite_scores), sum(opposite_scores), pairing))

    minimum_score, _, best_pairing = max(scored_pairings)
    if minimum_score < np.cos(np.deg2rad(30.0)):
        return None
    return tuple(
        (incident_endpoints[first], incident_endpoints[second])
        for first, second in best_pairing
    )  # type: ignore[return-value]


def _junction_node_clusters(
    junction_nodes: set[int],
    path_endpoint_nodes: Sequence[tuple[int, int]],
    path_lengths: np.ndarray,
    *,
    maximum_internal_length: float,
) -> tuple[frozenset[int], ...]:
    """Group junction pixels joined within one declared neurite width."""

    neighbors: dict[int, set[int]] = {node: set() for node in junction_nodes}
    for path_index, (source, destination) in enumerate(path_endpoint_nodes):
        if (
            source == destination
            or path_lengths[path_index] > maximum_internal_length
        ):
            continue
        if source in junction_nodes and destination in junction_nodes:
            neighbors[source].add(destination)
            neighbors[destination].add(source)

    remaining = set(junction_nodes)
    clusters = []
    while remaining:
        seed = min(remaining)
        cluster = {seed}
        frontier = [seed]
        remaining.remove(seed)
        while frontier:
            current = frontier.pop()
            adjacent = neighbors[current] & remaining
            remaining.difference_update(adjacent)
            cluster.update(adjacent)
            frontier.extend(sorted(adjacent, reverse=True))
        clusters.append(frozenset(cluster))
    return tuple(clusters)


def _retain_soma_rooted_path_owners(
    path_owners: np.ndarray,
    path_distances: np.ndarray,
    transitions: Mapping[int, Iterable[int]],
    roots_by_cell: Mapping[int, Sequence[int]],
) -> None:
    """Discard assigned path labels outside their logical soma component."""

    rooted_paths: set[int] = set()
    for owner, roots in roots_by_cell.items():
        frontier = list(roots)
        while frontier:
            path_index = frontier.pop()
            if path_index in rooted_paths or path_owners[path_index] != owner:
                continue
            rooted_paths.add(path_index)
            frontier.extend(transitions[path_index])
    detached_paths = [
        path_index
        for path_index, owner in enumerate(path_owners)
        if owner > 0 and path_index not in rooted_paths
    ]
    if detached_paths:
        path_owners[detached_paths] = 0
        path_distances[detached_paths] = np.inf


def _propagate_path_owners(
    path_lengths: np.ndarray,
    transitions: Mapping[int, Iterable[int]],
    root_labels_by_path: Mapping[int, Sequence[int]],
) -> tuple[np.ndarray, np.ndarray]:
    path_owners = np.zeros(len(path_lengths), dtype=np.int32)
    distances = np.full(len(path_lengths), np.inf, dtype=float)
    queue: list[tuple[float, int, int]] = []
    for path_index, labels in root_labels_by_path.items():
        for label in labels:
            heapq.heappush(queue, (0.0, int(label), path_index))

    while queue:
        distance, owner, path_index = heapq.heappop(queue)
        if distance > distances[path_index]:
            continue
        if distance == distances[path_index] and path_owners[path_index] <= owner:
            continue
        distances[path_index] = distance
        path_owners[path_index] = owner
        for neighbor in transitions[path_index]:
            neighbor_distance = distance + 0.5 * (
                path_lengths[path_index] + path_lengths[neighbor]
            )
            if neighbor_distance <= distances[neighbor]:
                heapq.heappush(queue, (neighbor_distance, owner, neighbor))
    return path_owners, distances


def _build_neurite_morphology_graph(
    topology: _TopologyResult,
    cell_body_labels: np.ndarray,
    *,
    coordinate_spacing: SourceVoxelSpacing,
    outgrowth_width_px: float,
) -> SpatialGraph:
    """Project owned Skan paths into deterministic soma-rooted forests."""

    coordinate_scale = coordinate_spacing.isotropic_xy_spacing
    path_lengths = topology.path_lengths
    path_euclidean_lengths = topology.path_euclidean_lengths
    paths_by_owner: dict[int, list[int]] = defaultdict(list)
    for path_index, owner in enumerate(topology.path_owners):
        if path_index in topology.crossing_core_paths:
            continue
        if owner > 0:
            paths_by_owner[int(owner)].append(path_index)

    graph_nodes: list[SpatialGraphNode] = []
    graph_edges: list[SpatialGraphEdge] = []
    next_node_id = 1
    next_edge_id = 1
    process_radius = max(
        coordinate_scale / 2.0,
        outgrowth_width_px * coordinate_scale / 2.0,
    )
    body_regions = {
        int(region.label): region for region in regionprops(cell_body_labels)
    }

    for owner in sorted(paths_by_owner):
        owner_paths = tuple(sorted(paths_by_owner[owner]))
        adjacency: dict[int, list[tuple[int, int]]] = defaultdict(list)
        for path_index in owner_paths:
            first_group, second_group = topology.path_endpoint_groups[path_index]
            adjacency[first_group].append((path_index, second_group))
            adjacency[second_group].append((path_index, first_group))
        for incident_paths in adjacency.values():
            incident_paths.sort()

        try:
            body_region = body_regions[owner]
        except KeyError as error:
            raise ValueError(
                f"Neurite topology owner {owner} has no corresponding cell body."
            ) from error
        body_coordinates = body_region.coords
        body_centroid = body_coordinates.mean(axis=0)
        soma_coordinate = tuple(
            float(value)
            for value in body_coordinates[
                np.argmin(np.sum((body_coordinates - body_centroid) ** 2, axis=1))
            ]
        )
        body_area = float(body_region.area) * coordinate_scale**2
        soma_tree = cKDTree(body_coordinates)
        soma_radius = max(
            process_radius,
            float(np.sqrt(body_area / np.pi)),
        )
        primary_root_group = min(
            adjacency,
            key=lambda group_id: (
                sum(
                    (
                        topology.endpoint_group_coordinates[group_id][axis]
                        - soma_coordinate[axis]
                    )
                    ** 2
                    for axis in range(2)
                ),
                group_id,
            ),
        )
        remaining_groups = set(adjacency)

        while remaining_groups:
            component_seed = min(remaining_groups)
            component_groups: set[int] = set()
            component_paths: set[int] = set()
            frontier = [component_seed]
            while frontier:
                group_id = frontier.pop()
                if group_id in component_groups:
                    continue
                component_groups.add(group_id)
                for path_index, neighbor_group in adjacency[group_id]:
                    component_paths.add(path_index)
                    if neighbor_group not in component_groups:
                        frontier.append(neighbor_group)
            remaining_groups.difference_update(component_groups)

            root_group = min(
                component_groups,
                key=lambda group_id: (
                    sum(
                        (
                            topology.endpoint_group_coordinates[group_id][axis]
                            - soma_coordinate[axis]
                        )
                        ** 2
                        for axis in range(2)
                    ),
                    group_id,
                ),
            )
            is_soma_component = root_group == primary_root_group
            root_coordinate = topology.endpoint_group_coordinates[root_group]
            root_index = tuple(
                int(np.clip(round(value), 0, cell_body_labels.shape[axis] - 1))
                for axis, value in enumerate(root_coordinate)
            )
            root_inside_soma = cell_body_labels[root_index] == owner
            soma_attachment_distance = max(
                1.0,
                outgrowth_width_px / 2.0 + 0.5,
            )
            root_touches_soma = any(
                np.any(
                    soma_tree.query(
                        topology.path_coordinates[path_index],
                        distance_upper_bound=soma_attachment_distance,
                    )[0]
                    <= soma_attachment_distance
                )
                for path_index in component_paths
            )
            soma_connected = root_inside_soma or root_touches_soma
            if root_inside_soma and is_soma_component:
                root_role = "soma_root"
            elif root_touches_soma:
                root_role = "soma_attachment_root"
            else:
                root_role = "disconnected_root"
            root_node = SpatialGraphNode.from_features(
                node_id=next_node_id,
                coordinates=root_coordinate,
                radius=(
                    soma_radius if root_role == "soma_root" else process_radius
                ),
                features={
                    "label": owner,
                    "neuron_label": owner,
                    "node_role": root_role,
                },
            )
            next_node_id += 1
            graph_nodes.append(root_node)
            nodes_by_group: dict[int, SpatialGraphNode] = {root_group: root_node}
            for group_id in sorted(component_groups):
                if group_id == root_group:
                    continue
                node = SpatialGraphNode.from_features(
                    node_id=next_node_id,
                    coordinates=topology.endpoint_group_coordinates[group_id],
                    radius=process_radius,
                    features={
                        "label": owner,
                        "neuron_label": owner,
                        "node_role": "neurite",
                    },
                )
                next_node_id += 1
                graph_nodes.append(node)
                nodes_by_group[group_id] = node

            node_distances = {root_group: 0.0}
            visited_groups = {root_group}
            emitted_paths: set[int] = set()
            candidate_edges: list[tuple[float, int, int, int]] = []

            def enqueue_from(group_id: int) -> None:
                for path_index, neighbor_group in adjacency[group_id]:
                    if path_index not in component_paths:
                        continue
                    candidate_distance = node_distances[group_id] + float(
                        path_lengths[path_index]
                    )
                    heapq.heappush(
                        candidate_edges,
                        (
                            candidate_distance,
                            path_index,
                            group_id,
                            neighbor_group,
                        ),
                    )

            enqueue_from(root_group)
            while candidate_edges:
                (
                    target_distance,
                    path_index,
                    source_group,
                    target_group,
                ) = heapq.heappop(candidate_edges)
                if path_index in emitted_paths:
                    continue

                endpoint_groups = topology.path_endpoint_groups[path_index]
                coordinates = topology.path_centerline(path_index)
                if endpoint_groups != (source_group, target_group):
                    coordinates = coordinates[::-1]
                target_is_cycle_break = target_group in visited_groups
                if target_is_cycle_break:
                    target_node = SpatialGraphNode.from_features(
                        node_id=next_node_id,
                        coordinates=coordinates[-1],
                        radius=process_radius,
                        features={
                            "label": owner,
                            "neuron_label": owner,
                            "node_role": "cycle_break",
                        },
                    )
                    next_node_id += 1
                    graph_nodes.append(target_node)
                else:
                    visited_groups.add(target_group)
                    node_distances[target_group] = target_distance
                    target_node = nodes_by_group[target_group]
                branch_distance = float(path_lengths[path_index])
                euclidean_distance = float(
                    path_euclidean_lengths[path_index]
                )
                graph_edges.append(
                    SpatialGraphEdge.from_features(
                        edge_id=next_edge_id,
                        source=nodes_by_group[source_group],
                        target=target_node,
                        coordinates=coordinates,
                        features={
                            "label": owner,
                            "neuron_label": owner,
                            "coordinate_unit": coordinate_spacing.unit.value,
                            "branch_distance": branch_distance,
                            "euclidean_distance": euclidean_distance,
                            "tortuosity": (
                                max(
                                    1.0,
                                    branch_distance / euclidean_distance,
                                )
                                if euclidean_distance > 0
                                else 0.0
                            ),
                            "distance_from_soma": (
                                node_distances[source_group]
                                if soma_connected
                                else float("nan")
                            ),
                            "branch_type": int(topology.path_branch_types[path_index]),
                        },
                    )
                )
                next_edge_id += 1
                emitted_paths.add(path_index)
                if not target_is_cycle_break:
                    enqueue_from(target_group)

    graph = SpatialGraph(
        name=NEURITE_MORPHOLOGY_OUTPUT.name,
        nodes=tuple(graph_nodes),
        edges=tuple(graph_edges),
        coordinate_spacing=coordinate_spacing,
    )
    graph.require_directed_forest()
    return graph


def _render_owned_skeleton(
    shape: tuple[int, int],
    topology: _TopologyResult,
) -> np.ndarray:
    """Render one owner label per trace pixel.

    A label image holds one label per pixel. Where the paths of several owners
    traverse one pixel (a shared crossing, or a node where owners meet) the
    pixel shows the lowest owner label. Measurements never read this choice:
    they come from the topology, where the pixel lies on every owner's path.
    """
    owner_skeleton = np.zeros(shape, dtype=np.int32)
    for path_index in np.argsort(topology.path_owners, kind="stable"):
        owner = int(topology.path_owners[path_index])
        if owner > 0:
            coordinates = topology.path_coordinates[path_index]
            empty = owner_skeleton[tuple(coordinates.T)] == 0
            owner_skeleton[tuple(coordinates[empty].T)] = owner
    return owner_skeleton


def _expand_skeleton_ownership(
    owner_skeleton: np.ndarray,
    outgrowth_binary: np.ndarray,
    outgrowth_width_px: float,
) -> np.ndarray:
    if not owner_skeleton.any():
        return np.zeros(owner_skeleton.shape, dtype=np.int32)
    distance, nearest = ndi.distance_transform_edt(
        owner_skeleton == 0,
        return_indices=True,
    )
    nearest_owner = owner_skeleton[tuple(nearest)]
    radius = max(1.0, outgrowth_width_px / 2.0 + 0.5)
    return np.where(
        (outgrowth_binary | (owner_skeleton > 0)) & (distance <= radius),
        nearest_owner,
        0,
    ).astype(np.int32, copy=False)
