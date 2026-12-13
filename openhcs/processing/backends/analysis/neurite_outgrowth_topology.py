from __future__ import annotations

from collections import Counter, defaultdict, deque
from dataclasses import dataclass, replace
from typing import Iterable, Mapping, Sequence

import numpy as np
from scipy import ndimage as ndi
from skimage.draw import line as draw_line

from openhcs.processing.backends.analysis.neurite_outgrowth_diagnostics import (
    NeuriteAdmissionPlanes,
    _raw_processing_leaf,
)
from openhcs.processing.backends.cellprofiler.morphology_family.medial_axis import medialaxis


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

    @classmethod
    def build(
        cls,
        *,
        path_owners: np.ndarray,
        path_distances: np.ndarray,
        coordinate_scale: float,
        path_coordinates: Sequence[np.ndarray],
        path_endpoint_groups: Sequence[tuple[int, int]],
        path_branch_types: np.ndarray,
        endpoint_group_coordinates: Mapping[int, tuple[float, float]],
        transitions: Mapping[int, tuple[int, ...]],
        root_paths_by_cell: Mapping[int, tuple[int, ...]],
        branch_nodes_by_cell: Mapping[int, tuple[int, ...]],
        resolved_crossings: Sequence[_ResolvedCrossing],
        centerline_smoothing_sigma_px: float = 0.0,
    ) -> _TopologyResult:
        return cls(
            path_owners=path_owners,
            path_distances=path_distances,
            coordinate_scale=coordinate_scale,
            path_coordinates=tuple(path_coordinates),
            path_endpoint_groups=tuple(path_endpoint_groups),
            path_branch_types=path_branch_types,
            endpoint_group_coordinates=endpoint_group_coordinates,
            transitions=transitions,
            root_paths_by_cell=root_paths_by_cell,
            branch_nodes_by_cell=branch_nodes_by_cell,
            resolved_crossings=tuple(resolved_crossings),
            centerline_smoothing_sigma_px=centerline_smoothing_sigma_px,
        )

    @classmethod
    def empty(cls) -> _TopologyResult:
        return cls.build(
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
