from __future__ import annotations

from collections import Counter, defaultdict
from dataclasses import dataclass
from functools import cached_property
from typing import Mapping, Sequence

import numpy as np
from scipy import ndimage as ndi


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

    def in_coordinates(
        self,
        path_coordinates: tuple[np.ndarray, ...],
    ) -> _ResolvedCrossingGeometry:
        """Bind this resolved crossing to one topology's path coordinates."""
        return _ResolvedCrossingGeometry(
            crossing=self,
            path_coordinates=path_coordinates,
        )

    def supports_owner(self, owner: int, path_owners: np.ndarray) -> bool:
        return any(int(path_owners[path]) == owner for path in self.arm_paths)

    def crossover_paths(self, path_owners: np.ndarray) -> tuple[int, ...]:
        owners = Counter(int(path_owners[path]) for path in self.arm_paths
                         if path_owners[path] > 0)
        return tuple(path for path in self.arm_paths if owners[int(path_owners[path])] == 2)


@dataclass(frozen=True)
class _ResolvedCrossingGeometry:
    """One resolved crossing bound to its topology path coordinates."""

    crossing: _ResolvedCrossing
    path_coordinates: tuple[np.ndarray, ...]

    @cached_property
    def core_coordinates(self) -> np.ndarray:
        if not self.crossing.core_paths:
            return np.empty((0, 2), dtype=int)
        return np.concatenate(
            [self.path_coordinates[path] for path in self.crossing.core_paths]
        )

    @cached_property
    def outward_arms(self) -> list[np.ndarray]:
        """Each arm's pixels, ordered from the core outwards."""
        return [
            self.path_coordinates[path]
            if endpoint == 0
            else self.path_coordinates[path][::-1]
            for path, endpoint in self.crossing.arms
        ]

    def regional_core_coordinates(
        self,
        shape: tuple[int, int],
        origin: tuple[int, int],
    ) -> np.ndarray:
        coordinates = self.core_coordinates - origin
        inside = np.all((coordinates >= 0) & (coordinates < shape), axis=1)
        return coordinates[inside]

    def replaced_span(self, lookahead: int) -> np.ndarray:
        """The core and each arm's first ``lookahead`` pixels: the span whose
        medial axis the crossing distorts, which the owners' routes replace."""
        return np.concatenate([
            self.core_coordinates,
            *(arm[:lookahead] for arm in self.outward_arms),
        ])

    def arm_owners(
        self,
        owner_skeleton: np.ndarray,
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
            for arm in self.outward_arms
        )

    def passages(
        self,
        arm_owners: Sequence[int],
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
        core = self.core_coordinates
        outward = self.outward_arms
        replaced = self.replaced_span(lookahead)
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
