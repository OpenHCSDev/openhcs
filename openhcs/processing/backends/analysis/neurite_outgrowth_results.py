from __future__ import annotations

from collections import Counter
from collections.abc import Callable, Iterable
from dataclasses import dataclass
from enum import IntEnum

import numpy as np
from arraypipe.dataset_sources.source_voxel_spacing import SourceVoxelSpacingUnit

from openhcs.processing.backends.analysis.neurite_outgrowth_diagnostics import NeuriteDiagnosticPlanes
from openhcs.processing.backends.analysis.neurite_outgrowth_topology import _TopologyResult




@dataclass(frozen=True, kw_only=True)
class NeuriteOutgrowthMetricFields:
    """Shared coordinate unit, total outgrowth, and straightness metrics."""

    coordinate_unit: SourceVoxelSpacingUnit
    total_outgrowth: float
    straightness: float


@dataclass(frozen=True, kw_only=True)
class CellBodyNuclearChannelFields:
    """Shared cell-body and nuclear channel indices for neuronal summaries."""

    cell_body_channel_index: int
    nuclear_channel_index: int


@dataclass(frozen=True, kw_only=True)
class NeuriteOutgrowthSummary(NeuriteOutgrowthMetricFields, CellBodyNuclearChannelFields):
    """MetaXpress-style image-level neurite measurements."""

    neurite_channel_index: int
    number_of_cells: int
    mean_outgrowth_per_cell: float
    total_processes: int
    mean_processes_per_cell: float
    total_branches: int
    mean_branches_per_cell: float
    total_cell_body_area: float
    mean_cell_body_area: float
    cells_significant_growth: int
    percent_cells_significant_growth: float
    mean_outgrowth_average_intensity: float
    resolved_crossovers: int
    candidate_trace_pixels: int
    rooted_candidate_trace_pixels: int
    unrooted_candidate_trace_pixels: int
    rooted_candidate_trace_yield: float
    initial_topology_owned_trace_pixels: int
    secondary_adopted_trace_pixels: int
    signal_repaired_trace_pixels: int
    crossing_core_trace_pixels: int
    final_topology_dropped_trace_pixels: int
    final_topology_dropped_crossing_support_trace_pixels: int
    final_topology_dropped_unrooted_path_trace_pixels: int
    final_topology_dropped_physically_rooted_path_trace_pixels: int
    final_topology_dropped_physically_unrooted_path_trace_pixels: int
    final_topology_dropped_unrepresented_trace_pixels: int
    final_topology_added_trace_pixels: int
    final_topology_owned_trace_pixels: int
    published_owned_trace_pixels: int
    secondary_owned_unrooted_trace_pixels: int
    secondary_unowned_unrooted_trace_pixels: int
    candidate_mask_pixels: int
    rooted_candidate_mask_pixels: int
    unrooted_residual_pixels: int
    secondary_owned_residual_pixels: int
    secondary_unowned_residual_pixels: int
    secondary_owned_residual_fraction: float
    branch_pruned_trace_pixels: int = 0
    """Owned pixels deliberately pruned after topology; distinct from rooting loss."""


@dataclass(frozen=True, kw_only=True)
class NeuriteOutgrowthCellResult(NeuriteOutgrowthMetricFields):
    """Cell measurements of the final soma-rooted neurite topology.

    A process is the owned path partition reached from one soma-adjacent root.
    Count, total, mean, median and maximum all describe those same process
    lengths, including their branches. Lengths use ``coordinate_unit`` and areas
    its square. The physical declaration requires micrometer calibration; the
    pixel declaration measures source pixels without asserting calibration.
    No independent seed-relative skeleton measurement rescales the values.
    """

    slice_index: int
    cell: int
    processes: int
    mean_process_length: float
    median_process_length: float
    max_process_length: float
    branches: int
    cell_body_area: float
    mean_outgrowth_intensity: float
    significant_growth: bool


@dataclass(frozen=True, kw_only=True)
class NeuronalCellBodySummary(CellBodyNuclearChannelFields):
    """Image-level neuronal soma count independent of axon ownership."""

    nuclei_detected: int
    neuronal_cell_body_count: int
    total_cell_body_area_um2: float
    mean_cell_body_area_um2: float
    mean_cell_body_intensity: float


@dataclass(frozen=True)
class NeuriteOwnershipPlanes(NeuriteDiagnosticPlanes):
    """Owner labels at each graph stage, and the final topology classes.

    The owner traces are execution snapshots, not an alternative ownership
    decision. Repaired trace excludes soma interiors, matching the consumed
    final graph input; initial and adopted trace preserve the corresponding
    inputs. ``topology_class`` marks each final trace pixel with one
    ``NeuriteTopologyClass`` value (path, endpoint, soma attachment, branch
    point, crossing), so a viewer can overlay where crossings and branch
    points are without reserving values in the neuron ID images.
    """

    initial_owned_trace: np.ndarray
    adopted_owned_trace: np.ndarray
    repaired_owned_trace: np.ndarray
    topology_class: np.ndarray


def _as_pixels(coordinates: Iterable[np.ndarray]) -> np.ndarray:
    arrays = [np.asarray(array, dtype=int).reshape(-1, 2) for array in coordinates]
    return np.concatenate(arrays) if arrays else np.empty((0, 2), dtype=int)


def _topology_none_pixels(
    topology: _TopologyResult, cell_body_labels: np.ndarray
) -> np.ndarray:
    del topology, cell_body_labels
    return np.empty((0, 2), dtype=int)


def _topology_path_pixels(
    topology: _TopologyResult, cell_body_labels: np.ndarray
) -> np.ndarray:
    del cell_body_labels
    return _as_pixels(topology.path_coordinates[path] for path in topology.owned_paths())


def _topology_endpoint_pixels(
    topology: _TopologyResult, cell_body_labels: np.ndarray
) -> np.ndarray:
    del cell_body_labels
    incidence = Counter(
        (int(topology.path_owners[path]), group)
        for path in topology.owned_paths()
        for group in topology.path_endpoint_groups[path]
    )
    return _as_pixels(
        topology.endpoint_pixels(
            (path,),
            {
                group
                for group in topology.path_endpoint_groups[path]
                if incidence[int(topology.path_owners[path]), group] == 1
            },
        )
        for path in topology.owned_paths()
    )


def _topology_soma_attachment_pixels(
    topology: _TopologyResult, cell_body_labels: np.ndarray
) -> np.ndarray:
    offsets = np.argwhere(np.ones((3, 3), dtype=bool)) - 1
    shape = np.asarray(cell_body_labels.shape)
    attached = []
    for path in topology.owned_paths():
        coordinates = topology.path_coordinates[path]
        neighbors = np.clip(coordinates[:, None] + offsets, 0, shape - 1)
        touches = np.any(
            cell_body_labels[neighbors[..., 0], neighbors[..., 1]]
            == topology.path_owners[path],
            axis=1,
        )
        attached.append(coordinates[touches])
    return _as_pixels(attached)


def _topology_branch_point_pixels(
    topology: _TopologyResult, cell_body_labels: np.ndarray
) -> np.ndarray:
    del cell_body_labels
    return _as_pixels(
        topology.endpoint_pixels(
            (
                path
                for path in topology.owned_paths()
                if topology.path_owners[path] == owner
            ),
            set(groups),
        )
        for owner, groups in topology.branch_nodes_by_cell.items()
    )


def _topology_crossing_pixels(
    topology: _TopologyResult, cell_body_labels: np.ndarray
) -> np.ndarray:
    del cell_body_labels
    return _as_pixels(
        (
            np.asarray(list(topology.shared_trace_owners()), dtype=int),
            *(
                crossing.in_coordinates(topology.path_coordinates).core_coordinates
                for crossing in topology.resolved_crossings
            ),
        )
    )


class NeuriteTopologyClass(IntEnum):
    """One class of the topology-class plane.

    Owner label images hold neuron IDs, so topology cannot be drawn into them.
    The topology-class plane shows it instead: each class owns its plane value
    and the pixels it marks in the final topology. Classes paint in ascending
    value, so where two apply the higher one shows; a crossing is painted last
    and is never shown as a branch point.
    """

    _pixels_fn: Callable[[_TopologyResult, np.ndarray], np.ndarray]

    NONE = (0, _topology_none_pixels)
    PATH = (1, _topology_path_pixels)
    ENDPOINT = (2, _topology_endpoint_pixels)
    SOMA_ATTACHMENT = (3, _topology_soma_attachment_pixels)
    BRANCH_POINT = (4, _topology_branch_point_pixels)
    CROSSING = (5, _topology_crossing_pixels)

    def __new__(
        cls,
        value: int,
        pixels_fn: Callable[[_TopologyResult, np.ndarray], np.ndarray],
    ):
        member = int.__new__(cls, value)
        member._value_ = value
        member._pixels_fn = pixels_fn
        return member

    @property
    def plane_value(self) -> int:
        return int(self.value)

    def class_name(self) -> str:
        return self.name.lower()

    def pixels(
        self, topology: _TopologyResult, cell_body_labels: np.ndarray
    ) -> np.ndarray:
        """Return the (N, 2) pixels this class marks."""
        return self._pixels_fn(topology, cell_body_labels)

    @classmethod
    def render(
        cls,
        topology: _TopologyResult,
        cell_body_labels: np.ndarray,
    ) -> np.ndarray:
        plane = np.zeros(cell_body_labels.shape, dtype=np.uint8)
        for member in sorted(cls):
            pixels = member.pixels(topology, cell_body_labels)
            plane[tuple(pixels.T)] = int(member)
        return plane
