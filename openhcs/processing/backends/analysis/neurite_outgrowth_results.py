from __future__ import annotations

from abc import ABC, abstractmethod
from dataclasses import dataclass, replace
from typing import ClassVar

import numpy as np
from arraypipe.artifacts.specs import ArtifactSpec
from arraypipe.materialization.contracts import MaterializationSpec
from arraypipe.source.source_voxel_spacing import (
    SourceVoxelSpacing,
    SourceVoxelSpacingUnit,
)
from metaclass_registry import AutoRegisterMeta

from openhcs.domains.microscopy.roi.options import SpatialGraphROIOptions
from openhcs.processing.backends.analysis.neurite_outgrowth_diagnostics import NeuriteDiagnosticPlanes
from openhcs.processing.backends.analysis.neurite_outgrowth_topology import _TopologyResult


class PixelMetricCoordinates:
    """Independent pixel-analysis/export capability composed with the CP recipe."""

    @staticmethod
    def analysis_spacing() -> SourceVoxelSpacing:
        return SourceVoxelSpacing.unit_pixels(2)

    @classmethod
    def morphology_output(cls) -> ArtifactSpec:
        return replace(
            super().morphology_output(),
            materialization=MaterializationSpec(SpatialGraphROIOptions()),
        )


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


class NeuriteTopologyClass(ABC, metaclass=AutoRegisterMeta):
    """One class of the topology-class plane.

    Owner label images hold neuron IDs, so topology cannot be drawn into them.
    The topology-class plane shows it instead: each class owns its plane value
    and the pixels it marks in the final topology. Classes paint in ascending
    value, so where two apply the higher one shows; a crossing is painted last
    and is never shown as a branch point.
    """

    __registry_key__ = "plane_value"
    __skip_if_no_key__ = True
    plane_value: ClassVar[int | None] = None

    @classmethod
    def class_name(cls) -> str:
        name = cls.__name__.removeprefix("Topology")
        return "".join(
            f"_{letter.lower()}" if letter.isupper() and index else letter.lower()
            for index, letter in enumerate(name)
        )

    @classmethod
    def value_table(cls) -> dict[str, int]:
        return {
            member.class_name(): int(value)
            for value, member in sorted(cls.__registry__.items())
        }

    @classmethod
    def render(
        cls, topology: _TopologyResult, cell_body_labels: np.ndarray,
    ) -> np.ndarray:
        plane = np.zeros(cell_body_labels.shape, dtype=np.uint8)
        for value, member in sorted(cls.__registry__.items()):
            pixels = member.pixels(topology, cell_body_labels)
            plane[tuple(pixels.T)] = value
        return plane

    @staticmethod
    @abstractmethod
    def pixels(topology: _TopologyResult, cell_body_labels: np.ndarray) -> np.ndarray:
        """Return the (N, 2) pixels this class marks."""
