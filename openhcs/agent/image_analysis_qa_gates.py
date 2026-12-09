from __future__ import annotations

from enum import Enum
from typing import Self


class ImageQaMeasure(Enum):
    """Measurements used to distinguish admission, continuity, and ownership."""

    OBJECT_COUNT = "admitted-object count"
    OBJECT_AREA_DISTRIBUTION = "per-object area distribution"
    FOREGROUND_FRACTION = "accepted foreground fraction"
    SOURCE_TARGET_MATCH_COUNT = "accepted source-to-target match count"
    SOURCE_TARGET_CONTAINMENT_VIOLATION_PIXELS = (
        "source-label pixels outside the same-identity target object"
    )
    ADMISSION_DELTA_OBJECTS = (
        "source objects added or removed by an adjacent admission setting"
    )
    REFERENCE_OBJECT_COUNT_DELTA = "detected-versus-reference object-count delta"
    PER_OBJECT_REFERENCE_DELTA = "spatially matched per-object measurement delta"
    ACCEPTED_BODY_PIXELS = "accepted body pixels"
    REJECTED_CANDIDATE_COUNT = "rejected source-candidate count"
    REJECTED_CANDIDATE_SIGNAL_SUPPORT = (
        "nearby signal support for each rejected source candidate"
    )
    REJECTION_REASON_DISTRIBUTION = "rejection-reason distribution"
    RESIDUAL_STRUCTURE_COUNT = "signal-supported residual-structure count"
    RESIDUAL_STRUCTURE_SIGNAL_SUPPORT = (
        "local signal support for unowned or unrooted residual structures"
    )
    RESIDUAL_STRUCTURE_DISPOSITION = "residual-structure disposition distribution"
    SENSITIVITY_DELTA_COMPONENTS = (
        "connected components added by an adjacent sensitivity setting"
    )
    SENSITIVITY_DELTA_ROOTED_YIELD = (
        "root-connected continuity recovered by the sensitivity delta"
    )
    SENSITIVITY_DELTA_BACKGROUND_GROWTH = (
        "unsupported background growth in the sensitivity delta"
    )
    CANDIDATE_TRACE_PIXELS = "candidate-skeleton pixels"
    ROOTED_CANDIDATE_YIELD = "candidate-skeleton fraction retained as rooted"
    TOTAL_TRACE_PIXELS = "total trace pixels"
    ROOTED_TRACE_PIXELS = "root-connected trace pixels"
    UNROOTED_TRACE_PIXELS = "unrooted trace pixels"
    INITIAL_TOPOLOGY_OWNED_TRACE_PIXELS = "initial-topology owned trace pixels"
    SECONDARY_ADOPTED_TRACE_PIXELS = "trace pixels after secondary-owner adoption"
    SIGNAL_REPAIRED_TRACE_PIXELS = "trace pixels after signal-supported soma repair"
    CROSSING_CORE_TRACE_PIXELS = "shared crossing-core trace pixels"
    FINAL_TOPOLOGY_DROPPED_TRACE_PIXELS = "owned trace pixels dropped by final topology"
    FINAL_TOPOLOGY_DROPPED_CROSSING_SUPPORT_TRACE_PIXELS = (
        "dropped crossing-support trace pixels"
    )
    FINAL_TOPOLOGY_DROPPED_UNROOTED_PATH_TRACE_PIXELS = (
        "dropped graph-path pixels rejected as unrooted"
    )
    FINAL_TOPOLOGY_DROPPED_PHYSICALLY_ROOTED_PATH_TRACE_PIXELS = (
        "physically soma-rooted dropped path pixels"
    )
    FINAL_TOPOLOGY_DROPPED_PHYSICALLY_UNROOTED_PATH_TRACE_PIXELS = (
        "physically soma-detached dropped path pixels"
    )
    FINAL_TOPOLOGY_DROPPED_UNREPRESENTED_TRACE_PIXELS = (
        "dropped trace pixels absent from final path graph"
    )
    FINAL_TOPOLOGY_ADDED_TRACE_PIXELS = "final-topology added shared-core pixels"
    FINAL_TOPOLOGY_OWNED_TRACE_PIXELS = "final-topology owned trace pixels"
    PUBLISHED_OWNED_TRACE_PIXELS = "published single-owner trace pixels"
    OWNERSHIP_SUPPORTED_UNROOTED_TRACE_PIXELS = (
        "unrooted trace pixels inside a declared owner region"
    )
    OWNERSHIP_UNSUPPORTED_UNROOTED_TRACE_PIXELS = (
        "unrooted trace pixels outside every declared owner region"
    )
    OWNERSHIP_SUPPORTED_RESIDUAL_PIXELS = (
        "residual candidate pixels inside a declared owner region"
    )
    OWNERSHIP_UNSUPPORTED_RESIDUAL_PIXELS = (
        "residual candidate pixels outside every declared owner region"
    )
    OWNERSHIP_CROSSOVER_COMPONENTS = "components touching multiple owners"
    CANDIDATE_COMPONENT_OWNER_CARDINALITY = (
        "number of owner identities touching each candidate component"
    )
    LOCAL_BACKGROUND_SUPPORT = "new-pixel support above local background"
    TOPOLOGY_PLAUSIBILITY = "topology plausibility"


class ImageQaMissStage(Enum):
    """Stage attribution derived from nested current-output masks."""

    OBJECT_ADMISSION = "no accepted source object or body"
    CANDIDATE_DETECTION = "present only in the permissive candidate mask"
    ROOTED_CONNECTIVITY = (
        "present in the current candidate mask but not the rooted result"
    )
    OWNERSHIP = "present in the rooted result with an evidenced identity discontinuity"


class SemanticGate(Enum):
    """Independent semantic gates changed by one diagnostic experiment."""

    _description: str
    _measures: tuple[ImageQaMeasure, ...]

    OBJECT_ADMISSION = (
        "object_admission",
        "decides whether a source object enters the analysis",
        (
            ImageQaMeasure.OBJECT_COUNT,
            ImageQaMeasure.OBJECT_AREA_DISTRIBUTION,
            ImageQaMeasure.FOREGROUND_FRACTION,
            ImageQaMeasure.SOURCE_TARGET_MATCH_COUNT,
            ImageQaMeasure.SOURCE_TARGET_CONTAINMENT_VIOLATION_PIXELS,
            ImageQaMeasure.ADMISSION_DELTA_OBJECTS,
            ImageQaMeasure.REFERENCE_OBJECT_COUNT_DELTA,
            ImageQaMeasure.ACCEPTED_BODY_PIXELS,
            ImageQaMeasure.REJECTED_CANDIDATE_COUNT,
            ImageQaMeasure.REJECTED_CANDIDATE_SIGNAL_SUPPORT,
            ImageQaMeasure.REJECTION_REASON_DISTRIBUTION,
        ),
    )
    PATH_CONTINUITY = (
        "path_continuity",
        "decides how much signal remains connected to an admitted root",
        (
            ImageQaMeasure.CANDIDATE_TRACE_PIXELS,
            ImageQaMeasure.ROOTED_CANDIDATE_YIELD,
            ImageQaMeasure.TOTAL_TRACE_PIXELS,
            ImageQaMeasure.ROOTED_TRACE_PIXELS,
            ImageQaMeasure.UNROOTED_TRACE_PIXELS,
            ImageQaMeasure.INITIAL_TOPOLOGY_OWNED_TRACE_PIXELS,
            ImageQaMeasure.SECONDARY_ADOPTED_TRACE_PIXELS,
            ImageQaMeasure.SIGNAL_REPAIRED_TRACE_PIXELS,
            ImageQaMeasure.CROSSING_CORE_TRACE_PIXELS,
            ImageQaMeasure.FINAL_TOPOLOGY_DROPPED_TRACE_PIXELS,
            ImageQaMeasure.FINAL_TOPOLOGY_DROPPED_CROSSING_SUPPORT_TRACE_PIXELS,
            ImageQaMeasure.FINAL_TOPOLOGY_DROPPED_UNROOTED_PATH_TRACE_PIXELS,
            ImageQaMeasure.FINAL_TOPOLOGY_DROPPED_PHYSICALLY_ROOTED_PATH_TRACE_PIXELS,
            ImageQaMeasure.FINAL_TOPOLOGY_DROPPED_PHYSICALLY_UNROOTED_PATH_TRACE_PIXELS,
            ImageQaMeasure.FINAL_TOPOLOGY_DROPPED_UNREPRESENTED_TRACE_PIXELS,
            ImageQaMeasure.FINAL_TOPOLOGY_ADDED_TRACE_PIXELS,
            ImageQaMeasure.FINAL_TOPOLOGY_OWNED_TRACE_PIXELS,
            ImageQaMeasure.PUBLISHED_OWNED_TRACE_PIXELS,
            ImageQaMeasure.RESIDUAL_STRUCTURE_COUNT,
            ImageQaMeasure.RESIDUAL_STRUCTURE_SIGNAL_SUPPORT,
            ImageQaMeasure.RESIDUAL_STRUCTURE_DISPOSITION,
            ImageQaMeasure.SENSITIVITY_DELTA_COMPONENTS,
            ImageQaMeasure.SENSITIVITY_DELTA_ROOTED_YIELD,
            ImageQaMeasure.SENSITIVITY_DELTA_BACKGROUND_GROWTH,
            ImageQaMeasure.LOCAL_BACKGROUND_SUPPORT,
            ImageQaMeasure.TOPOLOGY_PLAUSIBILITY,
            ImageQaMeasure.PER_OBJECT_REFERENCE_DELTA,
        ),
    )
    OWNERSHIP = (
        "ownership",
        "decides which admitted root owns a path through crossings",
        (
            ImageQaMeasure.OWNERSHIP_CROSSOVER_COMPONENTS,
            ImageQaMeasure.CANDIDATE_COMPONENT_OWNER_CARDINALITY,
            ImageQaMeasure.OWNERSHIP_SUPPORTED_UNROOTED_TRACE_PIXELS,
            ImageQaMeasure.OWNERSHIP_UNSUPPORTED_UNROOTED_TRACE_PIXELS,
            ImageQaMeasure.OWNERSHIP_SUPPORTED_RESIDUAL_PIXELS,
            ImageQaMeasure.OWNERSHIP_UNSUPPORTED_RESIDUAL_PIXELS,
            ImageQaMeasure.TOPOLOGY_PLAUSIBILITY,
        ),
    )

    def __new__(
        cls,
        value: str,
        description: str,
        measures: tuple[ImageQaMeasure, ...],
    ) -> Self:
        member = object.__new__(cls)
        member._value_ = value
        member._description = description
        member._measures = measures
        return member

    @property
    def description(self) -> str:
        return self._description

    @property
    def measures(self) -> tuple[ImageQaMeasure, ...]:
        return self._measures
