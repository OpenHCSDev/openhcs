"""Typed semantic gates and evidence policy for image-analysis repair."""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum

from arraypipe.agent.dto.knowledge import KnowledgeBaseDocumentTarget

from openhcs.agent.image_analysis_qa_gates import (
    ImageQaMissStage,
    SemanticGate,
)
from openhcs.agent.image_analysis_qa_rules import (
    ImageQaEvidenceRule,
    ImageQaPrecondition,
    ReferenceEvidenceRule,
    SeededSegmentationRule,
    SignalTransformConstraint,
    ThinStructureContinuationConstraint,
)


@dataclass(frozen=True, slots=True)
class RootedContinuityObservation:
    """Admission and rooted-path evidence for one candidate."""

    object_count: int
    accepted_body_pixels: int
    total_trace_pixels: int
    rooted_trace_pixels: int
    unrooted_trace_pixels: int
    ownership_crossover_components: int

    def accepts_growth_from(self, previous: RootedContinuityObservation) -> bool:
        """Reject trace growth that adds no root-connected continuity."""

        added_trace = self.total_trace_pixels > previous.total_trace_pixels
        improved_rooted_trace = self.rooted_trace_pixels > previous.rooted_trace_pixels
        return not added_trace or improved_rooted_trace


class CandidateRejectionReason(Enum):
    """Declared biological-candidate gates used during admission review."""

    AREA = "area"
    WIDTH = "width"
    RESPONSE = "response"
    CONNECTIVITY = "connectivity"
    BORDER = "border"
    DEBRIS = "debris"
    ALREADY_OWNED = "already_owned"
    UNCLASSIFIED = "unclassified"


@dataclass(frozen=True, slots=True)
class RejectedCandidateObservation:
    """One source candidate rejected before entering the accepted mask."""

    source_id: int
    coordinate: tuple[int, ...]
    nearby_signal_support: float
    reason: CandidateRejectionReason

    @classmethod
    def rank_by_signal_support(
        cls,
        candidates: tuple[RejectedCandidateObservation, ...],
    ) -> tuple[RejectedCandidateObservation, ...]:
        """Place the strongest locally supported rejected candidates first."""

        return tuple(
            sorted(
                candidates,
                key=lambda candidate: (
                    -candidate.nearby_signal_support,
                    candidate.source_id,
                ),
            )
        )


class ResidualStructureDisposition(Enum):
    """Declared explanations for signal-supported residual structures."""

    UNOWNED = "unowned"
    UNROOTED = "unrooted"
    ALREADY_OWNED = "already_owned"
    BORDER = "border"
    DEBRIS = "debris"


@dataclass(frozen=True, slots=True)
class ResidualStructureObservation:
    """One signal-supported structure outside accepted rooted ownership."""

    structure_id: int
    coordinate: tuple[int, ...]
    local_signal_support: float
    disposition: ResidualStructureDisposition
    topology_plausible: bool

    @classmethod
    def rank_by_signal_support(
        cls,
        structures: tuple[ResidualStructureObservation, ...],
    ) -> tuple[ResidualStructureObservation, ...]:
        """Place the strongest unresolved structures first."""

        return tuple(
            sorted(
                structures,
                key=lambda structure: (
                    -structure.local_signal_support,
                    structure.structure_id,
                ),
            )
        )


class ImageAnalysisQaPolicy:
    """Canonical text projection of typed diagnostic-gate declarations."""

    claim_scope_target = KnowledgeBaseDocumentTarget(
        "openhcs_autonomous_analysis_strategy", "scope-conclusions-to-the-evidence"
    )

    @classmethod
    def repair_guidance(cls) -> str:
        precondition_text = "; ".join(
            precondition.value for precondition in ImageQaPrecondition
        )
        miss_stage_text = "; ".join(
            f"{stage.name.lower()} means {stage.value}" for stage in ImageQaMissStage
        )
        continuation_constraint_text = ", ".join(
            constraint.value for constraint in ThinStructureContinuationConstraint
        )
        signal_transform_constraint_text = ", ".join(
            constraint.value for constraint in SignalTransformConstraint
        )
        reference_evidence_text = "; ".join(
            rule.value for rule in ReferenceEvidenceRule
        )
        seeded_segmentation_text = "; ".join(
            rule.value for rule in SeededSegmentationRule
        )
        evidence_rule_text = "; ".join(rule.value for rule in ImageQaEvidenceRule)
        gate_text = "; ".join(
            (
                f"{gate.value} {gate.description}; measure "
                + ", ".join(measure.value for measure in gate.measures)
            )
            for gate in SemanticGate
        )
        rejection_reasons = ", ".join(
            reason.value for reason in CandidateRejectionReason
        )
        residual_dispositions = ", ".join(
            disposition.value for disposition in ResidualStructureDisposition
        )
        return (
            f"Preconditions—{precondition_text}. Evidence—{evidence_rule_text}. "
            f"References—{reference_evidence_text}. Seeds—{seeded_segmentation_text}. "
            f"Stages—{miss_stage_text}. Gates/measures—{gate_text}. Reasons—"
            f"{rejection_reasons}. Residuals—{residual_dispositions}. Change one gate "
            "per attempt. Keep a fixed-coordinate four-panel "
            "view: raw, candidate, rooted, and candidate-only residual. Rank nuclei "
            "without a nearby accepted soma by same-coordinate body-channel support; "
            "test source admission and target-body response as separate attempts without "
            "splitting an already admitted source. A stricter threshold can split a "
            "merged object. Inspect source (for example DAPI), target, response, "
            "accepted-label overlay, bodies, and traces. For one higher-sensitivity "
            "diagnostic attempt, subtract the accepted candidate mask and treat gains as "
            "diagnostic evidence rather than an automatic replacement. Report stage "
            "counts and owner cardinality per connected component. Multi-owner loss is "
            "ownership failure; lowering the detection threshold cannot repair it. "
            "If permissiveness harms a reference, declare the permissive value only on "
            "the dataset or preset that needs it. Thin-structure continuation must be "
            f"{continuation_constraint_text}; distance, ownership, and response alone "
            "are insufficient. For monotone, ridge, or contrast preprocessing require "
            f"{signal_transform_constraint_text}. Aggregate length or object-count "
            "agreement alone cannot accept it. Preserve rejected parameter changes."
        )
