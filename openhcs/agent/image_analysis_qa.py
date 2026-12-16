"""Typed semantic gates and evidence policy for image-analysis repair."""

from __future__ import annotations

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


class ResidualStructureDisposition(Enum):
    """Declared explanations for signal-supported residual structures."""

    UNOWNED = "unowned"
    UNROOTED = "unrooted"
    ALREADY_OWNED = "already_owned"
    BORDER = "border"
    DEBRIS = "debris"


IMAGE_ANALYSIS_QA_CLAIM_SCOPE_TARGET = KnowledgeBaseDocumentTarget(
    "openhcs_autonomous_analysis_strategy", "scope-conclusions-to-the-evidence"
)


def image_analysis_qa_repair_guidance() -> str:
    """Canonical text projection of typed diagnostic-gate declarations."""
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
